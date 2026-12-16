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
    (hv : 48457 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

local notation:65 s:65 " +[" len "," val "]" => extendSum (n := len) (y := val) s rfl

private theorem cutoff_0 : (gap A + 2) * Gq ⟨32, 0, 0⟩ < donorMargin := by
  refine excluded (n := 195) (v := 417463292064) (cofactor_zero 32) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨30, 1, 0⟩ < donorMargin := by
  refine excluded (n := 208) (v := 425331198838) (cofactor_index 30 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨29, 2, 0⟩ < donorMargin := by
  refine excluded (n := 215) (v := 417717084564) (cofactor_index 29 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨27, 3, 0⟩ < donorMargin := by
  refine excluded (n := 231) (v := 420395921856) (cofactor_index 27 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨25, 4, 0⟩ < donorMargin := by
  refine excluded (n := 250) (v := 418791251214) (cofactor_index 25 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨22, 5, 0⟩ < donorMargin := by
  refine excluded (n := 284) (v := 422108640355) (cofactor_index 22 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨17, 6, 0⟩ < donorMargin := by
  refine excluded (n := 326) (v := 429884611026) (cofactor_index 17 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨10, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 429937255720) (cofactor_index 10 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨4, 8, 0⟩ < donorMargin := by
  refine excluded (n := 244) (v := 411638205300) (cofactor_index 4 8 (by decide)) ?_ (by decide)
  decide +kernel
private def cutoff : ℕ → ℕ
  | 0 => 32
  | 1 => 30
  | 2 => 29
  | 3 => 27
  | 4 => 25
  | 5 => 22
  | 6 => 17
  | _ => 10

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

private theorem low_eq : lowFee small = 49094988652665663 := by decide +kernel

private def fee (r n : ℕ) := 82618 * r + 48455 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨27262249, 7995181, 3538851⟩) (componentCap a) + 49094988652665663

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82618 := rfl
  have hgap : gap A = 48455 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 5594554418695434917

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 5594554418695434917)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail


private theorem cost_0_0 : Band 0 32 0 0 :=
  0x31419f9bc5830b8 |+| 0x311c4168bbf089b |+| 0x30f6e335b275b0c |+| 0x30d1861d0acaece |+| 0x30ac2904634f7ac |+|
  0x3086cbebbc035a6 |+| 0x30616ed314e68bc |+| 0x303c11ba6df90ee |+| 0x3016b4a1c73ae3c |+| 0x2ff1578920ac0a6 |+|
  0x2fcbfa707a4c82c |+| 0x2fa69d57d41c4ce |+| 0x2f81403f2e1b68c |+| 0x2f5be3268849d66 |+| 0x2f36860de2a795c |+|
  0x2f1128f53d34a6e |+| 0x2eebcbdc97f109c |+| 0x2ec66ec3f2dcbe6 |+| 0x2ea111ab4df7c4c |+| 0x2e7bb492a9421ce |+|
  0x2e56577a04bbc6c |+| 0x2e30fa616064c26 |+| 0x2e0b9d48bc3d0fc |+| 0x2de640301844aee |+| 0x2dc0e317747b9fc |+|
  0x2d9b85fed0e1e26 |+| 0x2d7628e62d7776c |+| 0x2d50cbcd8a3c5ce |+| 0x2d2b6eb4e73094c |+| 0x2d06119c44541e6 |+|
  0x2ce0b483a1a6f9c |+| 0x2cbb576aff2926e |+| done
private theorem cost_1_0 : Band 1 30 1 0 :=
  0x30695fe9fa6b2ad |+| 0x30440a3949c89fa |+| 0x301eb5a2faf6298 |+| 0x2ff9610cac53052 |+| 0x2fd40c765ddf328 |+|
  0x2faeb7e00f9ab1a |+| 0x2f896349c185828 |+| 0x2f640eb3739fa52 |+| 0x2f3eba1d25e9198 |+| 0x2f196586d861dfa |+|
  0x2ef410f08b09f78 |+| 0x2ecebc5a3de1612 |+| 0x2ea967c3f0e81c8 |+| 0x2e84132da41e29a |+| 0x2e5ebe975783888 |+|
  0x2e396a010b18392 |+| 0x2e14156abedc3b8 |+| 0x2deec0d472cf8fa |+| 0x2dc96c3e26f2358 |+| 0x2da417a7db442d2 |+|
  0x2d7ec3118fc5768 |+| 0x2d596e7b447611a |+| 0x2d3419e4f955fe8 |+| 0x2d0ec54eae653d2 |+| 0x2ce970b863a3cd8 |+|
  0x2cc41c221911afa |+| 0x2c9ec78bceaee38 |+| 0x2c7972f5847b692 |+| 0x2c541e5f3a77408 |+| done
private theorem cost_2_0 : Band 2 29 2 0 :=
  0x2f908fb8a7c9f9a |+| 0x2f6b44bf12978ea |+| 0x2f45f9c57d94756 |+| 0x2f20aecbe8c0ade |+| 0x2efb63d2541c382 |+|
  0x2ed618d8bfa7142 |+| 0x2eb0cddf2b6141e |+| 0x2e8b82e5974ac16 |+| 0x2e6637ec036392a |+| 0x2e40ecf26fabb5a |+|
  0x2e1ba1f8dc232a6 |+| 0x2df656ff48c9f0e |+| 0x2dd10c05b5a0092 |+| 0x2dabc10c22a5732 |+| 0x2d8676128fda2ee |+|
  0x2d612b18fd3e3c6 |+| 0x2d3be01f6ad19ba |+| 0x2d169525d8944ca |+| 0x2cf14a2c46864f6 |+| 0x2ccbff32b4a7a3e |+|
  0x2ca6b43922f84a2 |+| 0x2c81693f9178422 |+| 0x2c5c1e4600278be |+| 0x2c36d34c6f06276 |+| 0x2c118852de1414a |+|
  0x2bec3d594d5153a |+| 0x2bc6f25fbcbde46 |+| done
private theorem cost_2_1 : Band 1 29 2 1 :=
  0x31d3c9ee3837b8f |+| 0x31ae7ef4a1fcf64 |+| 0x345f51987c52e29 |+| 0x3710243c56d820a |+| 0x39c0f6e0318cb07 |+|
  0x3c71c9840c70920 |+| 0x3f229c27e783c55 |+| 0x41d36ecbc2c64a6 |+| 0x4484416f9e38213 |+| 0x4735141379d949c |+|
  0x49e5e6b755a9c41 |+| 0x4c96b95b31a9902 |+| 0x4f478bff0dd8adf |+| 0x51f85ea2ea371d8 |+| 0x54a93146c6c4ded |+|
  0x575a03eaa381f1e |+| 0x5a0ad68e806e56b |+| 0x5cbba9325d8a0d4 |+| 0x5f6c7bd63ad5159 |+| 0x621d4e7a184f6fa |+|
  0x64ce211df5f91b7 |+| 0x677ef3c1d3d2190 |+| 0x6a2fc665b1da685 |+| 0x6ce099099012096 |+| 0x6f916bad6e78fc3 |+|
  0x72423e514d0f40c |+| 0x74f310f52bd4d71 |+| 0x77a3e3990ac9bf2 |+| done
private theorem cost_3_0 : Band 3 27 3 0 :=
  0x2eb87ed3c599e54 |+| 0x2e933cfde5a5658 |+| 0x2e6dfb2805e0378 |+| 0x2e48b952264a5b4 |+| 0x2e23777c46e3d0c |+|
  0x2dfe35a667ac980 |+| 0x2dd8f3d088a4b10 |+| 0x2db3b1faa9cc1bc |+| 0x2d8e7024cb22d84 |+| 0x2d692e4eeca8e68 |+|
  0x2d43ec790e5e468 |+| 0x2d1eaaa33042f84 |+| 0x2cf968cd5256fbc |+| 0x2cd426f7749a510 |+| 0x2caee521970cf80 |+|
  0x2c89a34bb9aef0c |+| 0x2c646175dc803b4 |+| 0x2c3f1f9fff80d78 |+| 0x2c19ddca22b0c58 |+| 0x2bf49bf44610054 |+|
  0x2bcf5a1e699e96c |+| 0x2baa18488d5c7a0 |+| 0x2b84d672b149af0 |+| 0x2b5f949cd56635c |+| done
private theorem cost_3_1 : Band 2 27 3 1 :=
  0x3f2a4e5f393d566 |+| 0x3f050be7fbf28a5 |+| 0x4b7aea9d84a9816 |+| 0x57f0c9530d8fca3 |+| 0x6466a80896a564c |+|
  0x70dc86be1fea511 |+| 0x7d526573a95e8f2 |+| 0x89c8442933021ef |+| 0x963e22debcd5008 |+| 0xa2b4019446d733d |+|
  0xaf29e049d108b8e |+| 0xbb9fbeff5b698fb |+| 0xc8159db4e5f9b84 |+| 0xd48b7c6a70b9329 |+| 0xe1015b1ffba7fea |+|
  0xed7739d586c61c7 |+| 0xf9ed188b12138c0 |+| 0x10662f7409d904d5 |+| 0x112d8d5f6293c606 |+| 0x11f4eb4abb517c53 |+|
  0x12bc4936141227bc |+| 0x1383a7216cd5c841 |+| 0x144b050cc59c5de2 |+| 0x151262f81e65e89f |+| 0x15d9c0e377326878 |+| done
private theorem cost_4_0 : Band 4 25 4 0 :=
  0x2de0171bb4c6608 |+| 0x2dbadf83ead7896 |+| 0x2d95a7ec2118040 |+| 0x2d7070545787d06 |+| 0x2d4b38bc8e26ee8 |+|
  0x2d260124c4f55e6 |+| 0x2d00c98cfbf3200 |+| 0x2cdb91f53320336 |+| 0x2cb65a5d6a7c988 |+| 0x2c9122c5a2084f6 |+|
  0x2c6beb2dd9c3580 |+| 0x2c46b39611adb26 |+| 0x2c217bfe49c75e8 |+| 0x2bfc446682105c6 |+| 0x2bd70cceba88ac0 |+|
  0x2bb1d536f3304d6 |+| 0x2b8c9d9f2c07408 |+| 0x2b676607650d856 |+| 0x2b422e6f9e431c0 |+| 0x2b1cf6d7d7a8046 |+|
  0x2af7bf40113c3e8 |+| done
private theorem cost_4_1 : Band 3 25 4 1 :=
  0x56e6a0fbf26d717 |+| 0x56c168216eda596 |+| 0x6d4d0190fbdb759 |+| 0x83d89b00890be38 |+| 0x9a643470166ba33 |+|
  0xb0efcddfa3fab4a |+| 0xc77b674f31b917d |+| 0xde0700bebfa6ccc |+| 0xf4929a2e4dc3d37 |+| 0x10b1e339ddc102be |+|
  0x121a9cd0d6a8bd61 |+| 0x13835667cf936d20 |+| 0x14ec0ffec88111fb |+| 0x1654c995c171abf2 |+| 0x17bd832cba653b05 |+|
  0x19263cc3b35bbf34 |+| 0x1a8ef65aac55387f |+| 0x1bf7aff1a551a6e6 |+| 0x1d6069889e510a69 |+| 0x1ec9231f97536308 |+|
  0x2031dcb69058b0c3 |+| 0x219a964d8960f39a |+| done
private theorem cost_4_2 : Band 2 25 4 2 :=
  0x69ddb1f2564df3c |+| 0x69b87a32336af03 |+| 0x69934272109f958 |+| 0x8a853ab538acee9 |+| 0xab7732f861a6e06 |+|
  0xcc692b3b8b8d6af |+| 0xed5b237eb6608e4 |+| 0x10e4d1bc1e2204a5 |+| 0x12f3f14050ecc9f2 |+| 0x150310c483c658cb |+|
  0x17123048b6aeb130 |+| 0x19214fcce9a5d321 |+| 0x1b306f511cabbe9e |+| 0x1d3f8ed54fc073a7 |+| 0x1f4eae5982e3f23c |+|
  0x215dcdddb6163a5d |+| 0x236ced61e9574c0a |+| 0x257c0ce61ca72743 |+| 0x278b2c6a5005cc08 |+| 0x299a4bee83733a59 |+|
  0x2ba96b72b6ef7236 |+| 0x2db88af6ea7a739f |+| 0x2fc7aa7b1e143e94 |+| done
private theorem cost_5_0 : Band 5 22 5 0 :=
  0x2cf18119cc515f8 |+| 0x2ccc53c01868310 |+| 0x2ca7266664ae544 |+| 0x2c81f90cb123c94 |+| 0x2c5ccbb2fdc8900 |+|
  0x2c379e594a9ca88 |+| 0x2c1270ff97a012c |+| 0x2bed43a5e4d2cec |+| 0x2bc8164c3234dc8 |+| 0x2ba2e8f27fc63c0 |+|
  0x2b7dbb98cd86ed4 |+| 0x2b588e3f1b76f04 |+| 0x2b3360e56996450 |+| 0x2b0e338bb7e4eb8 |+| 0x2ae906320662e3c |+|
  0x2ac3d8d855102dc |+| 0x2a9eab7ea3ecc98 |+| done
private theorem cost_5_1 : Band 4 22 5 1 :=
  0x78b962bfade5312 |+| 0x7894326783420fb |+| 0x99358576b3c593a |+| 0xb9d6d885e478695 |+| 0xda782b95155a90c |+|
  0xfb197ea4466c09f |+| 0x11bbad1b377acd4e |+| 0x13c5c24c2a91cf19 |+| 0x15cfd77d1dabc600 |+| 0x17d9ecae10c8b203 |+|
  0x19e401df03e89322 |+| 0x1bee170ff70b695d |+| 0x1df82c40ea3134b4 |+| 0x20024171dd59f527 |+| 0x220c56a2d085aab6 |+|
  0x24166bd3c3b45561 |+| 0x26208104b6e5f528 |+| 0x282a9635aa1a8a0b |+| done
private theorem cost_5_2 : Band 3 22 5 2 :=
  0xb365eca8fbdfec9 |+| 0xb340bd6b31ecdfa |+| 0xb31b8e2d68117b9 |+| 0xecf31a9acb43b7e |+| 0x126caa7082f628cf |+|
  0x160a23375946dfac |+| 0x19a79bfe2fa66015 |+| 0x1d4514c50614aa0a |+| 0x20e28d8bdc91bd8b |+| 0x24800652b31d9a98 |+|
  0x281d7f1989b84131 |+| 0x2bbaf7e06061b156 |+| 0x2f5870a73719eb07 |+| 0x32f5e96e0de0ee44 |+| 0x36936234e4b6bb0d |+|
  0x3a30dafbbb9b5162 |+| 0x3dce53c2928eb143 |+| 0x416bcc896990dab0 |+| 0x4509455040a1cda9 |+| done
private theorem cost_6_0 : Band 6 17 6 0 :=
  0x2c1965ce83595a2 |+| 0x2bf442b2e575d44 |+| 0x2bcf1f9747c1a02 |+| 0x2ba9fc7baa3cbdc |+| 0x2b84d9600ce72d2 |+|
  0x2b5fb6446fc0ee4 |+| 0x2b3a9328d2ca012 |+| 0x2b15700d360265c |+| 0x2af04cf1996a1c2 |+| 0x2acb29d5fd01244 |+|
  0x2aa606ba60c77e2 |+| done
private theorem cost_6_1 : Band 5 17 6 1 :=
  0xa4a17e2c28fdfcf |+| 0xa47c5770b8128f8 |+| 0xcf336539ece0389 |+| 0xf9ea730321dd336 |+| 0x124a180cc57097ff |+|
  0x14f588e958c651e4 |+| 0x17a0f9c5ec1f00e5 |+| 0x1a4c6aa27f7aa502 |+| 0x1cf7db7f12d93e3b |+| 0x1fa34c5ba63acc90 |+|
  0x224ebd38399f5001 |+| 0x24fa2e14cd06c88e |+| done
private theorem cost_6_2 : Band 4 17 6 2 :=
  0x116c52b31db81988 |+| 0x116a00590cb463f9 |+| 0x1167adfefbb228f8 |+| 0x16988af2faf62c97 |+| 0x1bc967e6fa48f9c2 |+|
  0x20fa44daf9aa9079 |+| 0x262b21cef91af0bc |+| 0x2b5bfec2f89a1a8b |+| 0x308cdbb6f8280de6 |+| 0x35bdb8aaf7c4cacd |+|
  0x3aee959ef7705140 |+| 0x401f7292f72aa13f |+| 0x45504f86f6f3baca |+| done
private theorem cost_6_3 : Band 3 17 6 3 :=
  0x13422afc8ce1264e |+| 0x133fd8b421e87207 |+| 0x133d866bb6f1384e |+| 0x133b34234bfb7923 |+| 0x191277e2640068ca |+|
  0x1ee9bba17c2bcadd |+| 0x24c0ff60947d9f5c |+| 0x2a98431facf5e647 |+| 0x306f86dec5949f9e |+| 0x3646ca9dde59cb61 |+|
  0x3c1e0e5cf7456990 |+| 0x41f5521c10577a2b |+| 0x47cc95db298ffd32 |+| 0x4da3d99a42eef2a5 |+| done
private theorem cost_7_0 : Band 7 10 7 0 :=
  0x2b2b1c3962bfd88 |+| 0x2b06035bdae1fb4 |+| 0x2ae0ea7e53336fc |+| done
private theorem cost_7_1 : Band 6 10 7 1 :=
  0xda891bcabab9c90 |+| 0xda63feac03860f9 |+| 0x10f30c72f3c9dddc |+| 0x143fd8fb275e4fdb |+| done
private theorem cost_7_2 : Band 5 10 7 2 :=
  0x1935b60fa4a2ec19 |+| 0x1933643db92e35f4 |+| 0x1931126bcdbafa5d |+| 0x1ff5537b50036200 |+| 0x26b9948ad25a932f |+| done
private theorem cost_7_3 : Band 4 10 7 3 :=
  0x1e73e51a3ce5c86f |+| 0x1e719359f77c1392 |+| 0x1e6f4199b213d943 |+| 0x1e6cefd96cad1982 |+| 0x26c495ad5f578f35 |+|
  0x2f1c3b8152287754 |+| done
private theorem total_le {b j c : ℕ} (hj : j ≤ 7) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 5594554418695434917 := by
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
