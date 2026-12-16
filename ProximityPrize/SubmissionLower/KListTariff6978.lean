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

private def total (a : Jn) : ℕ :=
  commonFee a + offCommonFee a + lowFee (residual a)

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 5568153959194790667

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 5568153959194790667)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail


private theorem cost_0_0 : Band 0 32 0 0 :=
  0x39bce895aa43175 |+| 0x39950cabaf731fb |+| 0x396d30c1b4bad0f |+| 0x394555f21bd2974 |+| 0x391d7b228319af5 |+| 0x38f5a052ea90192 |+| 0x38cdc5835235d4b |+| 0x38a5eab3ba0ae20 |+| 0x387e0fe4220f411 |+| 0x385635148a42f1e |+| 0x382e5a44f2a5f47 |+| 0x38067f755b3848c |+| 0x37dea4a5c3f9eed |+| 0x37b6c9d62ceae6a |+| 0x378eef06960b303 |+| 0x37671436ff5acb8 |+| 0x373f396768d9b89 |+| 0x37175e97d287f76 |+| 0x36ef83c83c6587f |+| 0x36c7a8f8a6726a4 |+| 0x369fce2910ae9e5 |+| 0x3677f3597b1a242 |+| 0x36501889e5b4fbb |+| 0x36283dba507f250 |+| 0x360062eabb78a01 |+| 0x35d8881b26a16ce |+| 0x35b0ad4b91f98b7 |+| 0x3588d27bfd80fbc |+| 0x3560f7ac6937bdd |+| 0x35391cdcd51dd1a |+| 0x3511420d4133373 |+| 0x34e9673dad77ee8 |+| done
private theorem cost_1_0 : Band 1 30 1 0 :=
  0x38d541fed0ceb5f |+| 0x38ad6f388ad4523 |+| 0x38859d8ca6aa038 |+| 0x385dcbe0c2af069 |+| 0x3835fa34dee35b6 |+| 0x380e2888fb4701f |+| 0x37e656dd17d9fa4 |+| 0x37be8531349c445 |+| 0x3796b385518de02 |+| 0x376ee1d96eaecdb |+| 0x3747102d8bff0d0 |+| 0x371f3e81a97e9e1 |+| 0x36f76cd5c72d80e |+| 0x36cf9b29e50bb57 |+| 0x36a7c97e03193bc |+| 0x367ff7d2215613d |+| 0x365826263fc23da |+| 0x3630547a5e5db93 |+| 0x360882ce7d28868 |+| 0x35e0b1229c22a59 |+| 0x35b8df76bb4c166 |+| 0x35910dcadaa4d8f |+| 0x35693c1efa2ced4 |+| 0x35416a7319e4535 |+| 0x351998c739cb0b2 |+| 0x34f1c71b59e114b |+| 0x34c9f56f7a26700 |+| 0x34a223c39a9b1d1 |+| 0x347a5217bb3f1be |+| done
private theorem cost_2_0 : Band 2 29 2 0 :=
  0x37ed01235fa6819 |+| 0x37c539b59101db4 |+| 0x379d7247c28c86b |+| 0x3775aad9f44683e |+| 0x374de36c262fd2d |+| 0x37261bfe5848738 |+| 0x36fe54908a9065f |+| 0x36d68d22bd07aa2 |+| 0x36aec5b4efae401 |+| 0x3686fe47228427c |+| 0x365f36d95589613 |+| 0x36376f6b88bdec6 |+| 0x360fa7fdbc21c95 |+| 0x35e7e08fefb4f80 |+| 0x35c019222377787 |+| 0x359851b457694aa |+| 0x35708a468b8a6e9 |+| 0x3548c2d8bfdae44 |+| 0x3520fb6af45aabb |+| 0x34f933fd2909c4e |+| 0x34d16c8f5de82fd |+| 0x34a9a52192f5ec8 |+| 0x3481ddb3c832faf |+| 0x345a1645fd9f5b2 |+| 0x34324ed8333b0d1 |+| 0x340a876a690610c |+| 0x33e2bffc9f00663 |+| done
private theorem cost_2_1 : Band 1 29 2 1 :=
  0x3a32b5e915d5a47 |+| 0x3a0aee7b4628a67 |+| 0x3cb944aae70c577 |+| 0x3f679ada881f5a3 |+| 0x4215f10a2961aeb |+| 0x44c44739cad354f |+| 0x47729d696c744cf |+| 0x4a20f3990e4496b |+| 0x4ccf49c8b044323 |+| 0x4f7d9ff852731f7 |+| 0x522bf627f4d15e7 |+| 0x54da4c57975eef3 |+| 0x5788a2873a1bd1b |+| 0x5a36f8b6dd0805f |+| 0x5ce54ee680238bf |+| 0x5f93a516236e63b |+| 0x6241fb45c6e88d3 |+| 0x64f051756a92087 |+| 0x679ea7a50e6ad57 |+| 0x6a4cfdd4b272f43 |+| 0x6cfb540456aa64b |+| 0x6fa9aa33fb1126f |+| 0x725800639fa73af |+| 0x75065693446ca0b |+| 0x77b4acc2e961583 |+| 0x7a6302f28e85617 |+| 0x7d11592233d8bc7 |+| 0x7fbfaf51d95b693 |+| done
private theorem cost_3_0 : Band 3 27 3 0 :=
  0x37058c803a95fec |+| 0x36ddced77d14e0f |+| 0x36b6112ebfc314e |+| 0x368e538602a09a9 |+| 0x366695dd45ad720 |+| 0x363ed83488e99b3 |+| 0x36171a8bcc55162 |+| 0x35ef5ce30fefe2d |+| 0x35c79f3a53ba014 |+| 0x359fe19197b3717 |+| 0x357823e8dbdc336 |+| 0x355066402034471 |+| 0x3528a89764bbac8 |+| 0x3500eaeea97263b |+| 0x34d92d45ee586ca |+| 0x34b16f9d336dc75 |+| 0x3489b1f478b273c |+| 0x3461f44bbe2671f |+| 0x343a36a303c9c1e |+| 0x341278fa499c639 |+| 0x33eabb518f9e570 |+| 0x33c2fda8d5cf9c3 |+| 0x339b40001c30332 |+| 0x3373825762c01bd |+| done
private theorem cost_3_1 : Band 2 27 3 1 :=
  0x4779d7de8bc60df |+| 0x4752199470eea3d |+| 0x53c57c771c18fcd |+| 0x6038df59c772a79 |+| 0x6cac423c72fba41 |+| 0x791fa51f1eb3f25 |+| 0x85930801ca9b925 |+| 0x92066ae476b2841 |+| 0x9e79cdc722f8c79 |+| 0xaaed30a9cf6e5cd |+| 0xb760938c7c1343d |+| 0xc3d3f66f28e77c9 |+| 0xd0475951d5eb071 |+| 0xdcbabc34831de35 |+| 0xe92e1f173080115 |+| 0xf5a181f9de11911 |+| 0x10214e4dc8bd2629 |+| 0x10e8847bf39c285d |+| 0x11afbaaa1e7e1fad |+| 0x1276f0d849630c19 |+| 0x133e2706744aeda1 |+| 0x14055d349f35c445 |+| 0x14cc9362ca239005 |+| 0x1593c990f51450e1 |+| 0x165affbf200806d9 |+| done
private theorem cost_4_0 : Band 4 25 4 0 :=
  0x361dbb0cfe19389 |+| 0x35f60843b28360a |+| 0x35ce557a671cda7 |+| 0x35a6a2b11be5a60 |+| 0x357eefe7d0ddc35 |+| 0x35573d1e8605326 |+| 0x352f8a553b5bf33 |+| 0x3507d78bf0e205c |+| 0x34e024c2a6976a1 |+| 0x34b871f95c7c202 |+| 0x3490bf30129027f |+| 0x34690c66c8d3818 |+| 0x3441599d7f462cd |+| 0x3419a6d435e829e |+| 0x33f1f40aecb978b |+| 0x33ca4141a3ba194 |+| 0x33a28e785aea0b9 |+| 0x337adbaf12494fa |+| 0x335328e5c9d7e57 |+| 0x332b761c8195cd0 |+| 0x3303c3533983065 |+| done
private theorem cost_4_1 : Band 3 25 4 1 :=
  0x5f26be3aa9b6729 |+| 0x5eff0a2ea47c59b |+| 0x7588286cafd6751 |+| 0x8c1146aabb5fe23 |+| 0xa29a64e8c718a11 |+| 0xb9238326d300b1b |+| 0xcfaca164df18141 |+| 0xe635bfa2eb5ec83 |+| 0xfcbedde0f7d4ce1 |+| 0x11347fc1f047a25b |+| 0x129d11a5d114ecf1 |+| 0x1405a389b1e52ca3 |+| 0x156e356d92b86171 |+| 0x16d6c751738e8b5b |+| 0x183f59355467aa61 |+| 0x19a7eb193543be83 |+| 0x1b107cfd1622c7c1 |+| 0x1c790ee0f704c61b |+| 0x1de1a0c4d7e9b991 |+| 0x1f4a32a8b8d1a223 |+| 0x20b2c48c99bc7fd1 |+| 0x221b56707aaa529b |+| done
private theorem cost_4_2 : Band 2 25 4 2 :=
  0x7220487e7b8d1df |+| 0x71f8958cd703199 |+| 0x71d0e29b3290be1 |+| 0x92c05facd8f7165 |+| 0xb3afdcbe804a075 |+| 0xd49f59d02889911 |+| 0xf58ed6e1d1b5b39 |+| 0x1167e53f37bce6ed |+| 0x1376dd10526d3c2d |+| 0x1585d4e16d2c5af9 |+| 0x1794ccb287fa4351 |+| 0x19a3c483a2d6f535 |+| 0x1bb2bc54bdc270a5 |+| 0x1dc1b425d8bcb5a1 |+| 0x1fd0abf6f3c5c429 |+| 0x21dfa3c80edd9c3d |+| 0x23ee9b992a043ddd |+| 0x25fd936a4539a909 |+| 0x280c8b3b607dddc1 |+| 0x2a1b830c7bd0dc05 |+| 0x2c2a7add9732a3d5 |+| 0x2e3972aeb2a33531 |+| 0x30486a7fce229019 |+| done
private theorem cost_5_0 : Band 5 22 5 0 :=
  0x351fc4739e3fdb6 |+| 0x34f81c89c495495 |+| 0x34d0749feb1a090 |+| 0x34a8ccb611ce1a7 |+| 0x348124cc38b17da |+| 0x34597ce25fc4329 |+| 0x3431d4f88706394 |+| 0x340a2d0eae7791b |+| 0x33e28524d6183be |+| 0x33badd3afde837d |+| 0x3393355125e7858 |+| 0x336b8d674e1624f |+| 0x3343e57d7674162 |+| 0x331c3d939f01591 |+| 0x32f495a9c7bdedc |+| 0x32ccedbff0a9d43 |+| 0x32a545d619c50c6 |+| done
private theorem cost_5_1 : Band 4 22 5 1 :=
  0x80ea20a9a595109 |+| 0x80c275c155308b9 |+| 0xa1614e405ff2abf |+| 0xc20026bf6ae41e1 |+| 0xe29eff3e7604e1f |+| 0x1033dd7bd8154f79 |+| 0x123dcb03c8cd45ef |+| 0x1447b88bb9883181 |+| 0x1651a613aa46122f |+| 0x185b939b9b06e7f9 |+| 0x1a6581238bcab2df |+| 0x1c6f6eab7c9172e1 |+| 0x1e795c336d5b27ff |+| 0x208349bb5e27d239 |+| 0x228d37434ef7718f |+| 0x249724cb3fca0601 |+| 0x26a11253309f8f8f |+| 0x28aaffdb21780e39 |+| done
private theorem cost_5_2 : Band 3 22 5 2 :=
  0xbb99252319512f9 |+| 0xbb717b55299cbf1 |+| 0xbb49d18739fff77 |+| 0xf51ee3647770d03 |+| 0x12ef3f541b5ce41b |+| 0x168c9071ef5184bf |+| 0x1a29e18fc354eeef |+| 0x1dc732ad976722ab |+| 0x216483cb6b881ff3 |+| 0x2501d4e93fb7e6c7 |+| 0x289f260713f67727 |+| 0x2c3c7724e843d113 |+| 0x2fd9c842bc9ff48b |+| 0x33771960910ae18f |+| 0x37146a7e6584981f |+| 0x3ab1bb9c3a0d183b |+| 0x3e4f0cba0ea461e3 |+| 0x41ec5dd7e34a7517 |+| 0x4589aef5b7ff51d7 |+| done
private theorem cost_6_0 : Band 6 17 6 0 :=
  0x3438447808cb7e9 |+| 0x3410a76da10c326 |+| 0x33e90a63397c37f |+| 0x33c16d58d21b8f4 |+| 0x3399d04e6aea385 |+| 0x3372334403e8332 |+| 0x334a96399d157fb |+| 0x3322f92f36721e0 |+| 0x32fb5c24cffe0e1 |+| 0x32d3bf1a69b94fe |+| 0x32ac221003a3e37 |+| done
private theorem cost_6_1 : Band 5 17 6 1 :=
  0xacc2d6c4784be7b |+| 0xac9b361a3d84b3f |+| 0xd74fc9f4a87696b |+| 0x102045dcf1397cb3 |+| 0x12cb8f1a97ee8517 |+| 0x1576d8583ea68297 |+| 0x18222195e5617533 |+| 0x1acd6ad38c1f5ceb |+| 0x1d78b41132e039bf |+| 0x2023fd4ed9a40baf |+| 0x22cf468c806ad2bb |+| 0x257a8fca27348ee3 |+| done
private theorem cost_6_2 : Band 4 17 6 2 :=
  0x11ee8fbd4e0fa71d |+| 0x11ec15c4506e3529 |+| 0x11e99bcb52ce3dc3 |+| 0x171a5120657484fd |+| 0x1c4b0675782995c3 |+| 0x217bbbca8aed7015 |+| 0x26ac711f9dc013f3 |+| 0x2bdd2674b0a1815d |+| 0x310ddbc9c391b853 |+| 0x363e911ed690b8d5 |+| 0x3b6f4673e99e82e3 |+| 0x409ffbc8fcbb167d |+| 0x45d0b11e0fe673a3 |+| done
private theorem cost_6_3 : Band 3 17 6 3 :=
  0x13c48f87689b62cc |+| 0x13c215a01104f220 |+| 0x13bf9bb8b96ffc02 |+| 0x13bd21d161dc8072 |+| 0x19943df18d43b3b4 |+| 0x1f6b5a11b8d15962 |+| 0x25427631e485717c |+| 0x2b199252105ffc02 |+| 0x30f0ae723c60f8f4 |+| 0x36c7ca9268886852 |+| 0x3c9ee6b294d64a1c |+| 0x427602d2c14a9e52 |+| 0x484d1ef2ede564f4 |+| 0x4d460e86487d8b0b |+| done
private theorem cost_7_0 : Band 7 10 7 0 :=
  0x333a9f564ffa8ac |+| 0x33130d2b5a26847 |+| 0x32eb7b006481cfe |+| done
private theorem cost_7_1 : Band 6 10 7 1 :=
  0xe29b183515eaa45 |+| 0xe27381c8f0c0c1d |+| 0x1173dd0febbe266f |+| 0x14c08203487335dd |+| done
private theorem cost_7_2 : Band 5 10 7 2 :=
  0x19b6fd6b21355c5f |+| 0x19b484045ee143a9 |+| 0x19b20a9d9c8ea581 |+| 0x2076241847f7aa93 |+| 0x273a3d92f36f7931 |+| done
private theorem cost_7_3 : Band 4 10 7 3 :=
  0x1ef5540a90579b46 |+| 0x1ef2dab5740e83d8 |+| 0x1ef0616057c6e6f8 |+| 0x1eede80b3b80c4a6 |+| 0x2745664a574bd7c8 |+| 0x2f9ce489733d5d56 |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 7) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 5568153959194790667 := by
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
    commonFee a + offCommonFee a + lowFee (residual a) < gap A * (Profile.listCap + 1) := by
  rcases a with ⟨b, j, c⟩
  obtain ⟨hj, hb⟩ := limits capacity ht hi
  exact (total_le hj hb hc ht hi).trans_lt (by decide)

end Koala6978.ProfileList
end Z6978KListTariff
