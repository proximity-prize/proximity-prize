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
    (hv : 48447 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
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
private theorem cutoff_6 : (gap A + 2) * Gq ⟨18, 6, 0⟩ < donorMargin := by
  refine excluded (n := 326) (v := 421326815670) (cofactor_index 18 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨11, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 423649912350) (cofactor_index 11 7 (by decide)) ?_ (by decide)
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
  | 6 => 18
  | _ => 11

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

private theorem low_eq : lowFee small = 49100930950448013 := by decide +kernel

private def fee (r n : ℕ) := 82628 * r + 48445 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨27262249, 7995181, 3538851⟩) (componentCap a) + 49100930950448013

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82628 := rfl
  have hgap : gap A = 48445 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 6016162098912696614

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 6016162098912696614)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail


private theorem cost_0_0 : Band 0 32 0 0 :=
  0x314326540c250a8 |+| 0x311dc6f897a2b71 |+| 0x30f8679d23380b4 |+| 0x30d3095c195d662 |+| 0x30adab1b0fb2104 |+| 0x30884cda063609a |+| 0x3062ee98fce9524 |+| 0x303d9057f3cbea2 |+| 0x30183216eaddd14 |+| 0x2ff2d3d5e21f07a |+| 0x2fcd7594d98f8d4 |+| 0x2fa81753d12f622 |+| 0x2f82b912c8fe864 |+| 0x2f5d5ad1c0fcf9a |+| 0x2f37fc90b92abc4 |+| 0x2f129e4fb187ce2 |+| 0x2eed400eaa142f4 |+| 0x2ec7e1cda2cfdfa |+| 0x2ea2838c9bbadf4 |+| 0x2e7d254b94d52e2 |+| 0x2e57c70a8e1ecc4 |+| 0x2e3268c98797b9a |+| 0x2e0d0a88813ff64 |+| 0x2de7ac477b17822 |+| 0x2dc24e06751e5d4 |+| 0x2d9cefc56f5487a |+| 0x2d77918469ba014 |+| 0x2d523343644eca2 |+| 0x2d2cd5025f12e24 |+| 0x2d0776c15a0649a |+| 0x2ce218805529004 |+| 0x2cbcba3f507b062 |+| done
private theorem cost_1_0 : Band 1 30 1 0 :=
  0x306adfeee1409a5 |+| 0x30458916092dc80 |+| 0x302033579baafc6 |+| 0x2ffadd992e57800 |+| 0x2fd587dac13352e |+| 0x2fb0321c543e750 |+| 0x2f8adc5de778e66 |+| 0x2f65869f7ae2a70 |+| 0x2f4030e10e7bb6e |+| 0x2f1adb22a244160 |+| 0x2ef58564363bc46 |+| 0x2ed02fa5ca62c20 |+| 0x2eaad9e75eb90ee |+| 0x2e858428f33eab0 |+| 0x2e602e6a87f3966 |+| 0x2e3ad8ac1cd7d10 |+| 0x2e1582edb1eb5ae |+| 0x2df02d2f472e340 |+| 0x2dcad770dca05c6 |+| 0x2da581b27241d40 |+| 0x2d802bf408129ae |+| 0x2d5ad6359e12b10 |+| 0x2d3580773442166 |+| 0x2d102ab8caa0cb0 |+| 0x2cead4fa612ecee |+| 0x2cc57f3bf7ec220 |+| 0x2ca0297d8ed8c46 |+| 0x2c7ad3bf25f4b60 |+| 0x2c557e00bd3ff6e |+| done
private theorem cost_2_0 : Band 2 29 2 0 :=
  0x2f920905b49acc0 |+| 0x2f6cbce44cf787a |+| 0x2f4770c2e583928 |+| 0x2f2224a17e3eeca |+| 0x2efcd8801729960 |+| 0x2ed78c5eb0438ea |+| 0x2eb2403d498cd68 |+| 0x2e8cf41be3056da |+| 0x2e67a7fa7cad540 |+| 0x2e425bd9168489a |+| 0x2e1d0fb7b08b0e8 |+| 0x2df7c3964ac0e2a |+| 0x2dd27774e526060 |+| 0x2dad2b537fba78a |+| 0x2d87df321a7e3a8 |+| 0x2d629310b5714ba |+| 0x2d3d46ef5093ac0 |+| 0x2d17facdebe55ba |+| 0x2cf2aeac87665a8 |+| 0x2ccd628b2316a8a |+| 0x2ca81669bef6460 |+| 0x2c82ca485b0532a |+| 0x2c5d7e26f7436e8 |+| 0x2c38320593b0f9a |+| 0x2c12e5e4304dd40 |+| 0x2bed99c2cd19fda |+| 0x2bc84da16a15768 |+| done
private theorem cost_2_1 : Band 1 29 2 1 :=
  0x31d5552df07ca67 |+| 0x31b0090c87d1092 |+| 0x3460f10868f61d5 |+| 0x3711d9044a4a80c |+| 0x39c2c1002bce337 |+| 0x3c73a8fc0d81356 |+| 0x3f2490f7ef63869 |+| 0x41d578f3d175270 |+| 0x448660efb3b616b |+| 0x473748eb962655a |+| 0x49e830e778c5e3d |+| 0x4c9918e35b94c14 |+| 0x4f4a00df3e92edf |+| 0x51fae8db21c069e |+| 0x54abd0d7051d351 |+| 0x575cb8d2e8a94f8 |+| 0x5a0da0cecc64b93 |+| 0x5cbe88cab04f722 |+| 0x5f6f70c694697a5 |+| 0x622058c278b2d1c |+| 0x64d140be5d2b787 |+| 0x678228ba41d36e6 |+| 0x6a3310b626aab39 |+| 0x6ce3f8b20bb1480 |+| 0x6f94e0adf0e72bb |+| 0x7245c8a9d64c5ea |+| 0x74f6b0a5bbe0e0d |+| 0x77a798a1a1a4b24 |+| done
private theorem cost_3_0 : Band 3 27 3 0 :=
  0x2eb9f16ee5dba1e |+| 0x2e94ae717bf5cbc |+| 0x2e6f6b74123f44e |+| 0x2e4a2876a8b80d4 |+| 0x2e24e5793f6024e |+| 0x2dffa27bd6378bc |+| 0x2dda5f7e6d3e41e |+| 0x2db51c810474474 |+| 0x2d8fd9839bd99be |+| 0x2d6a9686336e3fc |+| 0x2d455388cb3232e |+| 0x2d20108b6325754 |+| 0x2cfacd8dfb4806e |+| 0x2cd58a909399e7c |+| 0x2cb047932c1b17e |+| 0x2c8b0495c4cb974 |+| 0x2c65c1985dab65e |+| 0x2c407e9af6ba83c |+| 0x2c1b3b9d8ff8f0e |+| 0x2bf5f8a02966ad4 |+| 0x2bd0b5a2c303b8e |+| 0x2bab72a55cd013c |+| 0x2b862fa7f6cbbde |+| 0x2b60ecaa90f6b74 |+| done
private theorem cost_3_1 : Band 2 27 3 1 :=
  0x3f2c436c4d33170 |+| 0x3f06ffcd80f6fad |+| 0x4b7d415a667d584 |+| 0x57f382e74c3304f |+| 0x6469c474321800e |+| 0x70e00601182c4c1 |+| 0x7d56478dfe6fe68 |+| 0x89cc891ae4e2d03 |+| 0x9642caa7cb85092 |+| 0xa2b90c34b256915 |+| 0xaf2f4dc1995768c |+| 0xbba58f4e80878f7 |+| 0xc81bd0db67e7056 |+| 0xd49212684f75ca9 |+| 0xe10853f53733df0 |+| 0xed7e95821f2142b |+| 0xf9f4d70f073df5a |+| 0x1066b189bef89f7d |+| 0x112e15a28d805494 |+| 0x11f579bb5c0afe9f |+| 0x12bcddd42a989d9e |+| 0x138441ecf9293191 |+| 0x144ba605c7bcba78 |+| 0x15130a1e96533853 |+| 0x15da6e3764ecab22 |+| done
private theorem cost_4_0 : Band 4 25 4 0 :=
  0x2de1830237bdd9c |+| 0x2dbc4a43351d1fa |+| 0x2d97118432abb4c |+| 0x2d71d8c53069992 |+| 0x2d4ca0062e56ccc |+| 0x2d2767472c734fa |+| 0x2d022e882abf21c |+| 0x2cdcf5c9293a432 |+| 0x2cb7bd0a27e4b3c |+| 0x2c92844b26be73a |+| 0x2c6d4b8c25c782c |+| 0x2c4812cd24ffe12 |+| 0x2c22da0e24678ec |+| 0x2bfda14f23fe8ba |+| 0x2bd8689023c4d7c |+| 0x2bb32fd123ba732 |+| 0x2b8df71223df5dc |+| 0x2b68be53243397a |+| 0x2b43859424b720c |+| 0x2b1e4cd52569f92 |+| 0x2af91416264c20c |+| done
private theorem cost_4_1 : Band 3 25 4 1 :=
  0x56e95250eb5cb59 |+| 0x56c4184f2517c84 |+| 0x6d50649566287eb |+| 0x83dcb0dba768846 |+| 0x9a68fd21e8d7d95 |+| 0xb0f549682a767d8 |+| 0xc78195ae6c4470f |+| 0xde0de1f4ae41b3a |+| 0xf49a2e3af06e459 |+| 0x10b267a8132ca26c |+| 0x121b2c6c77555573 |+| 0x1383f130db80fd6e |+| 0x14ecb5f53faf9a5d |+| 0x16557ab9a3e12c40 |+| 0x17be3f7e0815b317 |+| 0x192704426c4d2ee2 |+| 0x1a8fc906d0879fa1 |+| 0x1bf88dcb34c50554 |+| 0x1d61528f99055ffb |+| 0x1eca1753fd48af96 |+| 0x2032dc18618ef425 |+| 0x219ba0dcc5d82da8 |+| done
private theorem cost_4_2 : Band 2 25 4 2 :=
  0x69e0f9b7b1b3c54 |+| 0x69bbc0d054dede1 |+| 0x699687e8f8219e8 |+| 0x8a898581d8ff42b |+| 0xab7c831abac9732 |+| 0xcc6f80b39d802fd |+| 0xed627e4c812378c |+| 0x10e557be565b34df |+| 0x12f48797e4b2faf6 |+| 0x1503b771731989d1 |+| 0x1712e74b018ee170 |+| 0x19221724901301d3 |+| 0x1b3146fe1ea5eafa |+| 0x1d4076d7ad479ce5 |+| 0x1f4fa6b13bf81794 |+| 0x215ed68acab75b07 |+| 0x236e06645985673e |+| 0x257d363de8623c39 |+| 0x278c6617774dd9f8 |+| 0x299b95f10648407b |+| 0x2baac5ca95516fc2 |+| 0x2db9f5a4246967cd |+| 0x2fc9257db390289c |+| done
private theorem cost_5_0 : Band 5 22 5 0 :=
  0x2cf2e59bbf78d4e |+| 0x2ccdb71b241d36c |+| 0x2ca8889a88f0e7e |+| 0x2c835a19edf3e84 |+| 0x2c5e2b99532637e |+| 0x2c38fd18b887d6c |+| 0x2c13ce981e18c4e |+| 0x2beea01783d9024 |+| 0x2bc97196e9c88ee |+| 0x2ba443164fe76ac |+| 0x2b7f1495b63595e |+| 0x2b59e6151cb3104 |+| 0x2b34b794835fd9e |+| 0x2b0f8913ea3bf2c |+| 0x2aea5a9351475ae |+| 0x2ac52c12b882124 |+| 0x2a9ffd921fec18e |+| done
private theorem cost_5_1 : Band 4 22 5 1 :=
  0x78bd20617a44482 |+| 0x7897eee2506edbf |+| 0x993a44c783823da |+| 0xb9dc9aacb6c4ee9 |+| 0xda7ef091ea36eec |+| 0xfb2146771dd83e3 |+| 0x11bc39c5c51a8dce |+| 0x13c65f24185a8cad |+| 0x15d084826b9d8080 |+| 0x17daa9e0bee36947 |+| 0x19e4cf3f122c4702 |+| 0x1beef49d657819b1 |+| 0x1df919fbb8c6e154 |+| 0x20033f5a0c189deb |+| 0x220d64b85f6d4f76 |+| 0x24178a16b2c4f5f5 |+| 0x2621af75061f9168 |+| 0x282bd4d3597d21cf |+| done
private theorem cost_5_2 : Band 3 22 5 2 :=
  0xb36b7bb7e177a93 |+| 0xb3464b532112432 |+| 0xb3211aee60c484b |+| 0xecfa722f56c87e2 |+| 0x126d3c9704db903d |+| 0x160ad20b1459615c |+| 0x19a8677f23e5fb3f |+| 0x1d45fcf333815de6 |+| 0x20e39267432b8951 |+| 0x248127db52e47d80 |+| 0x281ebd4f62ac3a73 |+| 0x2bbc52c37282c02a |+| 0x2f59e83782680ea5 |+| 0x32f77dab925c25e4 |+| 0x3695131fa25f05e7 |+| 0x3a32a893b270aeae |+| 0x3dd03e07c2912039 |+| 0x416dd37bd2c05a88 |+| 0x450b68efe2fe5d9b |+| done
private theorem cost_6_0 : Band 6 18 6 0 :=
  0x2c1ac39e37726a0 |+| 0x2bf59f5c035be7e |+| 0x2bd07b19cf74b50 |+| 0x2bab56d79bbcd16 |+| 0x2b86329568343d0 |+| 0x2b610e5334daf7e |+| 0x2b3bea1101b1020 |+| 0x2b16c5ceceb65b6 |+| 0x2af1a18c9beb040 |+| 0x2acc7d4a694efbe |+| 0x2aa7590836e2430 |+| 0x2a8234c604a4d96 |+| done
private theorem cost_6_1 : Band 5 18 6 1 :=
  0xa4a698171e1279b |+| 0xa4817034fa343c6 |+| 0xcf39d0d388d1f71 |+| 0xf9f23172179f010 |+| 0x124aa9210a69b5a3 |+| 0x14f62f2af35c702a |+| 0x17a1b534dc521fa5 |+| 0x1a4d3b3ec54ac414 |+| 0x1cf8c148ae465d77 |+| 0x1fa447529744ebce |+| 0x224fcd5c80466f19 |+| 0x24fb5366694ae758 |+| 0x27a6d9705252548b |+| done
private theorem cost_6_2 : Band 4 18 6 2 :=
  0x116cdce835115292 |+| 0x116a8a7bb96a6f1f |+| 0x1168380f3dc50626 |+| 0x16993e3053ea3c0d |+| 0x1bca44516a1e3ab8 |+| 0x20fb4a7280610227 |+| 0x262c509396b2925a |+| 0x2b5d56b4ad12eb51 |+| 0x308e5cd5c3820d0c |+| 0x35bf62f6d9fff78b |+| 0x3af06917f08caace |+| 0x40216f39072826d5 |+| 0x4552755a1dd26ba0 |+| 0x4a837b7b348b792f |+| done
private theorem cost_6_3 : Band 3 18 6 3 :=
  0x1342c3c0a4fdc57c |+| 0x13407165cfede26b |+| 0x133e1f0afadf79d4 |+| 0x133bccb025d28bb7 |+| 0x19133ec44be4ac70 |+| 0x1eeab0d8721d3d8d |+| 0x24c222ec987c3f0e |+| 0x2a999500bf01b0f3 |+| 0x30710714e5ad933c |+| 0x364879290c7fe5e9 |+| 0x3c1feb3d3378a8fa |+| 0x41f75d515a97dc6f |+| 0x47cecf6581dd8048 |+| 0x4da64179a9499485 |+| 0x537db38dd0dc1926 |+| done
private theorem cost_7_0 : Band 7 11 7 0 :=
  0x2b2c72a6e544c26 |+| 0x2b0758a318735c4 |+| 0x2ae23e9f4bd1456 |+| 0x2abd249b7f5e7dc |+| done
private theorem cost_7_1 : Band 6 11 7 1 :=
  0xda8fe14debfeab8 |+| 0xda6ac308ce179d1 |+| 0x10f392e60b83fb0c |+| 0x1440799b8a29713b |+| 0x178d605108d1dc5e |+| done
private theorem cost_7_2 : Band 5 11 7 2 :=
  0x19367e091c235a91 |+| 0x19342c24ca436f30 |+| 0x1931da407864fe49 |+| 0x1ff650fceeb6afa4 |+| 0x26bac7b9651729c3 |+| 0x2d7f3e75db866ca6 |+| done
private theorem cost_7_3 : Band 4 11 7 3 :=
  0x1e74d6aa757dbf2f |+| 0x1e7284d7ca34d430 |+| 0x1e7033051eed63ab |+| 0x1e6de13273a76da0 |+| 0x26c5c9333cbf3afd |+| 0x2f1db13405fd78be |+| 0x37759934cf6226e3 |+| done
private theorem total_le {b j c : ℕ} (hj : j ≤ 7) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 6016162098912696614 := by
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
