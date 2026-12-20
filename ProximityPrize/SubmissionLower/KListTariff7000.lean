import ProximityPrize.SubmissionLower.KListCompanion7000

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option Elab.async false

section Z7000KListTariff
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000

namespace Koala7000.ProfileList

open i4 Finset
open P5_8 (Jn Gq donorCaps tariffShape tW)
open P5_8_6 (dNb cofactor_zero cofactor_index emptySum extendSum capRow)
open scoped BigOperators

private theorem excluded {b j n v : ℕ}
    (h : Gq ⟨b, j, 0⟩ = ∑ i ∈ range n, capRow b j i)
    (hs : (∑ i ∈ range n, capRow b j i) = v)
    (hv : 47942 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

private theorem cutoff_0 : (gap A + 2) * Gq ⟨72, 0, 0⟩ < donorMargin := by
  refine excluded (n := 86) (v := 184135848494) (cofactor_zero 72) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨71, 1, 0⟩ < donorMargin := by
  refine excluded (n := 88) (v := 183177276659) (cofactor_index 71 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨69, 2, 0⟩ < donorMargin := by
  refine excluded (n := 90) (v := 184643705528) (cofactor_index 69 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨68, 3, 0⟩ < donorMargin := by
  refine excluded (n := 91) (v := 183351604341) (cofactor_index 68 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨66, 4, 0⟩ < donorMargin := by
  refine excluded (n := 94) (v := 184435459421) (cofactor_index 66 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨65, 5, 0⟩ < donorMargin := by
  refine excluded (n := 96) (v := 182736196495) (cofactor_index 65 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨63, 6, 0⟩ < donorMargin := by
  refine excluded (n := 99) (v := 183317353266) (cofactor_index 63 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨61, 7, 0⟩ < donorMargin := by
  refine excluded (n := 102) (v := 183583427610) (cofactor_index 61 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨59, 8, 0⟩ < donorMargin := by
  refine excluded (n := 105) (v := 183475870614) (cofactor_index 59 8 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_9 : (gap A + 2) * Gq ⟨57, 9, 0⟩ < donorMargin := by
  refine excluded (n := 109) (v := 182929322800) (cofactor_index 57 9 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_10 : (gap A + 2) * Gq ⟨54, 10, 0⟩ < donorMargin := by
  refine excluded (n := 115) (v := 184175704910) (cofactor_index 54 10 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_11 : (gap A + 2) * Gq ⟨51, 11, 0⟩ < donorMargin := by
  refine excluded (n := 122) (v := 184602378270) (cofactor_index 51 11 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_12 : (gap A + 2) * Gq ⟨48, 12, 0⟩ < donorMargin := by
  refine excluded (n := 130) (v := 183994051689) (cofactor_index 48 12 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_13 : (gap A + 2) * Gq ⟨44, 13, 0⟩ < donorMargin := by
  refine excluded (n := 142) (v := 183987339385) (cofactor_index 44 13 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_14 : (gap A + 2) * Gq ⟨39, 14, 0⟩ < donorMargin := by
  refine excluded (n := 139) (v := 183842920660) (cofactor_index 39 14 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_15 : (gap A + 2) * Gq ⟨33, 15, 0⟩ < donorMargin := by
  refine excluded (n := 130) (v := 183448235100) (cofactor_index 33 15 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_16 : (gap A + 2) * Gq ⟨25, 16, 0⟩ < donorMargin := by
  refine excluded (n := 122) (v := 184099746308) (cofactor_index 25 16 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_17 : (gap A + 2) * Gq ⟨16, 17, 0⟩ < donorMargin := by
  refine excluded (n := 115) (v := 184381458300) (cofactor_index 16 17 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_18 : (gap A + 2) * Gq ⟨9, 18, 0⟩ < donorMargin := by
  refine excluded (n := 108) (v := 181548519750) (cofactor_index 9 18 (by decide)) ?_ (by decide)
  decide +kernel

private def cutoff : ℕ → ℕ
  | 0 => 72
  | 1 => 71
  | 2 => 69
  | 3 => 68
  | 4 => 66
  | 5 => 65
  | 6 => 63
  | 7 => 61
  | 8 => 59
  | 9 => 57
  | 10 => 54
  | 11 => 51
  | 12 => 48
  | 13 => 44
  | 14 => 39
  | 15 => 33
  | 16 => 25
  | _ => 16

private theorem reject {a : Jn}
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (dNb hp hB hJ (Nat.zero_le a.C))))

private theorem limits {b j c : ℕ}
    (capacity : 0 < b → donorMargin ≤ (gap A + 2) * Gq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 17 ∧ b < cutoff j := by
  have hj : j ≤ 17 := by
    by_contra! h
    exact reject (a := ⟨b, j, c⟩) capacity (by decide : 0 < 9)
      (show 9 ≤ b by omega) (show 18 ≤ j by omega) cutoff_18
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
    · exact cutoff_8
    · exact cutoff_9
    · exact cutoff_10
    · exact cutoff_11
    · exact cutoff_12
    · exact cutoff_13
    · exact cutoff_14
    · exact cutoff_15
    · exact cutoff_16
    · exact cutoff_17
  have hp : 0 < cutoff j := by interval_cases j <;> decide
  exact ⟨hj, Nat.lt_of_not_ge fun hb => reject (a := ⟨b, j, c⟩) capacity hp hb le_rfl hc⟩

def lowFee (s : Source) : ℕ := errors A * R₁ s + gap A * H s ^ 2
def regularFee (s : Source) : ℕ := errors A * (2 * R₂ s) + gap A * s.B
def commonFee (a : Jn) : ℕ :=
  lowFee (tariffShape a) + if a.C = 0 then 0 else regularFee (tariffShape a)

def offCommonFee (a : Jn) : ℕ :=
  errors A * properDegree a + gap A * componentCap a

private theorem exact_chart :
    chartCaps = ⟨87815896, 27655456, 12713646⟩ := by
  have ha : a₀ small = 87815896 := rfl
  have hd : D small = 27655456 := rfl
  have he : e small = 12713646 := by
    have hx : t * (small.C - 1) + k - 2 = 12713646 := rfl
    have hy : D small / 2 = 13827728 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 6660446671977902061 := by decide +kernel

private def fee (r n : ℕ) := 83133 * r + 47940 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨87815896, 27655456, 12713646⟩) (componentCap a) + 6660446671977902061

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 83133 := rfl
  have hgap : gap A = 47940 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 97569357626446535532

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 97569357626446535532)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 72 0 0 :=
  0x7724d75aa06e8f39 |+| 0x771c6830e4f468b5 |+| 0x7713f907297bb8b9 |+| 0x770b89ef3049dbc9 |+| 0x77031ad7371aebe9 |+| 0x76faabbf3deee919 |+| 0x76f23ca744c5d359 |+| 0x76e9cd8f4b9faaa9 |+| 0x76e15e77527c6f09 |+| 0x76d8ef5f595c2079 |+| 0x76d08047603ebef9 |+| 0x76c8112f67244a89 |+| 0x76bfa2176e0cc329 |+| 0x76b732ff74f828d9 |+| 0x76aec3e77be67b99 |+| 0x76a654cf82d7bb69 |+| 0x769de5b789cbe849 |+| 0x7695769f90c30239 |+| 0x768d078797bd0939 |+| 0x7684986f9eb9fd49 |+| 0x767c2957a5b9de69 |+| 0x7673ba3facbcac99 |+| 0x766b4b27b3c267d9 |+| 0x7662dc0fbacb1029 |+| 0x765a6cf7c1d6a589 |+| 0x7651fddfc8e527f9 |+| 0x76498ec7cff69779 |+| 0x76411fafd70af409 |+| 0x7638b097de223da9 |+| 0x7630417fe53c7459 |+| 0x7627d267ec599819 |+| 0x761f634ff379a8e9 |+| 0x7616f437fa9ca6c9 |+| 0x760e852001c291b9 |+| 0x7606160808eb69b9 |+| 0x75fda6f010172ec9 |+| 0x75f537d81745e0e9 |+| 0x75ecc8c01e778019 |+| 0x75e459a825ac0c59 |+| 0x75dbea902ce385a9 |+| 0x75d37b78341dec09 |+| 0x75cb0c603b5b3f79 |+| 0x75c29d48429b7ff9 |+| 0x75ba2e3049dead89 |+| 0x75b1bf185124c829 |+| 0x75a95000586dcfd9 |+| 0x75a0e0e85fb9c499 |+| 0x759871d06708a669 |+| 0x759002b86e5a7549 |+| 0x758793a075af3139 |+| 0x757f24887d06da39 |+| 0x7576b57084617049 |+| 0x756e46588bbef369 |+| 0x7565d740931f6399 |+| 0x755d68289a82c0d9 |+| 0x7554f910a1e90b29 |+| 0x754c89f8a9524289 |+| 0x75441ae0b0be66f9 |+| 0x753babc8b82d7879 |+| 0x75333cb0bf9f7709 |+| 0x752acd98c71462a9 |+| 0x75225e80ce8c3b59 |+| 0x7519ef68d6070119 |+| 0x75118050dd84b3e9 |+| 0x75091138e50553c9 |+| 0x7500a220ec88e0b9 |+| 0x74f83308f40f5ab9 |+| 0x74efc3f0fb98c1c9 |+| 0x74e754d9032515e9 |+| 0x74dee5c10ab45719 |+| 0x74d676a912468559 |+| 0x74ce079119dba0a9 |+| done
private theorem cost_1_0 : Band 1 71 1 0 :=
  0x76f54f0ce3e2700d |+| 0x76ece1cf53843cfd |+| 0x76e474a3856cdcf9 |+| 0x76dc0777b7586a05 |+| 0x76d39a4be946e421 |+| 0x76cb2d201b384b4d |+| 0x76c2bff44d2c9f89 |+| 0x76ba52c87f23e0d5 |+| 0x76b1e59cb11e0f31 |+| 0x76a97870e31b2a9d |+| 0x76a10b45151b3319 |+| 0x76989e19471e28a5 |+| 0x769030ed79240b41 |+| 0x7687c3c1ab2cdaed |+| 0x767f5695dd3897a9 |+| 0x7676e96a0f474175 |+| 0x766e7c3e4158d851 |+| 0x76660f12736d5c3d |+| 0x765da1e6a584cd39 |+| 0x765534bad79f2b45 |+| 0x764cc78f09bc7661 |+| 0x76445a633bdcae8d |+| 0x763bed376dffd3c9 |+| 0x7633800ba025e615 |+| 0x762b12dfd24ee571 |+| 0x7622a5b4047ad1dd |+| 0x761a388836a9ab59 |+| 0x7611cb5c68db71e5 |+| 0x76095e309b102581 |+| 0x7600f104cd47c62d |+| 0x75f883d8ff8253e9 |+| 0x75f016ad31bfceb5 |+| 0x75e7a98164003691 |+| 0x75df3c5596438b7d |+| 0x75d6cf29c889cd79 |+| 0x75ce61fdfad2fc85 |+| 0x75c5f4d22d1f18a1 |+| 0x75bd87a65f6e21cd |+| 0x75b51a7a91c01809 |+| 0x75acad4ec414fb55 |+| 0x75a44022f66ccbb1 |+| 0x759bd2f728c7891d |+| 0x759365cb5b253399 |+| 0x758af89f8d85cb25 |+| 0x75828b73bfe94fc1 |+| 0x757a1e47f24fc16d |+| 0x7571b11c24b92029 |+| 0x756943f057256bf5 |+| 0x7560d6c48994a4d1 |+| 0x75586998bc06cabd |+| 0x754ffc6cee7bddb9 |+| 0x75478f4120f3ddc5 |+| 0x753f2215536ecae1 |+| 0x7536b4e985eca50d |+| 0x752e47bdb86d6c49 |+| 0x7525da91eaf12095 |+| 0x751d6d661d77c1f1 |+| 0x7515003a5001505d |+| 0x750c930e828dcbd9 |+| 0x750425e2b51d3465 |+| 0x74fbb8b6e7af8a01 |+| 0x74f34b8b1a44ccad |+| 0x74eade5f4cdcfc69 |+| 0x74e271337f781935 |+| 0x74da0407b2162311 |+| 0x74d196dbe4b719fd |+| 0x74c929b0175afdf9 |+| 0x74c0bc844a01cf05 |+| 0x74b84f587cab8d21 |+| 0x74afe22caf58384d |+| done
private theorem cost_2_0 : Band 2 69 2 0 :=
  0x76c57215fdf365cf |+| 0x76bd07017bc4666b |+| 0x76b49becf9985417 |+| 0x76ac30d8776f2ed3 |+| 0x76a3c5c3f548f69f |+| 0x769b5aaf7325ab7b |+| 0x7692ef9af1054d67 |+| 0x768a84866ee7dc63 |+| 0x76821971eccd586f |+| 0x7679ae5d6ab5c18b |+| 0x76714348e8a117b7 |+| 0x7668d834668f5af3 |+| 0x76606d1fe4808b3f |+| 0x7658020b6274a89b |+| 0x764f96f6e06bb307 |+| 0x76472be25e65aa83 |+| 0x763ec0cddc628f0f |+| 0x763655b95a6260ab |+| 0x762deaa4d8651f57 |+| 0x76257f90566acb13 |+| 0x761d147bd47363df |+| 0x7614a967527ee9bb |+| 0x760c3e52d08d5ca7 |+| 0x7603d33e4e9ebca3 |+| 0x75fb6829ccb309af |+| 0x75f2fd154aca43cb |+| 0x75ea9200c8e46af7 |+| 0x75e226ec47017f33 |+| 0x75d9bbd7c521807f |+| 0x75d150c343446edb |+| 0x75c8e5aec16a4a47 |+| 0x75c07a9a3f9312c3 |+| 0x75b80f85bdbec84f |+| 0x75afa4713bed6aeb |+| 0x75a7395cba1efa97 |+| 0x759ece4838537753 |+| 0x75966333b68ae11f |+| 0x758df81f34c537fb |+| 0x75858d0ab3027be7 |+| 0x757d21f63142ace3 |+| 0x7574b6e1af85caef |+| 0x756c4bcd2dcbd60b |+| 0x7563e0b8ac14ce37 |+| 0x755b75a42a60b373 |+| 0x75530a8fa8af85bf |+| 0x754a9f7b2701451b |+| 0x75423466a555f187 |+| 0x7539c95223ad8b03 |+| 0x75315e3da208118f |+| 0x7528f3292065852b |+| 0x752088149ec5e5d7 |+| 0x75181d001d293393 |+| 0x750fb1eb9b8f6e5f |+| 0x750746d719f8963b |+| 0x74fedbc29864ab27 |+| 0x74f670ae16d3ad23 |+| 0x74ee059995459c2f |+| 0x74e59a8513ba784b |+| 0x74dd2f7092324177 |+| 0x74d4c45c10acf7b3 |+| 0x74cc59478f2a9aff |+| 0x74c3ee330dab2b5b |+| 0x74bb831e8c2ea8c7 |+| 0x74b3180a0ab51343 |+| 0x74aaacf5893e6acf |+| 0x74a241e107caaf6b |+| 0x7499d6cc8659e117 |+| done
private theorem cost_2_1 : Band 1 69 2 1 :=
  0x76ede3ee0addd8d7 |+| 0x76e578f2e735ea1b |+| 0x770ab83d1ddd0e5b |+| 0x772ff78754871fab |+| 0x775536d18b341e0b |+| 0x777a761bc1e4097b |+| 0x779fb565f896e1fb |+| 0x77c4f4b02f4ca78b |+| 0x77ea33fa66055a2b |+| 0x780f73449cc0f9db |+| 0x7834b28ed37f869b |+| 0x7859f1d90a41006b |+| 0x787f31234105674b |+| 0x78a4706d77ccbb3b |+| 0x78c9afb7ae96fc3b |+| 0x78eeef01e5642a4b |+| 0x79142e4c1c34456b |+| 0x79396d9653074d9b |+| 0x795eace089dd42db |+| 0x7983ec2ac0b6252b |+| 0x79a92b74f791f48b |+| 0x79ce6abf2e70b0fb |+| 0x79f3aa0965525a7b |+| 0x7a18e9539c36f10b |+| 0x7a3e289dd31e74ab |+| 0x7a6367e80a08e55b |+| 0x7a88a73240f6431b |+| 0x7aade67c77e68deb |+| 0x7ad325c6aed9c5cb |+| 0x7af86510e5cfeabb |+| 0x7b1da45b1cc8fcbb |+| 0x7b42e3a553c4fbcb |+| 0x7b6822ef8ac3e7eb |+| 0x7b8d6239c1c5c11b |+| 0x7bb2a183f8ca875b |+| 0x7bd7e0ce2fd23aab |+| 0x7bfd201866dcdb0b |+| 0x7c225f629dea687b |+| 0x7c479eacd4fae2fb |+| 0x7c6cddf70c0e4a8b |+| 0x7c921d4143249f2b |+| 0x7cb75c8b7a3de0db |+| 0x7cdc9bd5b15a0f9b |+| 0x7d01db1fe8792b6b |+| 0x7d271a6a1f9b344b |+| 0x7d4c59b456c02a3b |+| 0x7d7198fe8de80d3b |+| 0x7d96d848c512dd4b |+| 0x7dbc1792fc409a6b |+| 0x7de156dd3371449b |+| 0x7e0696276aa4dbdb |+| 0x7e2bd571a1db602b |+| 0x7e5114bbd914d18b |+| 0x7e76540610512ffb |+| 0x7e9b935047907b7b |+| 0x7ec0d29a7ed2b40b |+| 0x7ee611e4b617d9ab |+| 0x7f0b512eed5fec5b |+| 0x7f30907924aaec1b |+| 0x7f55cfc35bf8d8eb |+| 0x7f7b0f0d9349b2cb |+| 0x7fa04e57ca9d79bb |+| 0x7fc58da201f42dbb |+| 0x7feaccec394dcecb |+| 0x80100c3670aa5ceb |+| 0x80354b80a809d81b |+| 0x805a8acadf6c405b |+| 0x807fca1516d195ab |+| done
private theorem cost_3_0 : Band 3 68 3 0 :=
  0x7695f3628f7c1ada |+| 0x768d8a445e45d610 |+| 0x768521262d127e56 |+| 0x767cb807fbe213ac |+| 0x76744ee9cab49612 |+| 0x766be5cb998a0588 |+| 0x76637cad6862620e |+| 0x765b138f373daba4 |+| 0x7652aa71061be24a |+| 0x764a4152d4fd0600 |+| 0x7641d834a3e116c6 |+| 0x76396f1672c8149c |+| 0x763105f841b1ff82 |+| 0x76289cda109ed778 |+| 0x762033bbdf8e9c7e |+| 0x7617ca9dae814e94 |+| 0x760f617f7d76edba |+| 0x7606f8614c6f79f0 |+| 0x75fe8f431b6af336 |+| 0x75f62624ea69598c |+| 0x75edbd06b96aacf2 |+| 0x75e553e8886eed68 |+| 0x75dceaca57761aee |+| 0x75d481ac26803584 |+| 0x75cc188df58d3d2a |+| 0x75c3af6fc49d31e0 |+| 0x75bb465193b013a6 |+| 0x75b2dd3362c5e27c |+| 0x75aa741531de9e62 |+| 0x75a20af700fa4758 |+| 0x7599a1d8d018dd5e |+| 0x759138ba9f3a6074 |+| 0x7588cf9c6e5ed09a |+| 0x7580667e3d862dd0 |+| 0x7577fd600cb07816 |+| 0x756f9441dbddaf6c |+| 0x75672b23ab0dd3d2 |+| 0x755ec2057a40e548 |+| 0x755658e74976e3ce |+| 0x754defc918afcf64 |+| 0x754586aae7eba80a |+| 0x753d1d8cb72a6dc0 |+| 0x7534b46e866c2086 |+| 0x752c4b5055b0c05c |+| 0x7523e23224f84d42 |+| 0x751b7913f442c738 |+| 0x75130ff5c3902e3e |+| 0x750aa6d792e08254 |+| 0x75023db96233c37a |+| 0x74f9d49b3189f1b0 |+| 0x74f16b7d00e30cf6 |+| 0x74e9025ed03f154c |+| 0x74e099409f9e0ab2 |+| 0x74d830226effed28 |+| 0x74cfc7043e64bcae |+| 0x74c75de60dcc7944 |+| 0x74bef4c7dd3722ea |+| 0x74b68ba9aca4b9a0 |+| 0x74ae228b7c153d66 |+| 0x74a5b96d4b88ae3c |+| 0x749d504f1aff0c22 |+| 0x7494e730ea785718 |+| 0x748c7e12b9f48f1e |+| 0x748414f48973b434 |+| 0x747babd658f5c65a |+| done
private theorem cost_3_1 : Band 2 68 3 1 :=
  0x77a2bb28fae0cb66 |+| 0x779a521a0254d01e |+| 0x785cdcfa5cfd3c74 |+| 0x791f67dab7a895da |+| 0x79e1f2bb1256dc50 |+| 0x7aa47d9b6d080fd6 |+| 0x7b67087bc7bc306c |+| 0x7c29935c22733e12 |+| 0x7cec1e3c7d2d38c8 |+| 0x7daea91cd7ea208e |+| 0x7e7133fd32a9f564 |+| 0x7f33bedd8d6cb74a |+| 0x7ff649bde8326640 |+| 0x80b8d49e42fb0246 |+| 0x817b5f7e9dc68b5c |+| 0x823dea5ef8950182 |+| 0x8300753f536664b8 |+| 0x83c3001fae3ab4fe |+| 0x84858b000911f254 |+| 0x854815e063ec1cba |+| 0x860aa0c0bec93430 |+| 0x86cd2ba119a938b6 |+| 0x878fb681748c2a4c |+| 0x88524161cf7208f2 |+| 0x8914cc422a5ad4a8 |+| 0x89d7572285468d6e |+| 0x8a99e202e0353344 |+| 0x8b5c6ce33b26c62a |+| 0x8c1ef7c3961b4620 |+| 0x8ce182a3f112b326 |+| 0x8da40d844c0d0d3c |+| 0x8e669864a70a5462 |+| 0x8f292345020a8898 |+| 0x8febae255d0da9de |+| 0x90ae3905b813b834 |+| 0x9170c3e6131cb39a |+| 0x92334ec66e289c10 |+| 0x92f5d9a6c9377196 |+| 0x93b864872449342c |+| 0x947aef677f5de3d2 |+| 0x953d7a47da758088 |+| 0x9600052835900a4e |+| 0x96c2900890ad8124 |+| 0x97851ae8ebcde50a |+| 0x9847a5c946f13600 |+| 0x990a30a9a2177406 |+| 0x99ccbb89fd409f1c |+| 0x9a8f466a586cb742 |+| 0x9b51d14ab39bbc78 |+| 0x9c145c2b0ecdaebe |+| 0x9cd6e70b6a028e14 |+| 0x9d9971ebc53a5a7a |+| 0x9e5bfccc207513f0 |+| 0x9f1e87ac7bb2ba76 |+| 0x9fe1128cd6f34e0c |+| 0xa0a39d6d3236ceb2 |+| 0xa166284d8d7d3c68 |+| 0xa228b32de8c6972e |+| 0xa2eb3e0e4412df04 |+| 0xa3adc8ee9f6213ea |+| 0xa47053cefab435e0 |+| 0xa532deaf560944e6 |+| 0xa5f5698fb16140fc |+| 0xa6b7f4700cbc2a22 |+| 0xa77a7f50681a0058 |+| 0xa83d0a30c37ac39e |+| done
private theorem cost_4_0 : Band 4 66 4 0 :=
  0x76662b6b75c169fd |+| 0x765dc46eb651c381 |+| 0x76555d71f6e50a15 |+| 0x764cf675377b3db9 |+| 0x76448f7878145e6d |+| 0x763c287bb8b06c31 |+| 0x7633c17ef94f6705 |+| 0x762b5a8239f14ee9 |+| 0x7622f3857a9623dd |+| 0x761a8c88bb3de5e1 |+| 0x7612258bfbe894f5 |+| 0x7609be8f3c963119 |+| 0x760157927d46ba4d |+| 0x75f8f095bdfa3091 |+| 0x75f08998feb093e5 |+| 0x75e8229c3f69e449 |+| 0x75dfbb9f802621bd |+| 0x75d754a2c0e54c41 |+| 0x75ceeda601a763d5 |+| 0x75c686a9426c6879 |+| 0x75be1fac83345a2d |+| 0x75b5b8afc3ff38f1 |+| 0x75ad51b304cd04c5 |+| 0x75a4eab6459dbda9 |+| 0x759c83b98671639d |+| 0x75941cbcc747f6a1 |+| 0x758bb5c0082176b5 |+| 0x75834ec348fde3d9 |+| 0x757ae7c689dd3e0d |+| 0x757280c9cabf8551 |+| 0x756a19cd0ba4b9a5 |+| 0x7561b2d04c8cdb09 |+| 0x75594bd38d77e97d |+| 0x7550e4d6ce65e501 |+| 0x75487dda0f56cd95 |+| 0x754016dd504aa339 |+| 0x7537afe0914165ed |+| 0x752f48e3d23b15b1 |+| 0x7526e1e71337b285 |+| 0x751e7aea54373c69 |+| 0x751613ed9539b35d |+| 0x750dacf0d63f1761 |+| 0x750545f417476875 |+| 0x74fcdef75852a699 |+| 0x74f477fa9960d1cd |+| 0x74ec10fdda71ea11 |+| 0x74e3aa011b85ef65 |+| 0x74db43045c9ce1c9 |+| 0x74d2dc079db6c13d |+| 0x74ca750aded38dc1 |+| 0x74c20e0e1ff34755 |+| 0x74b9a7116115edf9 |+| 0x74b14014a23b81ad |+| 0x74a8d917e3640271 |+| 0x74a0721b248f7045 |+| 0x74980b1e65bdcb29 |+| 0x748fa421a6ef131d |+| 0x74873d24e8234821 |+| 0x747ed628295a6a35 |+| 0x74766f2b6a947959 |+| 0x746e082eabd1758d |+| 0x7465a131ed115ed1 |+| done
private theorem cost_4_1 : Band 3 66 4 1 :=
  0x78fead2e48c27355 |+| 0x78f646369c204f35 |+| 0x7a5b2fbd02c60d3d |+| 0x7bc01943696eb855 |+| 0x7d2502c9d01a507d |+| 0x7e89ec5036c8d5b5 |+| 0x7feed5d69d7a47fd |+| 0x8153bf5d042ea755 |+| 0x82b8a8e36ae5f3bd |+| 0x841d9269d1a02d35 |+| 0x85827bf0385d53bd |+| 0x86e765769f1d6755 |+| 0x884c4efd05e067fd |+| 0x89b138836ca655b5 |+| 0x8b162209d36f307d |+| 0x8c7b0b903a3af855 |+| 0x8ddff516a109ad3d |+| 0x8f44de9d07db4f35 |+| 0x90a9c8236eafde3d |+| 0x920eb1a9d5875a55 |+| 0x93739b303c61c37d |+| 0x94d884b6a33f19b5 |+| 0x963d6e3d0a1f5cfd |+| 0x97a257c371028d55 |+| 0x99074149d7e8aabd |+| 0x9a6c2ad03ed1b535 |+| 0x9bd11456a5bdacbd |+| 0x9d35fddd0cac9155 |+| 0x9e9ae763739e62fd |+| 0x9fffd0e9da9321b5 |+| 0xa164ba70418acd7d |+| 0xa2c9a3f6a8856655 |+| 0xa42e8d7d0f82ec3d |+| 0xa593770376835f35 |+| 0xa6f86089dd86bf3d |+| 0xa85d4a10448d0c55 |+| 0xa9c23396ab96467d |+| 0xab271d1d12a26db5 |+| 0xac8c06a379b181fd |+| 0xadf0f029e0c38355 |+| 0xaf55d9b047d871bd |+| 0xb0bac336aef04d35 |+| 0xb21facbd160b15bd |+| 0xb38496437d28cb55 |+| 0xb4e97fc9e4496dfd |+| 0xb64e69504b6cfdb5 |+| 0xb7b352d6b2937a7d |+| 0xb9183c5d19bce455 |+| 0xba7d25e380e93b3d |+| 0xbbe20f69e8187f35 |+| 0xbd46f8f04f4ab03d |+| 0xbeabe276b67fce55 |+| 0xc010cbfd1db7d97d |+| 0xc175b58384f2d1b5 |+| 0xc2da9f09ec30b6fd |+| 0xc43f889053718955 |+| 0xc5a47216bab548bd |+| 0xc7095b9d21fbf535 |+| 0xc86e452389458ebd |+| 0xc9d32ea9f0921555 |+| 0xcb38183057e188fd |+| 0xcc9d01b6bf33e9b5 |+| 0xce01eb3d2689377d |+| done
private theorem cost_4_2 : Band 2 66 4 2 :=
  0x7a3403edf22fe17d |+| 0x7a2b9d21665a2a89 |+| 0x7a233654da85ea1d |+| 0x7c2f8f6ab0c03f6d |+| 0x7e3be8808709360d |+| 0x804841965d60cdfd |+| 0x82549aac33c7073d |+| 0x8460f3c20a3be1cd |+| 0x866d4cd7e0bf5dad |+| 0x8879a5edb7517add |+| 0x8a85ff038df2395d |+| 0x8c92581964a1992d |+| 0x8e9eb12f3b5f9a4d |+| 0x90ab0a45122c3cbd |+| 0x92b7635ae907807d |+| 0x94c3bc70bff1658d |+| 0x96d0158696e9ebed |+| 0x98dc6e9c6df1139d |+| 0x9ae8c7b24506dc9d |+| 0x9cf520c81c2b46ed |+| 0x9f0179ddf35e528d |+| 0xa10dd2f3ca9fff7d |+| 0xa31a2c09a1f04dbd |+| 0xa526851f794f3d4d |+| 0xa732de3550bcce2d |+| 0xa93f374b2839005d |+| 0xab4b9060ffc3d3dd |+| 0xad57e976d75d48ad |+| 0xaf64428caf055ecd |+| 0xb1709ba286bc163d |+| 0xb37cf4b85e816efd |+| 0xb5894dce3655690d |+| 0xb795a6e40e38046d |+| 0xb9a1fff9e629411d |+| 0xbbae590fbe291f1d |+| 0xbdbab22596379e6d |+| 0xbfc70b3b6e54bf0d |+| 0xc1d36451468080fd |+| 0xc3dfbd671ebae43d |+| 0xc5ec167cf703e8cd |+| 0xc7f86f92cf5b8ead |+| 0xca04c8a8a7c1d5dd |+| 0xcc1121be8036be5d |+| 0xce1d7ad458ba482d |+| 0xd029d3ea314c734d |+| 0xd2362d0009ed3fbd |+| 0xd4428615e29cad7d |+| 0xd64edf2bbb5abc8d |+| 0xd85b384194276ced |+| 0xda6791576d02be9d |+| 0xdc73ea6d45ecb19d |+| 0xde8043831ee545ed |+| 0xe08c9c98f7ec7b8d |+| 0xe298f5aed102527d |+| 0xe4a54ec4aa26cabd |+| 0xe6b1a7da8359e44d |+| 0xe8be00f05c9b9f2d |+| 0xeaca5a0635ebfb5d |+| 0xecd6b31c0f4af8dd |+| 0xeee30c31e8b897ad |+| 0xf0ef6547c234d7cd |+| 0xf2fbbe5d9bbfb93d |+| 0xf508177375593bfd |+| 0xf71470894f01600d |+| done
private theorem cost_5_0 : Band 5 65 5 0 :=
  0x7636b652555cf33e |+| 0x762e514be6e6075c |+| 0x7625ec457872088a |+| 0x761d873f0a00f6c8 |+| 0x761522389b92d216 |+| 0x760cbd322d279a74 |+| 0x7604582bbebf4fe2 |+| 0x75fbf3255059f260 |+| 0x75f38e1ee1f781ee |+| 0x75eb29187397fe8c |+| 0x75e2c412053b683a |+| 0x75da5f0b96e1bef8 |+| 0x75d1fa05288b02c6 |+| 0x75c994feba3733a4 |+| 0x75c12ff84be65192 |+| 0x75b8caf1dd985c90 |+| 0x75b065eb6f4d549e |+| 0x75a800e5010539bc |+| 0x759f9bde92c00bea |+| 0x759736d8247dcb28 |+| 0x758ed1d1b63e7776 |+| 0x75866ccb480210d4 |+| 0x757e07c4d9c89742 |+| 0x7575a2be6b920ac0 |+| 0x756d3db7fd5e6b4e |+| 0x7564d8b18f2db8ec |+| 0x755c73ab20fff39a |+| 0x75540ea4b2d51b58 |+| 0x754ba99e44ad3026 |+| 0x75434497d6883204 |+| 0x753adf91686620f2 |+| 0x75327a8afa46fcf0 |+| 0x752a15848c2ac5fe |+| 0x7521b07e1e117c1c |+| 0x75194b77affb1f4a |+| 0x7510e67141e7af88 |+| 0x7508816ad3d72cd6 |+| 0x75001c6465c99734 |+| 0x74f7b75df7beeea2 |+| 0x74ef525789b73320 |+| 0x74e6ed511bb264ae |+| 0x74de884aadb0834c |+| 0x74d623443fb18efa |+| 0x74cdbe3dd1b587b8 |+| 0x74c5593763bc6d86 |+| 0x74bcf430f5c64064 |+| 0x74b48f2a87d30052 |+| 0x74ac2a2419e2ad50 |+| 0x74a3c51dabf5475e |+| 0x749b60173e0ace7c |+| 0x7492fb10d02342aa |+| 0x748a960a623ea3e8 |+| 0x74823103f45cf236 |+| 0x7479cbfd867e2d94 |+| 0x747166f718a25602 |+| 0x746901f0aac96b80 |+| 0x74609cea3cf36e0e |+| 0x745837e3cf205dac |+| 0x744fd2dd61503a5a |+| 0x74476dd6f3830418 |+| done
private theorem cost_5_1 : Band 4 65 5 1 :=
  0x7afd59f18273c6ca |+| 0x7af4f4e600ed961e |+| 0x7cfc3ce752c2c224 |+| 0x7f0384e8a49adb3a |+| 0x810acce9f675e160 |+| 0x831214eb4853d496 |+| 0x85195cec9a34b4dc |+| 0x8720a4edec188232 |+| 0x8927ecef3dff3c98 |+| 0x8b2f34f08fe8e40e |+| 0x8d367cf1e1d57894 |+| 0x8f3dc4f333c4fa2a |+| 0x91450cf485b768d0 |+| 0x934c54f5d7acc486 |+| 0x95539cf729a50d4c |+| 0x975ae4f87ba04322 |+| 0x99622cf9cd9e6608 |+| 0x9b6974fb1f9f75fe |+| 0x9d70bcfc71a37304 |+| 0x9f7804fdc3aa5d1a |+| 0xa17f4cff15b43440 |+| 0xa386950067c0f876 |+| 0xa58ddd01b9d0a9bc |+| 0xa79525030be34812 |+| 0xa99c6d045df8d378 |+| 0xaba3b505b0114bee |+| 0xadaafd07022cb174 |+| 0xafb24508544b040a |+| 0xb1b98d09a66c43b0 |+| 0xb3c0d50af8907066 |+| 0xb5c81d0c4ab78a2c |+| 0xb7cf650d9ce19102 |+| 0xb9d6ad0eef0e84e8 |+| 0xbbddf510413e65de |+| 0xbde53d11937133e4 |+| 0xbfec8512e5a6eefa |+| 0xc1f3cd1437df9720 |+| 0xc3fb15158a1b2c56 |+| 0xc6025d16dc59ae9c |+| 0xc809a5182e9b1df2 |+| 0xca10ed1980df7a58 |+| 0xcc18351ad326c3ce |+| 0xce1f7d1c2570fa54 |+| 0xd026c51d77be1dea |+| 0xd22e0d1eca0e2e90 |+| 0xd43555201c612c46 |+| 0xd63c9d216eb7170c |+| 0xd843e522c10feee2 |+| 0xda4b2d24136bb3c8 |+| 0xdc52752565ca65be |+| 0xde59bd26b82c04c4 |+| 0xe06105280a9090da |+| 0xe2684d295cf80a00 |+| 0xe46f952aaf627036 |+| 0xe676dd2c01cfc37c |+| 0xe87e252d544003d2 |+| 0xea856d2ea6b33138 |+| 0xec8cb52ff9294bae |+| 0xee93fd314ba25334 |+| 0xf09b45329e1e47ca |+| 0xf2a28d33f09d2970 |+| done
private theorem cost_5_2 : Band 3 65 5 2 :=
  0x7eb2009d167cc368 |+| 0x7ea99bbcb5c2ffe8 |+| 0x7ea136dc550ab2f0 |+| 0x823e664510f66ba2 |+| 0x85db95adccf0c5a4 |+| 0x8978c51688f9c0f6 |+| 0x8d15f47f45115d98 |+| 0x90b323e801379b8a |+| 0x94505350bd6c7acc |+| 0x97ed82b979affb5e |+| 0x9b8ab22236021d40 |+| 0x9f27e18af262e072 |+| 0xa2c510f3aed244f4 |+| 0xa662405c6b504ac6 |+| 0xa9ff6fc527dcf1e8 |+| 0xad9c9f2de4783a5a |+| 0xb139ce96a122241c |+| 0xb4d6fdff5ddaaf2e |+| 0xb8742d681aa1db90 |+| 0xbc115cd0d777a942 |+| 0xbfae8c39945c1844 |+| 0xc34bbba2514f2896 |+| 0xc6e8eb0b0e50da38 |+| 0xca861a73cb612d2a |+| 0xce2349dc8880216c |+| 0xd1c0794545adb6fe |+| 0xd55da8ae02e9ede0 |+| 0xd8fad816c034c612 |+| 0xdc98077f7d8e3f94 |+| 0xe03536e83af65a66 |+| 0xe3d26650f86d1688 |+| 0xe76f95b9b5f273fa |+| 0xeb0cc522738672bc |+| 0xeea9f48b312912ce |+| 0xf24723f3eeda5430 |+| 0xf5e4535cac9a36e2 |+| 0xf98182c56a68bae4 |+| 0xfd1eb22e2845e036 |+| 0x100bbe196e631a6d8 |+| 0x1045910ffa42c0eca |+| 0x107f640686235180c |+| 0x10b936fd1204cc29e |+| 0x10f309f39de730e80 |+| 0x112cdcea29ca7fbb2 |+| 0x1166afe0b5aeb8a34 |+| 0x11a082d74193dba06 |+| 0x11da55cdcd79e8b28 |+| 0x121428c45960dfd9a |+| 0x124dfbbae548c115c |+| 0x1287ceb171318c66e |+| 0x12c1a1a7fd1b41cd0 |+| 0x12fb749e8905e1482 |+| 0x1335479514f16ad84 |+| 0x136f1a8ba0ddde7d6 |+| 0x13a8ed822ccb3c378 |+| 0x13e2c078b8b98406a |+| 0x141c936f44a8b5eac |+| 0x14566665d098d1e3e |+| 0x1490395c5c89d7f20 |+| 0x14ca0c52e87bc8152 |+| 0x1503df49746ea24d4 |+| 0x153db2400062669a6 |+| done
private theorem cost_6_0 : Band 6 63 6 0 :=
  0x76070350e1f7d49b |+| 0x75fea06be5478707 |+| 0x75f63d86e89a2683 |+| 0x75eddaa1ebefb30f |+| 0x75e577bcef482cab |+| 0x75dd14d7f2a39357 |+| 0x75d4b1f2f601e713 |+| 0x75cc4f0df96327df |+| 0x75c3ec28fcc755bb |+| 0x75bb8944002e70a7 |+| 0x75b3265f039878a3 |+| 0x75aac37a07056daf |+| 0x75a260950a754fcb |+| 0x7599fdb00de81ef7 |+| 0x75919acb115ddb33 |+| 0x758937e614d6847f |+| 0x7580d50118521adb |+| 0x7578721c1bd09e47 |+| 0x75700f371f520ec3 |+| 0x7567ac5222d66c4f |+| 0x755f496d265db6eb |+| 0x7556e68829e7ee97 |+| 0x754e83a32d751353 |+| 0x754620be3105251f |+| 0x753dbdd9349823fb |+| 0x75355af4382e0fe7 |+| 0x752cf80f3bc6e8e3 |+| 0x7524952a3f62aeef |+| 0x751c32454301620b |+| 0x7513cf6046a30237 |+| 0x750b6c7b4a478f73 |+| 0x750309964def09bf |+| 0x74faa6b15199711b |+| 0x74f243cc5546c587 |+| 0x74e9e0e758f70703 |+| 0x74e17e025caa358f |+| 0x74d91b1d6060512b |+| 0x74d0b838641959d7 |+| 0x74c8555367d54f93 |+| 0x74bff26e6b94325f |+| 0x74b78f896f56023b |+| 0x74af2ca4731abf27 |+| 0x74a6c9bf76e26923 |+| 0x749e66da7aad002f |+| 0x749603f57e7a844b |+| 0x748da110824af577 |+| 0x74853e2b861e53b3 |+| 0x747cdb4689f49eff |+| 0x747478618dcdd75b |+| 0x746c157c91a9fcc7 |+| 0x7463b29795890f43 |+| 0x745b4fb2996b0ecf |+| 0x7452eccd9d4ffb6b |+| 0x744a89e8a137d517 |+| 0x74422703a5229bd3 |+| 0x7439c41ea9104f9f |+| 0x74316139ad00f07b |+| done
private theorem cost_6_1 : Band 5 63 6 1 :=
  0x7d9e19f5ab1867bb |+| 0x7d95b701757c0e37 |+| 0x803f5da8d34e8bef |+| 0x82e904503123f6b7 |+| 0x8592aaf78efc4e8f |+| 0x883c519eecd79377 |+| 0x8ae5f8464ab5c56f |+| 0x8d8f9eeda896e477 |+| 0x90394595067af08f |+| 0x92e2ec3c6461e9b7 |+| 0x958c92e3c24bcfef |+| 0x9836398b2038a337 |+| 0x9adfe0327e28638f |+| 0x9d8986d9dc1b10f7 |+| 0xa0332d813a10ab6f |+| 0xa2dcd428980932f7 |+| 0xa5867acff604a78f |+| 0xa830217754030937 |+| 0xaad9c81eb20457ef |+| 0xad836ec6100893b7 |+| 0xb02d156d6e0fbc8f |+| 0xb2d6bc14cc19d277 |+| 0xb58062bc2a26d56f |+| 0xb82a09638836c577 |+| 0xbad3b00ae649a28f |+| 0xbd7d56b2445f6cb7 |+| 0xc026fd59a27823ef |+| 0xc2d0a4010093c837 |+| 0xc57a4aa85eb2598f |+| 0xc823f14fbcd3d7f7 |+| 0xcacd97f71af8436f |+| 0xcd773e9e791f9bf7 |+| 0xd020e545d749e18f |+| 0xd2ca8bed35771437 |+| 0xd574329493a733ef |+| 0xd81dd93bf1da40b7 |+| 0xdac77fe350103a8f |+| 0xdd71268aae492177 |+| 0xe01acd320c84f56f |+| 0xe2c473d96ac3b677 |+| 0xe56e1a80c905648f |+| 0xe817c1282749ffb7 |+| 0xeac167cf859187ef |+| 0xed6b0e76e3dbfd37 |+| 0xf014b51e42295f8f |+| 0xf2be5bc5a079aef7 |+| 0xf568026cfecceb6f |+| 0xf811a9145d2314f7 |+| 0xfabb4fbbbb7c2b8f |+| 0xfd64f66319d82f37 |+| 0x1000e9d0a78371fef |+| 0x102b843b1d698fdb7 |+| 0x10561ea5934fdc88f |+| 0x1080b910093658077 |+| 0x10ab537a7f1d0256f |+| 0x10d5ede4f503db777 |+| 0x1100884f6aeae368f |+| 0x112b22b9e0d21a2b7 |+| done
private theorem cost_6_2 : Band 4 63 6 2 :=
  0x84cfb5b821869be7 |+| 0x84c752ef0cb6af8f |+| 0x84bef025f7e839bf |+| 0x89f208f181815f6f |+| 0x8f2521bd0b29266f |+| 0x94583a8894df8ebf |+| 0x998b53541ea4985f |+| 0x9ebe6c1fa878434f |+| 0xa3f184eb325a8f8f |+| 0xa9249db6bc4b7d1f |+| 0xae57b682464b0bff |+| 0xb38acf4dd0593c2f |+| 0xb8bde8195a760daf |+| 0xbdf100e4e4a1807f |+| 0xc32419b06edb949f |+| 0xc857327bf9244a0f |+| 0xcd8a4b47837ba0cf |+| 0xd2bd64130de198df |+| 0xd7f07cde9856323f |+| 0xdd2395aa22d96cef |+| 0xe256ae75ad6b48ef |+| 0xe789c741380bc63f |+| 0xecbce00cc2bae4df |+| 0xf1eff8d84d78a4cf |+| 0xf72311a3d845060f |+| 0xfc562a6f6320089f |+| 0x10189433aee09ac7f |+| 0x106bc5c067901f1af |+| 0x10bef74d20408d82f |+| 0x111228d9d8f1e5fff |+| 0x11655a6691a42891f |+| 0x11b88bf34a575538f |+| 0x120bbd80030b6bf4f |+| 0x125eef0cbbc06cc5f |+| 0x12b22099747657abf |+| 0x130552262d2d2ca6f |+| 0x135883b2e5e4ebb6f |+| 0x13abb53f9e9d94dbf |+| 0x13fee6cc57572815f |+| 0x145218591011a564f |+| 0x14a549e5c8cd0cc8f |+| 0x14f87b7281895e41f |+| 0x154bacff3a4699cff |+| 0x159ede8bf304bf72f |+| 0x15f21018abc3cf2af |+| 0x164541a56483c8f7f |+| 0x169873321d44acd9f |+| 0x16eba4bed6067ad0f |+| 0x173ed64b8ec932dcf |+| 0x179207d8478cd4fdf |+| 0x17e5396500516133f |+| 0x18386af1b916d77ef |+| 0x188b9c7e71dd37def |+| 0x18dece0b2aa48253f |+| 0x1931ff97e36cb6ddf |+| 0x198531249c35d57cf |+| 0x19d862b154ffde30f |+| 0x1a2b943e0dcad0f9f |+| 0x1a7ec5cac696add7f |+| done
private theorem cost_6_3 : Band 3 63 6 3 :=
  0x86ac7a43a87c7313 |+| 0x86a417a5b478f3e7 |+| 0x869bb507c076eb43 |+| 0x86935269cc765927 |+| 0x8c6ddba406c1c6ab |+| 0x924864de41333dff |+| 0x9822ee187bcabf23 |+| 0x9dfd7752b6884a17 |+| 0xa3d8008cf16bdedb |+| 0xa9b289c72c757d6f |+| 0xaf8d130167a525d3 |+| 0xb5679c3ba2fad807 |+| 0xbb422575de76940b |+| 0xc11caeb01a1859df |+| 0xc6f737ea55e02983 |+| 0xccd1c12491ce02f7 |+| 0xd2ac4a5ecde1e63b |+| 0xd886d3990a1bd34f |+| 0xde615cd3467bca33 |+| 0xe43be60d8301cae7 |+| 0xea166f47bfadd56b |+| 0xeff0f881fc7fe9bf |+| 0xf5cb81bc397807e3 |+| 0xfba60af676962fd7 |+| 0x101809430b3da619b |+| 0x1075b1d6af1449d2f |+| 0x10d35a6a52ed4e293 |+| 0x113102fdf6c8b31c7 |+| 0x118eab919aa678acb |+| 0x11ec54253e869ed9f |+| 0x1249fcb8e26925a43 |+| 0x12a7a54c864e0d0b7 |+| 0x13054de02a35550fb |+| 0x1362f673ce1efdb0f |+| 0x13c09f07720b06ef3 |+| 0x141e479b15f970ca7 |+| 0x147bf02eb9ea3b42b |+| 0x14d998c25ddd6657f |+| 0x1537415601d2f20a3 |+| 0x1594e9e9a5cade597 |+| 0x15f2927d49c52b45b |+| 0x16503b10edc1d8cef |+| 0x16ade3a491c0e6f53 |+| 0x170b8c3835c255b87 |+| 0x176934cbd9c62518b |+| 0x17c6dd5f7dcc5515f |+| 0x182485f321d4e5b03 |+| 0x18822e86c5dfd6e77 |+| 0x18dfd71a69ed28bbb |+| 0x193d7fae0dfcdb2cf |+| 0x199b2841b20eee3b3 |+| 0x19f8d0d5562361e67 |+| 0x1a567968fa3a362eb |+| 0x1ab421fc9e536b13f |+| 0x1b11ca90426f00963 |+| 0x1b6f7323e68cf6b57 |+| 0x1bcd1bb78aad4d71b |+| 0x1c2ac44b2ed004caf |+| 0x1c886cded2f51cc13 |+| 0x1ce61572771c95547 |+| done
private theorem cost_7_0 : Band 7 61 7 0 :=
  0x75d797d20fa63212 |+| 0x75cf36e363ee9f18 |+| 0x75c6d5f4b839f92e |+| 0x75be75060c884054 |+| 0x75b6141760d9748a |+| 0x75adb328b52d95d0 |+| 0x75a5523a0984a426 |+| 0x759cf14b5dde9f8c |+| 0x7594905cb23b8802 |+| 0x758c2f6e069b5d88 |+| 0x7583ce7f5afe201e |+| 0x757b6d90af63cfc4 |+| 0x75730ca203cc6c7a |+| 0x756aabb35837f640 |+| 0x75624ac4aca66d16 |+| 0x7559e9d60117d0fc |+| 0x755188e7558c21f2 |+| 0x754927f8aa035ff8 |+| 0x7540c709fe7d8b0e |+| 0x7538661b52faa334 |+| 0x7530052ca77aa86a |+| 0x7527a43dfbfd9ab0 |+| 0x751f434f50837a06 |+| 0x7516e260a50c466c |+| 0x750e8171f997ffe2 |+| 0x750620834e26a668 |+| 0x74fdbf94a2b839fe |+| 0x74f55ea5f74cbaa4 |+| 0x74ecfdb74be4285a |+| 0x74e49cc8a07e8320 |+| 0x74dc3bd9f51bcaf6 |+| 0x74d3daeb49bbffdc |+| 0x74cb79fc9e5f21d2 |+| 0x74c3190df30530d8 |+| 0x74bab81f47ae2cee |+| 0x74b257309c5a1614 |+| 0x74a9f641f108ec4a |+| 0x74a1955345baaf90 |+| 0x749934649a6f5fe6 |+| 0x7490d375ef26fd4c |+| 0x7488728743e187c2 |+| 0x74801198989eff48 |+| 0x7477b0a9ed5f63de |+| 0x746f4fbb4222b584 |+| 0x7466eecc96e8f43a |+| 0x745e8dddebb22000 |+| 0x74562cef407e38d6 |+| 0x744dcc00954d3ebc |+| 0x74456b11ea1f31b2 |+| 0x743d0a233ef411b8 |+| 0x7434a93493cbdece |+| 0x742c4845e8a698f4 |+| 0x7423e7573d84402a |+| 0x741b86689264d470 |+| done
private theorem cost_7_1 : Band 6 61 7 1 :=
  0x80e1895c6749f62e |+| 0x80d928545cc9901e |+| 0x84252d76a5cb7bd4 |+| 0x87713298eed0549a |+| 0x8abd37bb37d81a70 |+| 0x8e093cdd80e2cd56 |+| 0x915541ffc9f06d4c |+| 0x94a147221300fa52 |+| 0x97ed4c445c147468 |+| 0x9b395166a52adb8e |+| 0x9e855688ee442fc4 |+| 0xa1d15bab3760710a |+| 0xa51d60cd807f9f60 |+| 0xa86965efc9a1bac6 |+| 0xabb56b1212c6c33c |+| 0xaf0170345beeb8c2 |+| 0xb24d7556a5199b58 |+| 0xb5997a78ee476afe |+| 0xb8e57f9b377827b4 |+| 0xbc3184bd80abd17a |+| 0xbf7d89dfc9e26850 |+| 0xc2c98f02131bec36 |+| 0xc61594245c585d2c |+| 0xc9619946a597bb32 |+| 0xccad9e68eeda0648 |+| 0xcff9a38b381f3e6e |+| 0xd345a8ad816763a4 |+| 0xd691adcfcab275ea |+| 0xd9ddb2f214007540 |+| 0xdd29b8145d5161a6 |+| 0xe075bd36a6a53b1c |+| 0xe3c1c258effc01a2 |+| 0xe70dc77b3955b538 |+| 0xea59cc9d82b255de |+| 0xeda5d1bfcc11e394 |+| 0xf0f1d6e215745e5a |+| 0xf43ddc045ed9c630 |+| 0xf789e126a8421b16 |+| 0xfad5e648f1ad5d0c |+| 0xfe21eb6b3b1b8c12 |+| 0x1016df08d848ca828 |+| 0x104b9f5afce00b14e |+| 0x10805fad21777a784 |+| 0x10b51fff460f18aca |+| 0x10e9e0516aa6e5b20 |+| 0x111ea0a38f3ee1886 |+| 0x115360f5b3d70c2fc |+| 0x11882147d86f65a82 |+| 0x11bce199fd07edf18 |+| 0x11f1a1ec21a0a50be |+| 0x1226623e46398af74 |+| 0x125b22906ad29fb3a |+| 0x128fe2e28f6be3410 |+| 0x12c4a334b405559f6 |+| 0x12f96386d89ef6cec |+| done
private theorem cost_7_2 : Band 5 61 7 2 :=
  0x8c83b04dda103b38 |+| 0x8c7b4f70f05c4254 |+| 0x8c72ee9406a9bff8 |+| 0x933bf0973d226ef2 |+| 0x9a04f29a73a9bf3c |+| 0xa0cdf49daa3fb0d6 |+| 0xa796f6a0e0e443c0 |+| 0xae5ff8a4179777fa |+| 0xb528faa74e594d84 |+| 0xbbf1fcaa8529c45e |+| 0xc2bafeadbc08dc88 |+| 0xc98400b0f2f69602 |+| 0xd04d02b429f2f0cc |+| 0xd71604b760fdece6 |+| 0xdddf06ba98178a50 |+| 0xe4a808bdcf3fc90a |+| 0xeb710ac10676a914 |+| 0xf23a0cc43dbc2a6e |+| 0xf9030ec775104d18 |+| 0xffcc10caac731112 |+| 0x1069512cde3e4765c |+| 0x10d5e14d11b647cf6 |+| 0x1142716d452f324e0 |+| 0x11af018d78a906e1a |+| 0x121b91adac23c58a4 |+| 0x128821cddf9f6e47e |+| 0x12f4b1ee131c011a8 |+| 0x1361420e46997e022 |+| 0x13cdd22e7a17e4fec |+| 0x143a624ead9736106 |+| 0x14a6f26ee11771370 |+| 0x1513828f14989672a |+| 0x158012af481aa5c34 |+| 0x15eca2cf7b9d9f28e |+| 0x165932efaf2182a38 |+| 0x16c5c30fe2a650332 |+| 0x17325330162c07d7c |+| 0x179ee35049b2a9916 |+| 0x180b73707d3a35600 |+| 0x18780390b0c2ab43a |+| 0x18e493b0e44c0b3c4 |+| 0x195123d117d65549e |+| 0x19bdb3f14b61896c8 |+| 0x1a2a44117eeda7a42 |+| 0x1a96d431b27aaff0c |+| 0x1b036451e608a2526 |+| 0x1b6ff47219977ec90 |+| 0x1bdc84924d274554a |+| 0x1c4914b280b7f5f54 |+| 0x1cb5a4d2b44990aae |+| 0x1d2234f2e7dc15758 |+| 0x1d8ec5131b6f84552 |+| 0x1dfb55334f03dd49c |+| 0x1e67e553829920536 |+| 0x1ed47573b62f4d720 |+| 0x1f410593e9c664a5a |+| done
private theorem cost_7_3 : Band 4 61 7 3 :=
  0x91ce3e290ac5ed08 |+| 0x91c5dd7741de6150 |+| 0x91bd7cc578f84c20 |+| 0x91b51c13b013ad78 |+| 0x9a1406aec0a6d2da |+| 0xa272f149d160020c |+| 0xaad1dbe4e23f3b0e |+| 0xb330c67ff3447de0 |+| 0xbb8fb11b046fca82 |+| 0xc3ee9bb615c120f4 |+| 0xcc4d865127388136 |+| 0xd4ac70ec38d5eb48 |+| 0xdd0b5b874a995f2a |+| 0xe56a46225c82dcdc |+| 0xedc930bd6e92645e |+| 0xf6281b5880c7f5b0 |+| 0xfe8705f3932390d2 |+| 0x106e5f08ea5a535c4 |+| 0x10f44db29b84ce486 |+| 0x117a3c5c4cb1a9d18 |+| 0x12002b05fde0e5f7a |+| 0x128619afaf1282bac |+| 0x130c08596046801ae |+| 0x1391f703117cde180 |+| 0x1417e5acc2b59cb22 |+| 0x149dd45673f0bbe94 |+| 0x1523c300252e3bbd6 |+| 0x15a9b1a9d66e1c2e8 |+| 0x162fa05387b05d3ca |+| 0x16b58efd38f4fee7c |+| 0x173b7da6ea3c012fe |+| 0x17c16c509b8564150 |+| 0x18475afa4cd127972 |+| 0x18cd49a3fe1f4bb64 |+| 0x1953384daf6fd0726 |+| 0x19d926f760c2b5cb8 |+| 0x1a5f15a11217fbc1a |+| 0x1ae5044ac36fa254c |+| 0x1b6af2f474c9a984e |+| 0x1bf0e19e262611520 |+| 0x1c76d047d784d9bc2 |+| 0x1cfcbef188e602c34 |+| 0x1d82ad9b3a498c676 |+| 0x1e089c44ebaf76a88 |+| 0x1e8e8aee9d17c186a |+| 0x1f1479984e826d01c |+| 0x1f9a6841ffef7919e |+| 0x202056ebb15ee5cf0 |+| 0x20a6459562d0b3212 |+| 0x212c343f1444e1104 |+| 0x21b222e8c5bb6f9c6 |+| 0x2238119277345ec58 |+| 0x22be003c28afae8ba |+| 0x2343eee5da2d5eeec |+| 0x23c9dd8f8bad6feee |+| 0x244fcc393d2fe18c0 |+| 0x24d5bae2eeb4b3c62 |+| done
private theorem cost_8_0 : Band 8 59 8 0 :=
  0x75a7f9c64296a5a9 |+| 0x759f9af908a5b0fd |+| 0x75973c2bceb7a961 |+| 0x758edd5e94cc8ed5 |+| 0x75867e915ae46159 |+| 0x757e1fc420ff20ed |+| 0x7575c0f6e71ccd91 |+| 0x756d6229ad3d6745 |+| 0x7565035c7360ee09 |+| 0x755ca48f398761dd |+| 0x755445c1ffb0c2c1 |+| 0x754be6f4c5dd10b5 |+| 0x754388278c0c4bb9 |+| 0x753b295a523e73cd |+| 0x7532ca8d187388f1 |+| 0x752a6bbfdeab8b25 |+| 0x75220cf2a4e67a69 |+| 0x7519ae256b2456bd |+| 0x75114f5831652021 |+| 0x7508f08af7a8d695 |+| 0x750091bdbdef7a19 |+| 0x74f832f084390aad |+| 0x74efd4234a858851 |+| 0x74e7755610d4f305 |+| 0x74df1688d7274ac9 |+| 0x74d6b7bb9d7c8f9d |+| 0x74ce58ee63d4c181 |+| 0x74c5fa212a2fe075 |+| 0x74bd9b53f08dec79 |+| 0x74b53c86b6eee58d |+| 0x74acddb97d52cbb1 |+| 0x74a47eec43b99ee5 |+| 0x749c201f0a235f29 |+| 0x7493c151d0900c7d |+| 0x748b628496ffa6e1 |+| 0x748303b75d722e55 |+| 0x747aa4ea23e7a2d9 |+| 0x7472461cea60046d |+| 0x7469e74fb0db5311 |+| 0x7461888277598ec5 |+| 0x745929b53ddab789 |+| 0x7450cae8045ecd5d |+| 0x74486c1acae5d041 |+| 0x74400d4d916fc035 |+| 0x7437ae8057fc9d39 |+| 0x742f4fb31e8c674d |+| 0x7426f0e5e51f1e71 |+| 0x741e9218abb4c2a5 |+| 0x7416334b724d53e9 |+| 0x740dd47e38e8d23d |+| 0x740575b0ff873da1 |+| done
private theorem cost_8_1 : Band 7 59 8 1 :=
  0x84c7175f6ab19021 |+| 0x84beb86eac1b0139 |+| 0x88ad1c37011a3ea1 |+| 0x8c9b7fff561c6919 |+| 0x9089e3c7ab2180a1 |+| 0x9478479000298539 |+| 0x9866ab58553476e1 |+| 0x9c550f20aa425599 |+| 0xa04372e8ff532161 |+| 0xa431d6b15466da39 |+| 0xa8203a79a97d8021 |+| 0xac0e9e41fe971319 |+| 0xaffd020a53b39321 |+| 0xb3eb65d2a8d30039 |+| 0xb7d9c99afdf55a61 |+| 0xbbc82d63531aa199 |+| 0xbfb6912ba842d5e1 |+| 0xc3a4f4f3fd6df739 |+| 0xc79358bc529c05a1 |+| 0xcb81bc84a7cd0119 |+| 0xcf70204cfd00e9a1 |+| 0xd35e84155237bf39 |+| 0xd74ce7dda77181e1 |+| 0xdb3b4ba5fcae3199 |+| 0xdf29af6e51edce61 |+| 0xe3181336a7305839 |+| 0xe70676fefc75cf21 |+| 0xeaf4dac751be3319 |+| 0xeee33e8fa7098421 |+| 0xf2d1a257fc57c239 |+| 0xf6c0062051a8ed61 |+| 0xfaae69e8a6fd0599 |+| 0xfe9ccdb0fc540ae1 |+| 0x1028b317951adfd39 |+| 0x106799541a70adca1 |+| 0x10a67f909fc6aa919 |+| 0x10e565cd251cd62a1 |+| 0x11244c09aa7330939 |+| 0x116332462fc9b9ce1 |+| 0x11a21882b52071d99 |+| 0x11e0febf3a7758b61 |+| 0x121fe4fbbfce6e639 |+| 0x125ecb384525b2e21 |+| 0x129db174ca7d26319 |+| 0x12dc97b14fd4c8521 |+| 0x131b7dedd52c99439 |+| 0x135a642a5a8499061 |+| 0x13994a66dfdcc7999 |+| 0x13d830a3653524fe1 |+| 0x141716dfea8db1339 |+| 0x1455fd1c6fe66c3a1 |+| 0x1494e358f53f56119 |+| done
private theorem cost_8_2 : Band 6 59 8 2 :=
  0x95cd48e1433d4351 |+| 0x95c4ea1ba5732195 |+| 0x95bc8b5607aa7661 |+| 0x9e1b76bc0bd09259 |+| 0xa67a622210054fa1 |+| 0xaed94d881448ae39 |+| 0xb73838ee189aae21 |+| 0xbf9724541cfb4f59 |+| 0xc7f60fba216a91e1 |+| 0xd054fb2025e875b9 |+| 0xd8b3e6862a74fae1 |+| 0xe112d1ec2f102159 |+| 0xe971bd5233b9e921 |+| 0xf1d0a8b838725239 |+| 0xfa2f941e3d395ca1 |+| 0x1028e7f84420f0859 |+| 0x10aed6aea46f35561 |+| 0x1134c56504be643b9 |+| 0x11bab41b650e7d361 |+| 0x1240a2d1c55f80459 |+| 0x12c6918825b16d6a1 |+| 0x134c803e860444a39 |+| 0x13d26ef4e65805f21 |+| 0x14585dab46acb1559 |+| 0x14de4c61a70246ce1 |+| 0x15643b180758c65b9 |+| 0x15ea29ce67b02ffe1 |+| 0x16701884c80883b59 |+| 0x16f6073b2861c1821 |+| 0x177bf5f188bbe9639 |+| 0x1801e4a7e916fb5a1 |+| 0x1887d35e4972f7659 |+| 0x190dc214a9cfdd861 |+| 0x1993b0cb0a2dadbb9 |+| 0x1a199f816a8c68061 |+| 0x1a9f8e37caec0c659 |+| 0x1b257cee2b4c9ada1 |+| 0x1bab6ba48bae13639 |+| 0x1c315a5aec1076021 |+| 0x1cb749114c73c2b59 |+| 0x1d3d37c7acd7f97e1 |+| 0x1dc3267e0d3d1a5b9 |+| 0x1e4915346da3254e1 |+| 0x1ecf03eace0a1a559 |+| 0x1f54f2a12e71f9721 |+| 0x1fdae1578edac2a39 |+| 0x2060d00def4475ea1 |+| 0x20e6bec44faf13459 |+| 0x216cad7ab01a9ab61 |+| 0x21f29c3110870c3b9 |+| 0x22788ae770f467d61 |+| 0x22fe799dd162ad859 |+| 0x2384685431d1dd4a1 |+| done
private theorem cost_8_3 : Band 5 59 8 3 :=
  0x9f88586d0b90d7f5 |+| 0x9f7ff9d28e932365 |+| 0x9f779b381196e55d |+| 0x9f6f3c9d949c1ddd |+| 0xaa579ba9637304b9 |+| 0xb53ffab5326ff565 |+| 0xc02859c10192efe1 |+| 0xcb10b8ccd0dbf42d |+| 0xd5f917d8a04b0249 |+| 0xe0e176e46fe01a35 |+| 0xebc9d5f03f9b3bf1 |+| 0xf6b234fc0f7c677d |+| 0x1019a9407df839cd9 |+| 0x10c82f313afb0dc05 |+| 0x1176b521f80042501 |+| 0x12253b12b507d77cd |+| 0x12d3c1037211cd469 |+| 0x138246f42f1e23ad5 |+| 0x1430cce4ec2cdab11 |+| 0x14df52d5a93df251d |+| 0x158dd8c666516a8f9 |+| 0x163c5eb72367436a5 |+| 0x16eae4a7e07f7ce21 |+| 0x17996a989d9a16f6d |+| 0x1847f0895ab711a89 |+| 0x18f6767a17d66cf75 |+| 0x19a4fc6ad4f828e31 |+| 0x1a53825b921c456bd |+| 0x1b02084c4f42c2919 |+| 0x1bb08e3d0c6ba0545 |+| 0x1c5f142dc996deb41 |+| 0x1d0d9a1e86c47db0d |+| 0x1dbc200f43f47d4a9 |+| 0x1e6aa6000126dd815 |+| 0x1f192bf0be5b9e551 |+| 0x1fc7b1e17b92bfc5d |+| 0x207637d238cc41d39 |+| 0x2124bdc2f608247e5 |+| 0x21d343b3b34667c61 |+| 0x2281c9a470870baad |+| 0x23304f952dca102c9 |+| 0x23ded585eb0f754b5 |+| 0x248d5b76a8573b071 |+| 0x253be16765a1615fd |+| 0x25ea675822ede8559 |+| 0x2698ed48e03ccfe85 |+| 0x274773399d8e18181 |+| 0x27f5f92a5ae1c0e4d |+| 0x28a47f1b1837ca4e9 |+| 0x2953050bd59034555 |+| 0x2a018afc92eafef91 |+| 0x2ab010ed50482a39d |+| 0x2b5e96de0da7b6179 |+| 0x2c0d1ccecb09a2925 |+| done
private theorem cost_8_4 : Band 4 59 8 4 :=
  0xa20c8d7e1b447789 |+| 0xa2042f0ebf133025 |+| 0xa1fbd09f62e35f49 |+| 0xa1f3723006b504f5 |+| 0xa1eb13c0aa882129 |+| 0xad7ae4574e6eb031 |+| 0xb90ab4edf29e65c9 |+| 0xc49a8584971741f1 |+| 0xd02a561b3bd944a9 |+| 0xdbba26b1e0e46df1 |+| 0xe749f7488638bdc9 |+| 0xf2d9c7df2bd63431 |+| 0xfe699875d1bcd129 |+| 0x109f9690c77ec94b1 |+| 0x1158939a31e657ec9 |+| 0x121190a39c5278f71 |+| 0x12ca8dad06c32c6a9 |+| 0x13838ab6713872471 |+| 0x143c87bfdbb24a8c9 |+| 0x14f584c94630b53b1 |+| 0x15ae81d2b0b3b2529 |+| 0x16677edc1b3b41d31 |+| 0x17207be585c763bc9 |+| 0x17d978eef058180f1 |+| 0x189275f85aed5eca9 |+| 0x194b7301c58737ef1 |+| 0x1a04700b3025a37c9 |+| 0x1abd6d149ac8a1731 |+| 0x1b766a1e057031d29 |+| 0x1c2f6727701c549b1 |+| 0x1ce86430dacd09cc9 |+| 0x1da1613a458251671 |+| 0x1e5a5e43b03c2b6a9 |+| 0x1f135b4d1afa97d71 |+| 0x1fcc585685bd96ac9 |+| 0x2085555ff08527eb1 |+| 0x213e52695b514b929 |+| 0x21f74f72c62201a31 |+| 0x22b04c7c30f74a1c9 |+| 0x236949859bd124ff1 |+| 0x2422468f06af924a9 |+| 0x24db4398719291ff1 |+| 0x259440a1dc7a241c9 |+| 0x264d3dab476648a31 |+| 0x27063ab4b256ff929 |+| 0x27bf37be1d4c48eb1 |+| 0x287834c7884624ac9 |+| 0x293131d0f34492d71 |+| 0x29ea2eda5e47936a9 |+| 0x2aa32be3c94f26671 |+| 0x2b5c28ed345b4bcc9 |+| 0x2c1525f69f6c039b1 |+| 0x2cce23000a814dd29 |+| 0x2d872009759b2a731 |+| 0x2e401d12e0b9997c9 |+| done
private theorem cost_9_0 : Band 9 57 9 0 :=
  0x757897e1be57d756 |+| 0x75703b0ad55f9d44 |+| 0x7567de33ec6a5042 |+| 0x755f815d0377f050 |+| 0x755724861a887d6e |+| 0x754ec7af319bf79c |+| 0x75466ad848b25eda |+| 0x753e0e015fcbb328 |+| 0x7535b12a76e7f486 |+| 0x752d54538e0722f4 |+| 0x7524f77ca5293e72 |+| 0x751c9aa5bc4e4700 |+| 0x75143dced3763c9e |+| 0x750be0f7eaa11f4c |+| 0x7503842101ceef0a |+| 0x74fb274a18ffabd8 |+| 0x74f2ca73303355b6 |+| 0x74ea6d9c4769eca4 |+| 0x74e210c55ea370a2 |+| 0x74d9b3ee75dfe1b0 |+| 0x74d157178d1f3fce |+| 0x74c8fa40a4618afc |+| 0x74c09d69bba6c33a |+| 0x74b84092d2eee888 |+| 0x74afe3bbea39fae6 |+| 0x74a786e50187fa54 |+| 0x749f2a0e18d8e6d2 |+| 0x7496cd37302cc060 |+| 0x748e7060478386fe |+| 0x748613895edd3aac |+| 0x747db6b27639db6a |+| 0x747559db8d996938 |+| 0x746cfd04a4fbe416 |+| 0x7464a02dbc614c04 |+| 0x745c4356d3c9a102 |+| 0x7453e67feb34e310 |+| 0x744b89a902a3122e |+| 0x74432cd21a142e5c |+| 0x743acffb3188379a |+| 0x7432732448ff2de8 |+| 0x742a164d60791146 |+| 0x7421b97677f5e1b4 |+| 0x74195c9f8f759f32 |+| 0x7410ffc8a6f849c0 |+| 0x7408a2f1be7de15e |+| 0x7400461ad606660c |+| 0x73f7e943ed91d7ca |+| 0x73ef8c6d05203698 |+| done
private theorem cost_9_1 : Band 8 57 9 1 :=
  0x894f4969a9635992 |+| 0x8946ec6515e8be1e |+| 0x8dd7aea856176984 |+| 0x926870eb964901fa |+| 0x96f9332ed67d8780 |+| 0x9b89f57216b4fa16 |+| 0xa01ab7b556ef59bc |+| 0xa4ab79f8972ca672 |+| 0xa93c3c3bd76ce038 |+| 0xadccfe7f17b0070e |+| 0xb25dc0c257f61af4 |+| 0xb6ee8305983f1bea |+| 0xbb7f4548d88b09f0 |+| 0xc010078c18d9e506 |+| 0xc4a0c9cf592bad2c |+| 0xc9318c1299806262 |+| 0xcdc24e55d9d804a8 |+| 0xd25310991a3293fe |+| 0xd6e3d2dc5a901064 |+| 0xdb74951f9af079da |+| 0xe0055762db53d060 |+| 0xe49619a61bba13f6 |+| 0xe926dbe95c23449c |+| 0xedb79e2c9c8f6252 |+| 0xf248606fdcfe6d18 |+| 0xf6d922b31d7064ee |+| 0xfb69e4f65de549d4 |+| 0xfffaa7399e5d1bca |+| 0x1048b697cded7dad0 |+| 0x1091c2bc01f5586e6 |+| 0x10dacee035fd6200c |+| 0x1123db046a059a642 |+| 0x116ce7289e0e01988 |+| 0x11b5f34cd216979de |+| 0x11feff71061f5c744 |+| 0x12480b953a28501ba |+| 0x129117b96e3172940 |+| 0x12da23dda23ac3dd6 |+| 0x13233001d64443f7c |+| 0x136c3c260a4df2e32 |+| 0x13b5484a3e57d09f8 |+| 0x13fe546e7261dd2ce |+| 0x14476092a66c188b4 |+| 0x14906cb6da7682baa |+| 0x14d978db0e811bbb0 |+| 0x152284ff428be38c6 |+| 0x156b91237696da2ec |+| 0x15b49d47aaa1ffa22 |+| 0x15fda96bdead53e68 |+| done
private theorem cost_9_2 : Band 7 57 9 2 :=
  0xa0ad1b9401a75438 |+| 0xa0a4beba8ef925f0 |+| 0xa09c61e11c4c6e30 |+| 0xaa91367ecd521372 |+| 0xb4860b1c7e665a04 |+| 0xbe7adfba2f8941e6 |+| 0xc86fb457e0bacb18 |+| 0xd26488f591faf59a |+| 0xdc595d934349c16c |+| 0xe64e3230f4a72e8e |+| 0xf04306cea6133d00 |+| 0xfa37db6c578decc2 |+| 0x1042cb00a09173dd4 |+| 0x10e2184a7baaf3036 |+| 0x1181659456c55c3e8 |+| 0x1220b2de31e0af8ea |+| 0x12c000280cfcecf3c |+| 0x135f4d71e81a146de |+| 0x13fe9abbc33825fd0 |+| 0x149de8059e5721a12 |+| 0x153d354f7977075a4 |+| 0x15dc82995497d7286 |+| 0x167bcfe32fb9910b8 |+| 0x171b1d2d0adc3503a |+| 0x17ba6a76e5ffc310c |+| 0x1859b7c0c1243b32e |+| 0x18f9050a9c499d6a0 |+| 0x19985254776fe9b62 |+| 0x1a379f9e529720174 |+| 0x1ad6ece82dbf408d6 |+| 0x1b763a3208e84b188 |+| 0x1c15877be4123fb8a |+| 0x1cb4d4c5bf3d1e6dc |+| 0x1d54220f9a68e737e |+| 0x1df36f5975959a170 |+| 0x1e92bca350c3370b2 |+| 0x1f3209ed2bf1be144 |+| 0x1fd1573707212f326 |+| 0x2070a480e2518a658 |+| 0x210ff1cabd82cfada |+| 0x21af3f1498b4ff0ac |+| 0x224e8c5e73e8187ce |+| 0x22edd9a84f1c1c040 |+| 0x238d26f22a5109a02 |+| 0x242c743c0586e1514 |+| 0x24cbc185e0bda3176 |+| 0x256b0ecfbbf54ef28 |+| 0x260a5c19972de4e2a |+| 0x26a9a963726764e7c |+| 0x2748f6ad4da1cf01e |+| done
private theorem cost_9_3 : Band 6 57 9 3 :=
  0xafcc4339aa71de30 |+| 0xafc3e68b58901d14 |+| 0xafbb89dd06afd280 |+| 0xafb32d2eb4d0fe74 |+| 0xbd250080211dc316 |+| 0xca96d3d18d909188 |+| 0xd808a722fa2969ca |+| 0xe57a7a7466e84bdc |+| 0xf2ec4dc5d3cd37be |+| 0x1005e211740d82d70 |+| 0x10dcff468ae092cf2 |+| 0x11b41c7ba1b603644 |+| 0x128b39b0b88dd4966 |+| 0x136256e5cf6806658 |+| 0x1439741ae64498d1a |+| 0x1510914ffd238bdac |+| 0x15e7ae851404df80e |+| 0x16becbba2ae893c40 |+| 0x1795e8ef41cea8a42 |+| 0x186d062458b71e214 |+| 0x194423596fa1f43b6 |+| 0x1a1b408e868f2af28 |+| 0x1af25dc39d7ec246a |+| 0x1bc97af8b470ba37c |+| 0x1ca0982dcb6512c5e |+| 0x1d77b562e25bcbf10 |+| 0x1e4ed297f954e5b92 |+| 0x1f25efcd1050601e4 |+| 0x1ffd0d02274e3b206 |+| 0x20d42a373e4e76bf8 |+| 0x21ab476c555112fba |+| 0x228264a16c560fd4c |+| 0x235981d6835d6d4ae |+| 0x24309f0b9a672b5e0 |+| 0x2507bc40b1734a0e2 |+| 0x25ded975c881c95b4 |+| 0x26b5f6aadf92a9456 |+| 0x278d13dff6a5e9cc8 |+| 0x286431150dbb8af0a |+| 0x293b4e4a24d38cb1c |+| 0x2a126b7f3bedef0fe |+| 0x2ae988b4530ab20b0 |+| 0x2bc0a5e96a29d5a32 |+| 0x2c97c31e814b59d84 |+| 0x2d6ee053986f3eaa6 |+| 0x2e45fd88af9584198 |+| 0x2f1d1abdc6be2a25a |+| 0x2ff437f2dde930cec |+| 0x30cb5527f5169814e |+| 0x31a2725d0c465ff80 |+| 0x32798f92237888782 |+| done
private theorem cost_9_4 : Band 5 57 9 4 :=
  0xb6acbbbef26c6c68 |+| 0xb6a45f3bc1571878 |+| 0xb69c02b890433b10 |+| 0xb693a6355f30d430 |+| 0xb68b49b22e1fe3d8 |+| 0xc5930708c7cab86a |+| 0xd49ac45f61beb38c |+| 0xe3a281b5fbfbd53e |+| 0xf2aa3f0c96821d80 |+| 0x101b1fc6331518c52 |+| 0x110b9b9b9cc6a21b4 |+| 0x11fc1771067cbdda6 |+| 0x12ec934670376c028 |+| 0x13dd0f1bd9f6ac93a |+| 0x14cd8af143ba7f8dc |+| 0x15be06c6ad82e4f0e |+| 0x16ae829c174fdcbd0 |+| 0x179efe71812166f22 |+| 0x188f7a46eaf783904 |+| 0x197ff61c54d232976 |+| 0x1a7071f1beb174078 |+| 0x1b60edc7289547e0a |+| 0x1c51699c927dae22c |+| 0x1d41e571fc6aa6cde |+| 0x1e326147665c31e20 |+| 0x1f22dd1cd0524f5f2 |+| 0x201358f23a4cff454 |+| 0x2103d4c7a44c41946 |+| 0x21f4509d0e50164c8 |+| 0x22e4cc7278587d6da |+| 0x23d54847e26576f7c |+| 0x24c5c41d4c7702eae |+| 0x25b63ff2b68d21470 |+| 0x26a6bbc820a7d20c2 |+| 0x2797379d8ac7153a4 |+| 0x2887b372f4eaead16 |+| 0x29782f485f1352d18 |+| 0x2a68ab1dc9404d3aa |+| 0x2b5926f33371da0cc |+| 0x2c49a2c89da7f947e |+| 0x2d3a1e9e07e2aaec0 |+| 0x2e2a9a737221eef92 |+| 0x2f1b1648dc65c56f4 |+| 0x300b921e46ae2e4e6 |+| 0x30fc0df3b0fb29968 |+| 0x31ec89c91b4cb747a |+| 0x32dd059e85a2d761c |+| 0x33cd8173effd89e4e |+| 0x34bdfd495a5cced10 |+| 0x35ae791ec4c0a6262 |+| 0x369ef4f42f290fe44 |+| 0x378f70c999960c0b6 |+| done
private theorem cost_10_0 : Band 10 54 10 0 :=
  0x754591f52046917d |+| 0x753d376ac9e2d96d |+| 0x7534dce073820e6d |+| 0x752c82561d24307d |+| 0x752427cbc6c93f9d |+| 0x751bcd4170713bcd |+| 0x751372b71a1c250d |+| 0x750b182cc3c9fb5d |+| 0x7502bda26d7abebd |+| 0x74fa6318172e6f2d |+| 0x74f2088dc0e50cad |+| 0x74e9ae036a9e973d |+| 0x74e15379145b0edd |+| 0x74d8f8eebe1a738d |+| 0x74d09e6467dcc54d |+| 0x74c843da11a2041d |+| 0x74bfe94fbb6a2ffd |+| 0x74b78ec5653548ed |+| 0x74af343b0f034eed |+| 0x74a6d9b0b8d441fd |+| 0x749e7f2662a8221d |+| 0x7496249c0c7eef4d |+| 0x748dca11b658a98d |+| 0x74856f87603550dd |+| 0x747d14fd0a14e53d |+| 0x7474ba72b3f766ad |+| 0x746c5fe85ddcd52d |+| 0x7464055e07c530bd |+| 0x745baad3b1b0795d |+| 0x745350495b9eaf0d |+| 0x744af5bf058fd1cd |+| 0x74429b34af83e19d |+| 0x743a40aa597ade7d |+| 0x7431e6200374c86d |+| 0x74298b95ad719f6d |+| 0x7421310b5771637d |+| 0x7418d6810174149d |+| 0x74107bf6ab79b2cd |+| 0x7408216c55823e0d |+| 0x73ffc6e1ff8db65d |+| 0x73f76c57a99c1bbd |+| 0x73ef11cd53ad6e2d |+| 0x73e6b742fdc1adad |+| 0x73de5cb8a7d8da3d |+| done
private theorem cost_10_1 : Band 9 54 10 1 :=
  0x8e79a56b878dec87 |+| 0x8e714a7e3ffd283b |+| 0x93a46b678c292553 |+| 0x98d78c50d8580f7b |+| 0x9e0aad3a2489e6b3 |+| 0xa33dce2370beaafb |+| 0xa870ef0cbcf65c53 |+| 0xada40ff60930fabb |+| 0xb2d730df556e8633 |+| 0xb80a51c8a1aefebb |+| 0xbd3d72b1edf26453 |+| 0xc270939b3a38b6fb |+| 0xc7a3b4848681f6b3 |+| 0xccd6d56dd2ce237b |+| 0xd209f6571f1d3d53 |+| 0xd73d17406b6f443b |+| 0xdc703829b7c43833 |+| 0xe1a35913041c193b |+| 0xe6d679fc5076e753 |+| 0xec099ae59cd4a27b |+| 0xf13cbbcee9354ab3 |+| 0xf66fdcb83598dffb |+| 0xfba2fda181ff6253 |+| 0x100d61e8ace68d1bb |+| 0x106093f741ad52e33 |+| 0x10b3c605d674477bb |+| 0x1106f8146b3b6ae53 |+| 0x115a2a230002bd1fb |+| 0x11ad5c3194ca3e2b3 |+| 0x12008e402991ee07b |+| 0x1253c04ebe59ccb53 |+| 0x12a6f25d5321da33b |+| 0x12fa246be7ea16833 |+| 0x134d567a7cb281a3b |+| 0x13a08889117b1b953 |+| 0x13f3ba97a643e457b |+| 0x1446eca63b0cdbeb3 |+| 0x149a1eb4cfd6024fb |+| 0x14ed50c3649f57853 |+| 0x154082d1f968db8bb |+| 0x1593b4e08e328e633 |+| 0x15e6e6ef22fc700bb |+| 0x163a18fdb7c680853 |+| 0x168d4b0c4c90bfcfb |+| 0x16e07d1ae15b2deb3 |+| done
private theorem cost_10_2 : Band 8 54 10 2 :=
  0xad22979fc8f78beb |+| 0xad1a3cdda23334cb |+| 0xad11e21b7b705433 |+| 0xb89ca01bfa236673 |+| 0xc4275e1c78e51a03 |+| 0xcfb21c1cf7b56ee3 |+| 0xdb3cda1d76946513 |+| 0xe6c7981df581fc93 |+| 0xf252561e747e3563 |+| 0xfddd141ef3890f83 |+| 0x10967d21f72a28af3 |+| 0x114f2901ff1caa7b3 |+| 0x1207d4e20710165c3 |+| 0x12c080c20f046c523 |+| 0x13792ca216f9ac5d3 |+| 0x1431d8821eefd67d3 |+| 0x14ea846226e6eab23 |+| 0x15a330422edee8fc3 |+| 0x165bdc2236d7d15b3 |+| 0x171488023ed1a3cf3 |+| 0x17cd33e246cc60583 |+| 0x1885dfc24ec806f63 |+| 0x193e8ba256c497a93 |+| 0x19f737825ec212713 |+| 0x1aafe36266c0774e3 |+| 0x1b688f426ebfc6403 |+| 0x1c213b2276bfff473 |+| 0x1cd9e7027ec122633 |+| 0x1d9292e286c32f943 |+| 0x1e4b3ec28ec626da3 |+| 0x1f03eaa296ca08353 |+| 0x1fbc96829eced3a53 |+| 0x20754262a6d4892a3 |+| 0x212dee42aedb28c43 |+| 0x21e69a22b6e2b2733 |+| 0x229f4602beeb26373 |+| 0x2357f1e2c6f484103 |+| 0x24109dc2cefecbfe3 |+| 0x24c949a2d709fe013 |+| 0x2581f582df161a193 |+| 0x263aa162e72320463 |+| 0x26f34d42ef3110883 |+| 0x27abf922f73feadf3 |+| 0x2864a502ff4faf4b3 |+| 0x291d50e307605dcc3 |+| 0x29d5fcc30f71f6623 |+| done
private theorem cost_10_3 : Band 7 54 10 3 :=
  0xc2995711ea8ca1af |+| 0xc290fc7ae494b7bb |+| 0xc288a1e3de9e444f |+| 0xc280474cd8a9476b |+| 0xd27b8f0f0339cd87 |+| 0xe276d6d12df05d73 |+| 0xf2721e9358ccf72f |+| 0x1026d665583cf9abb |+| 0x11268ae17aef84817 |+| 0x12263f5d9da46ff43 |+| 0x1325f3d9c05bbc03f |+| 0x1425a855e31568b0b |+| 0x15255cd205d175fa7 |+| 0x1625114e288fe3e13 |+| 0x1724c5ca4b50b264f |+| 0x18247a466e13e185b |+| 0x19242ec290d971437 |+| 0x1a23e33eb3a1619e3 |+| 0x1b2397bad66bb295f |+| 0x1c234c36f938642ab |+| 0x1d2300b31c07765c7 |+| 0x1e22b52f3ed8e92b3 |+| 0x1f2269ab61acbc96f |+| 0x20221e278482f09fb |+| 0x2121d2a3a75b85457 |+| 0x2221871fca367a883 |+| 0x23213b9bed13d067f |+| 0x2420f0180ff386e4b |+| 0x2520a49432d59dfe7 |+| 0x2620591055ba15b53 |+| 0x27200d8c78a0ee08f |+| 0x281fc2089b8a26f9b |+| 0x291f7684be75c0877 |+| 0x2a1f2b00e163bab23 |+| 0x2b1edf7d04541579f |+| 0x2c1e93f92746d0deb |+| 0x2d1e48754a3bece07 |+| 0x2e1dfcf16d33697f3 |+| 0x2f1db16d902d46baf |+| 0x301d65e9b3298493b |+| 0x311d1a65d62823097 |+| 0x321ccee1f929221c3 |+| 0x331c835e1c2c81cbf |+| 0x341c37da3f324218b |+| 0x351bec56623a63027 |+| 0x361ba0d28544e4893 |+| 0x371b554ea851c6acf |+| done
private theorem cost_10_4 : Band 6 54 10 4 :=
  0xcedddea24ec085d3 |+| 0xced584366995090b |+| 0xcecd29ca846b02cb |+| 0xcec4cf5e9f427313 |+| 0xcebc74f2ba1b59e3 |+| 0xe141321931867d9b |+| 0xf3c5ef3fa93ac7e3 |+| 0x1064aac66213838bb |+| 0x118cf698c997ed023 |+| 0x12b5426b3120e8e1b |+| 0x13dd8e3d98ae772a3 |+| 0x1505da10004097dbb |+| 0x162e25e267d74af63 |+| 0x175671b4cf729079b |+| 0x187ebd87371268663 |+| 0x19a709599eb6d2bbb |+| 0x1acf552c065fcf7a3 |+| 0x1bf7a0fe6e0d5ea1b |+| 0x1d1fecd0d5bf80323 |+| 0x1e4838a33d76342bb |+| 0x1f708475a5317a8e3 |+| 0x2098d0480cf15359b |+| 0x21c11c1a74b5be8e3 |+| 0x22e967ecdc7ebc2bb |+| 0x2411b3bf444c4c323 |+| 0x2539ff91ac1e6ea1b |+| 0x26624b6413f5237a3 |+| 0x278a97367bd06abbb |+| 0x28b2e308e3b044663 |+| 0x29db2edb4b94b079b |+| 0x2b037aadb37daef63 |+| 0x2c2bc6801b6b3fdbb |+| 0x2d541252835d632a3 |+| 0x2e7c5e24eb5418e1b |+| 0x2fa4a9f7534f61023 |+| 0x30ccf5c9bb4f3b8bb |+| 0x31f5419c2353a87e3 |+| 0x331d8d6e8b5ca7d9b |+| 0x3445d940f36a399e3 |+| 0x356e25135b7c5dcbb |+| 0x369670e5c39314623 |+| 0x37bebcb82bae5d61b |+| 0x38e7088a93ce38ca3 |+| 0x3a0f545cfbf2a69bb |+| 0x3b37a02f641ba6d63 |+| 0x3c5fec01cc493979b |+| 0x3d8837d4347b5e863 |+| 0x3eb083a69cb215fbb |+| done
private theorem cost_10_5 : Band 5 54 10 5 :=
  0xd20988071a3a0e5f |+| 0xd2012dc655dafec3 |+| 0xd1f8d385917d65af |+| 0xd1f07944cd214323 |+| 0xd1e81f0408c6971f |+| 0xd1dfc4c3446d61a3 |+| 0xe50bf4e1e43d556f |+| 0xf8382500848540cb |+| 0x10b64551f254523b7 |+| 0x11e90853dc67cfe33 |+| 0x131bcb55c682cd03f |+| 0x144e8e57b0a5499db |+| 0x158151599acf45b07 |+| 0x16b4145b8500c13c3 |+| 0x17e6d75d6f39bc40f |+| 0x19199a5f597a36beb |+| 0x1a4c5d6143c230b57 |+| 0x1b7f20632e11aa253 |+| 0x1cb1e3651868a30df |+| 0x1de4a66702c71b6fb |+| 0x1f176968ed2d134a7 |+| 0x204a2c6ad79a8a9e3 |+| 0x217cef6cc20f816af |+| 0x22afb26eac8bf7b0b |+| 0x23e27570970fed6f7 |+| 0x25153872819b62a73 |+| 0x2647fb746c2e5757f |+| 0x277abe7656c8cb81b |+| 0x28ad8178416abf247 |+| 0x29e0447a2c1432403 |+| 0x2b13077c16c524d4f |+| 0x2c45ca7e017d96e2b |+| 0x2d788d7fec3d88697 |+| 0x2eab5081d704f9693 |+| 0x2fde1383c1d3e9e1f |+| 0x3110d685acaa59d3b |+| 0x324399879788493e7 |+| 0x33765c89826db8223 |+| 0x34a91f8b6d5aa67ef |+| 0x35dbe28d584f1454b |+| 0x370ea58f434b01a37 |+| 0x384168912e4e6e6b3 |+| 0x39742b9319595aabf |+| 0x3aa6ee95046bc665b |+| 0x3bd9b196ef85b1987 |+| 0x3d0c7498daa71c443 |+| 0x3e3f379ac5d00668f |+| 0x3f71fa9cb1007006b |+| 0x40a4bd9e9c38591d7 |+| done
private theorem cost_11_0 : Band 11 51 11 0 :=
  0x75163f58963bf662 |+| 0x750de6c490d0f8ec |+| 0x75058e308b68e886 |+| 0x74fd359c8603c530 |+| 0x74f4dd0880a18eea |+| 0x74ec84747b4245b4 |+| 0x74e42be075e5e98e |+| 0x74dbd34c708c7a78 |+| 0x74d37ab86b35f872 |+| 0x74cb222465e2637c |+| 0x74c2c9906091bb96 |+| 0x74ba70fc5b4400c0 |+| 0x74b2186855f932fa |+| 0x74a9bfd450b15244 |+| 0x74a167404b6c5e9e |+| 0x74990eac462a5808 |+| 0x7490b61840eb3e82 |+| 0x74885d843baf120c |+| 0x748004f03675d2a6 |+| 0x7477ac5c313f8050 |+| 0x746f53c82c0c1b0a |+| 0x7466fb3426dba2d4 |+| 0x745ea2a021ae17ae |+| 0x74564a0c1c837998 |+| 0x744df178175bc892 |+| 0x744598e41237049c |+| 0x743d40500d152db6 |+| 0x7434e7bc07f643e0 |+| 0x742c8f2802da471a |+| 0x74243693fdc13764 |+| 0x741bddfff8ab14be |+| 0x7413856bf397df28 |+| 0x740b2cd7ee8796a2 |+| 0x7402d443e97a3b2c |+| 0x73fa7bafe46fccc6 |+| 0x73f2231bdf684b70 |+| 0x73e9ca87da63b72a |+| 0x73e171f3d5620ff4 |+| 0x73d9195fd06355ce |+| 0x73d0c0cbcb6788b8 |+| done
private theorem cost_11_1 : Band 10 51 11 1 :=
  0x94469a1948bff0f6 |+| 0x943e41182c4b201e |+| 0x9a13c07c63a68b34 |+| 0x9fe93fe09b04e35a |+| 0xa5bebf44d2662890 |+| 0xab943ea909ca5ad6 |+| 0xb169be0d41317a2c |+| 0xb73f3d71789b8692 |+| 0xbd14bcd5b0088008 |+| 0xc2ea3c39e778668e |+| 0xc8bfbb9e1eeb3a24 |+| 0xce953b025660faca |+| 0xd46aba668dd9a880 |+| 0xda4039cac5554346 |+| 0xe015b92efcd3cb1c |+| 0xe5eb389334554002 |+| 0xebc0b7f76bd9a1f8 |+| 0xf196375ba360f0fe |+| 0xf76bb6bfdaeb2d14 |+| 0xfd4136241278563a |+| 0x10316b5884a086c70 |+| 0x108ec34ec819b6fb6 |+| 0x10ec1b450b931600c |+| 0x1149733b4f0ca3d72 |+| 0x11a6cb319286607e8 |+| 0x12042327d6004bf6e |+| 0x12617b1e197a66404 |+| 0x12bed3145cf4af5aa |+| 0x131c2b0aa06f27460 |+| 0x13798300e3e9ce026 |+| 0x13d6daf72764a38fc |+| 0x143432ed6adfa7ee2 |+| 0x14918ae3ae5adb1d8 |+| 0x14eee2d9f1d63d1de |+| 0x154c3ad03551cdef4 |+| 0x15a992c678cd8d91a |+| 0x1606eabcbc497c050 |+| 0x166442b2ffc599496 |+| 0x16c19aa94341e55ec |+| 0x171ef29f86be60452 |+| 0x177c4a95ca3b09fc8 |+| done
private theorem cost_11_2 : Band 9 51 11 2 :=
  0xbb2e426f8d420e68 |+| 0xbb25e9999199aabc |+| 0xbb1d90c395f2bd98 |+| 0xc83e37fbc1855922 |+| 0xd55edf33ed2695fc |+| 0xe27f866c18d67426 |+| 0xefa02da44494f3a0 |+| 0xfcc0d4dc7062146a |+| 0x109e17c149c3dd684 |+| 0x11702234cc82839ee |+| 0x12422ca84f4213ea8 |+| 0x1314371bd2028e4b2 |+| 0x13e6418f54c3f2c0c |+| 0x14b84c02d786414b6 |+| 0x158a56765a4979eb0 |+| 0x165c60e9dd0d9c9fa |+| 0x172e6b5d5fd2a9694 |+| 0x180075d0e298a047e |+| 0x18d28044655f813b8 |+| 0x19a48ab7e8274c442 |+| 0x1a76952b6af00161c |+| 0x1b489f9eedb9a0946 |+| 0x1c1aaa12708429dc0 |+| 0x1cecb485f34f9d38a |+| 0x1dbebef9761bfaaa4 |+| 0x1e90c96cf8e94230e |+| 0x1f62d3e07bb773cc8 |+| 0x2034de53fe868f7d2 |+| 0x2106e8c781569542c |+| 0x21d8f33b0427851d6 |+| 0x22aafdae86f95f0d0 |+| 0x237d082209cc2311a |+| 0x244f12958c9fd12b4 |+| 0x25211d090f746959e |+| 0x25f3277c9249eb9d8 |+| 0x26c531f0152057f62 |+| 0x27973c6397f7ae63c |+| 0x286946d71acfeee66 |+| 0x293b514a9da9197e0 |+| 0x2a0d5bbe20832e2aa |+| 0x2adf6631a35e2cec4 |+| 0x2bb170a5263a15c2e |+| done
private theorem cost_11_3 : Band 8 51 11 3 :=
  0xd7f03017707ac278 |+| 0xd7e7d76c959ecbf8 |+| 0xd7df7ec1bac44c00 |+| 0xd7d72616dfeb4290 |+| 0xea5be21ea7f1a672 |+| 0xfce09e26701e1424 |+| 0x10f655a2e38708ba6 |+| 0x121ea163600e90cf8 |+| 0x1346ed23dc987981a |+| 0x146f38e45924c2d0c |+| 0x159784a4d5b36cbce |+| 0x16bfd065524477460 |+| 0x17e81c25ced7e26c2 |+| 0x191067e64b6dae2f4 |+| 0x1a38b3a6c805da8f6 |+| 0x1b60ff6744a0678c8 |+| 0x1c894b27c13d5526a |+| 0x1db196e83ddca35dc |+| 0x1ed9e2a8ba7e5231e |+| 0x20022e69372261a30 |+| 0x212a7a29b3c8d1b12 |+| 0x2252c5ea3071a25c4 |+| 0x237b11aaad1cd3a46 |+| 0x24a35d6b29ca65898 |+| 0x25cba92ba67a580ba |+| 0x26f3f4ec232cab2ac |+| 0x281c40ac9fe15ee6e |+| 0x29448c6d1c9873400 |+| 0x2a6cd82d9951e8362 |+| 0x2b9523ee160dbdc94 |+| 0x2cbd6fae92cbf3f96 |+| 0x2de5bb6f0f8c8ac68 |+| 0x2f0e072f8c4f8230a |+| 0x303652f00914da37c |+| 0x315e9eb085dc92dbe |+| 0x3286ea7102a6ac1d0 |+| 0x33af36317f7325fb2 |+| 0x34d781f1fc4200764 |+| 0x35ffcdb279133b8e6 |+| 0x37281972f5e6d7438 |+| 0x3850653372bcd395a |+| 0x3978b0f3ef953084c |+| 0x3aa0fcb46c6fee10e |+| done
private theorem cost_11_4 : Band 7 51 11 4 :=
  0xea8c5d6d68a74838 |+| 0xea8404edae97bee4 |+| 0xea7bac6df489ac18 |+| 0xea7353ee3a7d0fd4 |+| 0xea6afb6e8071ea18 |+| 0x1006cb839b4cf7942 |+| 0x1166e7504e9762efc |+| 0x12c7031d01e660b46 |+| 0x14271ee9b539f0e20 |+| 0x15873ab668921378a |+| 0x16e756831beec8784 |+| 0x1847724fcf500fe0e |+| 0x19a78e1c82b5e9b28 |+| 0x1b07a9e9362055ed2 |+| 0x1c67c5b5e98f5490c |+| 0x1dc7e1829d02e59d6 |+| 0x1f27fd4f507b09130 |+| 0x2088191c03f7bef1a |+| 0x21e834e8b77907394 |+| 0x234850b56afee1e9e |+| 0x24a86c821e894f038 |+| 0x2608884ed2184e862 |+| 0x2768a41b85abe071c |+| 0x28c8bfe8394404c66 |+| 0x2a28dbb4ece0bb840 |+| 0x2b88f781a08204aaa |+| 0x2ce9134e5427e03a4 |+| 0x2e492f1b07d24e32e |+| 0x2fa94ae7bb814e948 |+| 0x310966b46f34e15f2 |+| 0x3269828122ed0692c |+| 0x33c99e4dd6a9be2f6 |+| 0x3529ba1a8a6b08350 |+| 0x3689d5e73e30e4a3a |+| 0x37e9f1b3f1fb537b4 |+| 0x394a0d80a5ca54bbe |+| 0x3aaa294d599de8658 |+| 0x3c0a451a0d760e782 |+| 0x3d6a60e6c152c6f3c |+| 0x3eca7cb3753411d86 |+| 0x402a98802919ef260 |+| 0x418ab44cdd045edca |+| 0x42ead01990f360fc4 |+| 0x444aebe644e6f584e |+| done
private theorem cost_11_5 : Band 6 51 11 5 :=
  0xf302c535f02e6260 |+| 0xf2fa6ce156eb4638 |+| 0xf2f2148cbda9a098 |+| 0xf2e9bc3824697180 |+| 0xf2e163e38b2ab8f0 |+| 0xf2d90b8ef1ed76e8 |+| 0x10a70b41dd5e4771a |+| 0x122085cacba536edc |+| 0x139a0053b9f3a5e2e |+| 0x15137adca84994510 |+| 0x168cf56596a702382 |+| 0x18066fee850bef984 |+| 0x197fea7773785c716 |+| 0x1af9650061ec48c38 |+| 0x1c72df895067b48ea |+| 0x1dec5a123eea9fd2c |+| 0x1f65d49b2d750a8fe |+| 0x20df4f241c06f4c60 |+| 0x2258c9ad0aa05e752 |+| 0x23d24435f941479d4 |+| 0x254bbebee7e9b03e6 |+| 0x26c53947d69998588 |+| 0x283eb3d0c550ffeba |+| 0x29b82e59b40fe6f7c |+| 0x2b31a8e2a2d64d7ce |+| 0x2cab236b91a4337b0 |+| 0x2e249df4807998f22 |+| 0x2f9e187d6f567de24 |+| 0x311793065e3ae24b6 |+| 0x32910d8f4d26c62d8 |+| 0x340a88183c1a2988a |+| 0x358402a12b150c5cc |+| 0x36fd7d2a1a176ea9e |+| 0x3876f7b3092150700 |+| 0x39f0723bf832b1af2 |+| 0x3b69ecc4e74b92674 |+| 0x3ce3674dd66bf2986 |+| 0x3e5ce1d6c593d2428 |+| 0x3fd65c5fb4c33165a |+| 0x414fd6e8a3fa1001c |+| 0x42c9517193386e16e |+| 0x4442cbfa827e4ba50 |+| 0x45bc468371cba8ac2 |+| 0x4735c10c6120852c4 |+| 0x48af3b95507ce1256 |+| done
private theorem cost_12_0 : Band 12 48 12 0 :=
  0x74e3490a33faab29 |+| 0x74daf2c2c1242fb5 |+| 0x74d29c7b4e50a151 |+| 0x74ca4633db7ffffd |+| 0x74c1efec68b24bb9 |+| 0x74b999a4f5e78485 |+| 0x74b1435d831faa61 |+| 0x74a8ed16105abd4d |+| 0x74a096ce9d98bd49 |+| 0x749840872ad9aa55 |+| 0x748fea3fb81d8471 |+| 0x748793f845644b9d |+| 0x747f3db0d2adffd9 |+| 0x7476e7695ffaa125 |+| 0x746e9121ed4a2f81 |+| 0x74663ada7a9caaed |+| 0x745de49307f21369 |+| 0x74558e4b954a68f5 |+| 0x744d380422a5ab91 |+| 0x7444e1bcb003db3d |+| 0x743c8b753d64f7f9 |+| 0x7434352dcac901c5 |+| 0x742bdee6582ff8a1 |+| 0x7423889ee599dc8d |+| 0x741b32577306ad89 |+| 0x7412dc1000766b95 |+| 0x740a85c88de916b1 |+| 0x74022f811b5eaedd |+| 0x73f9d939a8d73419 |+| 0x73f182f23652a665 |+| 0x73e92caac3d105c1 |+| 0x73e0d6635152522d |+| 0x73d8801bded68ba9 |+| 0x73d029d46c5db235 |+| 0x73c7d38cf9e7c5d1 |+| 0x73bf7d458774c67d |+| done
private theorem cost_12_1 : Band 11 48 12 1 :=
  0x9ab247438a563143 |+| 0x9aa9f084da991b47 |+| 0xa121ceba3ebfbbc3 |+| 0xa799acefa2e9494f |+| 0xae118b250715c3eb |+| 0xb489695a6b452b97 |+| 0xbb01478fcf778053 |+| 0xc17925c533acc21f |+| 0xc7f103fa97e4f0fb |+| 0xce68e22ffc200ce7 |+| 0xd4e0c065605e15e3 |+| 0xdb589e9ac49f0bef |+| 0xe1d07cd028e2ef0b |+| 0xe8485b058d29bf37 |+| 0xeec0393af1737c73 |+| 0xf538177055c026bf |+| 0xfbaff5a5ba0fbe1b |+| 0x10227d3db1e624287 |+| 0x1089fb21082b7b403 |+| 0x10f179045e710128f |+| 0x1158f6e7b4b6b5e2b |+| 0x11c074cb0afc996d7 |+| 0x1227f2ae6142abc93 |+| 0x128f7091b788ecf5f |+| 0x12f6ee750dcf5cf3b |+| 0x135e6c586415fbc27 |+| 0x13c5ea3bba5cc9623 |+| 0x142d681f10a3c5d2f |+| 0x1494e60266eaf114b |+| 0x14fc63e5bd324b277 |+| 0x1563e1c91379d40b3 |+| 0x15cb5fac69c18bbff |+| 0x1632dd8fc0097245b |+| 0x169a5b731651879c7 |+| 0x1701d9566c99cbc43 |+| 0x17695739c2e23ebcf |+| 0x17d0d51d192ae086b |+| done
private theorem cost_12_2 : Band 10 48 12 2 :=
  0xcacfa1f3b2b575b5 |+| 0xcac74b3502f6e931 |+| 0xcabef4765339d335 |+| 0xd97585114c79dbbd |+| 0xe82c15ac45c88595 |+| 0xf6e2a6473f25d0bd |+| 0x1059936e23891bd35 |+| 0x1144fc77d320c4afd |+| 0x1230658182b957a15 |+| 0x131bce8b3252d4a7d |+| 0x14073794e1ed3bc35 |+| 0x14f2a09e91888cf3d |+| 0x15de09a84124c8395 |+| 0x16c972b1f0c1ed93d |+| 0x17b4dbbba05ffd035 |+| 0x18a044c54ffef687d |+| 0x198badceff9eda215 |+| 0x1a7716d8af3fa7cfd |+| 0x1b627fe25ee15f935 |+| 0x1c4de8ec0e84016bd |+| 0x1d3951f5be278d595 |+| 0x1e24baff6dcc035bd |+| 0x1f1024091d7163735 |+| 0x1ffb8d12cd17ad9fd |+| 0x20e6f61c7cbee1e15 |+| 0x21d25f262c670037d |+| 0x22bdc82fdc1008a35 |+| 0x23a931398bb9fb23d |+| 0x24949a433b64d7b95 |+| 0x2580034ceb109e63d |+| 0x266b6c569abd4f235 |+| 0x2756d5604a6ae9f7d |+| 0x28423e69fa196ee15 |+| 0x292da773a9c8dddfd |+| 0x2a19107d597936f35 |+| 0x2b047987092a7a1bd |+| 0x2befe290b8dca7595 |+| 0x2cdb4b9a688fbeabd |+| done
private theorem cost_12_3 : Band 9 48 12 3 :=
  0xefd03d83efe55e89 |+| 0xefc7e6f060f33f31 |+| 0xefbf905cd2029661 |+| 0xefb739c943136419 |+| 0x104c56a41c95d8975 |+| 0x119d39aba4fcdb8a1 |+| 0x12ee1cb32d663f19d |+| 0x143effbab5d203469 |+| 0x158fe2c23e4028105 |+| 0x16e0c5c9c6b0ad771 |+| 0x1831a8d14f23937ad |+| 0x19828bd8d798da1b9 |+| 0x1ad36ee0601081595 |+| 0x1c2451e7e88a89341 |+| 0x1d7534ef7106f1abd |+| 0x1ec617f6f985bac09 |+| 0x2016fafe8206e4725 |+| 0x2167de060a8a6ec11 |+| 0x22b8c10d931059acd |+| 0x2409a4151b98a5359 |+| 0x255a871ca423515b5 |+| 0x26ab6a242cb05e1e1 |+| 0x27fc4d2bb53fcb7dd |+| 0x294d30333dd1997a9 |+| 0x2a9e133ac665c8145 |+| 0x2beef6424efc574b1 |+| 0x2d3fd949d795471ed |+| 0x2e90bc516030978f9 |+| 0x2fe19f58e8ce489d5 |+| 0x31328260716e5a481 |+| 0x32836567fa10cc8fd |+| 0x33d4486f82b59f749 |+| 0x35252b770b5cd2f65 |+| 0x36760e7e940667151 |+| 0x37c6f1861cb25bd0d |+| 0x3917d48da560b1299 |+| 0x3a68b7952e11671f5 |+| 0x3bb99a9cb6c47db21 |+| 0x3d0a7da43f79f4e1d |+| done
private theorem cost_12_4 : Band 8 48 12 4 :=
  0x109b790a34344558d |+| 0x109af3a3ad51ea361 |+| 0x109a6e3d266fa67bd |+| 0x1099e8d69f8d7a2a1 |+| 0x1099637018ab6540d |+| 0x12314f39c9cd4325d |+| 0x13c93b037af3b373d |+| 0x156126cd2c1eb62ad |+| 0x16f91296dd4e4b4ad |+| 0x1890fe608e8272d3d |+| 0x1a28ea2a3fbb2cc5d |+| 0x1bc0d5f3f0f87920d |+| 0x1d58c1bda23a57e4d |+| 0x1ef0ad875380c911d |+| 0x2088995104cbcca7d |+| 0x2220851ab61b62a6d |+| 0x23b870e4676f8b0ed |+| 0x25505cae18c845dfd |+| 0x26e84877ca259319d |+| 0x288034417b8772bcd |+| 0x2a18200b2cede4c8d |+| 0x2bb00bd4de58e93dd |+| 0x2d47f79e8fc8801bd |+| 0x2edfe368413ca962d |+| 0x3077cf31f2b56512d |+| 0x320fbafba432b32bd |+| 0x33a7a6c555b493add |+| 0x353f928f073b0698d |+| 0x36d77e58b8c60becd |+| 0x386f6a226a55a3a9d |+| 0x3a0755ec1be9cdcfd |+| 0x3b9f41b5cd828a5ed |+| 0x3d372d7f7f1fd956d |+| 0x3ecf194930c1bab7d |+| 0x40670512e2682e81d |+| 0x41fef0dc941334b4d |+| 0x4396dca645c2cd50d |+| 0x452ec86ff776f855d |+| 0x46c6b439a92fb5c3d |+| 0x485ea0035aed059ad |+| done
private theorem cost_12_5 : Band 7 48 12 5 :=
  0x11885959c60dfc7b1 |+| 0x1187d3f5f138682b1 |+| 0x11874e921c62eb439 |+| 0x1186c92e478d85c49 |+| 0x118643ca72b837ae1 |+| 0x1185be669de301001 |+| 0x134641a78ee4a2635 |+| 0x1506c4e87fedc33f9 |+| 0x16c7482970fe6394d |+| 0x1887cb6a621683631 |+| 0x1a484eab533622aa5 |+| 0x1c08d1ec445d416a9 |+| 0x1dc9552d358bdfa3d |+| 0x1f89d86e26c1fd561 |+| 0x214a5baf17ff9a815 |+| 0x230adef00944b7259 |+| 0x24cb6230fa915342d |+| 0x268be571ebe56ed91 |+| 0x284c68b2dd4109e85 |+| 0x2a0cebf3cea424709 |+| 0x2bcd6f34c00ebe71d |+| 0x2d8df275b180d7ec1 |+| 0x2f4e75b6a2fa70df5 |+| 0x310ef8f7947b894b9 |+| 0x32cf7c3886042130d |+| 0x348fff797794388f1 |+| 0x365082ba692bcf665 |+| 0x381105fb5acae5b69 |+| 0x39d1893c4c717b7fd |+| 0x3b920c7d3e1f90c21 |+| 0x3d528fbe2fd5257d5 |+| 0x3f1312ff219239b19 |+| 0x40d396401356cd5ed |+| 0x429419810522e0851 |+| 0x44549cc1f6f673245 |+| 0x46152002e8d1853c9 |+| 0x47d5a343dab416cdd |+| 0x49962684cc9e27d81 |+| 0x4b56a9c5be8fb85b5 |+| 0x4d172d06b088c8579 |+| 0x4ed7b047a28957ccd |+| done
private theorem cost_12_6 : Band 6 48 12 6 :=
  0x11c58b816a7eb93b5 |+| 0x11c5062047b5ebbe1 |+| 0x11c480bf24ed35a95 |+| 0x11c3fb5e022496fd1 |+| 0x11c375fcdf5c0fb95 |+| 0x11c2f09bbc939fde1 |+| 0x11c26b3a99cb476b5 |+| 0x138d65c6f57804c75 |+| 0x15586053512fe9f05 |+| 0x17235adfacf2f6e65 |+| 0x18ee556c08c12ba95 |+| 0x1ab94ff8649a88395 |+| 0x1c844a84c07f0c965 |+| 0x1e4f45111c6eb8c05 |+| 0x201a3f9d78698cb75 |+| 0x21e53a29d46f887b5 |+| 0x23b034b63080ac0c5 |+| 0x257b2f428c9cf76a5 |+| 0x274629cee8c46a955 |+| 0x2911245b44f7058d5 |+| 0x2adc1ee7a134c8525 |+| 0x2ca71973fd7db2e45 |+| 0x2e72140059d1c5435 |+| 0x303d0e8cb630ff6f5 |+| 0x32080919129b61685 |+| 0x33d303a56f10eb2e5 |+| 0x359dfe31cb919cc15 |+| 0x3768f8be281d76215 |+| 0x3933f34a84b4774e5 |+| 0x3afeedd6e156a0485 |+| 0x3cc9e8633e03f10f5 |+| 0x3e94e2ef9abc69a35 |+| 0x405fdd7bf7800a045 |+| 0x422ad808544ed2325 |+| 0x43f5d294b128c22d5 |+| 0x45c0cd210e0dd9f55 |+| 0x478bc7ad6afe198a5 |+| 0x4956c239c7f980ec5 |+| 0x4b21bcc62500101b5 |+| 0x4cecb7528211c7175 |+| 0x4eb7b1dedf2ea5e05 |+| 0x5082ac6b3c56ac765 |+| done
private theorem cost_13_0 : Band 13 44 13 0 :=
  0x74b405b5a4244346 |+| 0x74abb1648246826c |+| 0x74a35d13606baea2 |+| 0x749b08c23e93c7e8 |+| 0x7492b4711cbece3e |+| 0x748a601ffaecc1a4 |+| 0x74820bced91da21a |+| 0x7479b77db7516fa0 |+| 0x7471632c95882a36 |+| 0x74690edb73c1d1dc |+| 0x7460ba8a51fe6692 |+| 0x74586639303de858 |+| 0x745011e80e80572e |+| 0x7447bd96ecc5b314 |+| 0x743f6945cb0dfc0a |+| 0x743714f4a9593210 |+| 0x742ec0a387a75526 |+| 0x74266c5265f8654c |+| 0x741e1801444c6282 |+| 0x7415c3b022a34cc8 |+| 0x740d6f5f00fd241e |+| 0x74051b0ddf59e884 |+| 0x73fcc6bcbdb999fa |+| 0x73f4726b9c1c3880 |+| 0x73ec1e1a7a81c416 |+| 0x73e3c9c958ea3cbc |+| 0x73db75783755a272 |+| 0x73d3212715c3f538 |+| 0x73caccd5f435350e |+| 0x73c27884d2a961f4 |+| 0x73ba2433b1207bea |+| done
private theorem cost_13_1 : Band 12 44 13 1 :=
  0xa1c404427a29cfb2 |+| 0xa1bbaf6ff588ad2a |+| 0xa8d5ec2044debba4 |+| 0xaff028d09437b72e |+| 0xb70a6580e3939fc8 |+| 0xbe24a23132f27572 |+| 0xc53edee18254382c |+| 0xcc591b91d1b8e7f6 |+| 0xd3735842212084d0 |+| 0xda8d94f2708b0eba |+| 0xe1a7d1a2bff885b4 |+| 0xe8c20e530f68e9be |+| 0xefdc4b035edc3ad8 |+| 0xf6f687b3ae527902 |+| 0xfe10c463fdcba43c |+| 0x1052b01144d47bc86 |+| 0x10c453dc49cc6c1e0 |+| 0x1135f7a74ec48b44a |+| 0x11a79b7253bcd93c4 |+| 0x12193f3d58b55604e |+| 0x128ae3085dae019e8 |+| 0x12fc86d362a6dc092 |+| 0x136e2a9e679fe544c |+| 0x13dfce696c991d516 |+| 0x145172347192842f0 |+| 0x14c315ff768c19dda |+| 0x1534b9ca7b85de5d4 |+| 0x15a65d95807fd1ade |+| 0x161801608579f3cf8 |+| 0x1689a52b8a7444c22 |+| 0x16fb48f68f6ec485c |+| 0x176cecc19469731a6 |+| done
private theorem cost_13_2 : Band 11 44 13 2 :=
  0xdc0724e07ce069c8 |+| 0xdbfed00df83dd0b8 |+| 0xdbf67b3b739cae30 |+| 0xec42f50e19bc4002 |+| 0xfc8f6ee0bfea7324 |+| 0x10cdbe8b366274796 |+| 0x11d2862860c72bd58 |+| 0x12d74dc58b2ccd46a |+| 0x13dc1562b59358ccc |+| 0x14e0dcffdfface67e |+| 0x15e5a49d0a632e180 |+| 0x16ea6c3a34cc77dd2 |+| 0x17ef33d75f36abb74 |+| 0x18f3fb7489a1c9a66 |+| 0x19f8c311b40dd1aa8 |+| 0x1afd8aaede7ac3c3a |+| 0x1c02524c08e89ff1c |+| 0x1d0719e933576634e |+| 0x1e0be1865dc7168d0 |+| 0x1f10a9238837b0fa2 |+| 0x201570c0b2a9357c4 |+| 0x211a385ddd1ba4136 |+| 0x221efffb078efcbf8 |+| 0x2323c79832033f80a |+| 0x24288f355c786c56c |+| 0x252d56d286ee8341e |+| 0x26321e6fb16584420 |+| 0x2736e60cdbdd6f572 |+| 0x283badaa065644814 |+| 0x2940754730d003c06 |+| 0x2a453ce45b4aad148 |+| 0x2b4a048185c6407da |+| 0x2c4ecc1eb042bdfbc |+| done
private theorem cost_13_3 : Band 10 44 13 3 :=
  0x10a3a04c25ce099e0 |+| 0x10a31b01af90a6dfc |+| 0x10a295b739535b8a0 |+| 0x10a2106cc316279cc |+| 0x121b8ab8a55227cee |+| 0x139505048790889e0 |+| 0x150e7f5069d14a0a2 |+| 0x1687f99c4c146c134 |+| 0x180173e82e59eeb96 |+| 0x197aee3410a1d1fc8 |+| 0x1af4687ff2ec15dca |+| 0x1c6de2cbd538ba59c |+| 0x1de75d17b787bf73e |+| 0x1f60d76399d9252b0 |+| 0x20da51af7c2ceb7f2 |+| 0x2253cbfb5e8312704 |+| 0x23cd464740db99fe6 |+| 0x2546c093233682298 |+| 0x26c03adf0593caf1a |+| 0x2839b52ae7f37456c |+| 0x29b32f76ca557e58e |+| 0x2b2ca9c2acb9e8f80 |+| 0x2ca6240e8f20b4342 |+| 0x2e1f9e5a7189e00d4 |+| 0x2f9918a653f56c836 |+| 0x311292f2366359968 |+| 0x328c0d3e18d3a746a |+| 0x34058789fb465593c |+| 0x357f01d5ddbb647de |+| 0x36f87c21c032d4050 |+| 0x3871f66da2aca4292 |+| 0x39eb70b98528d4ea4 |+| 0x3b64eb0567a766486 |+| 0x3cde65514a2858438 |+| done
private theorem cost_13_4 : Band 9 44 13 4 :=
  0x12c60146583314dd8 |+| 0x12c57bfe940278f20 |+| 0x12c4f6b6cfd1f46f0 |+| 0x12c4716f0ba187548 |+| 0x12c3ec27477131a28 |+| 0x1493a7eb4462363ea |+| 0x166363af4157cd43c |+| 0x18331f733e51f6b1e |+| 0x1a02db373b50b2890 |+| 0x1bd296fb385400c92 |+| 0x1da252bf355be1724 |+| 0x1f720e83326854846 |+| 0x2141ca472f7959ff8 |+| 0x2311860b2c8ef1e3a |+| 0x24e141cf29a91c30c |+| 0x26b0fd9326c7d8e6e |+| 0x2880b95723eb28060 |+| 0x2a50751b2113098e2 |+| 0x2c2030df1e3f7d7f4 |+| 0x2defeca31b7083d96 |+| 0x2fbfa86718a61c9c8 |+| 0x318f642b15e047c8a |+| 0x335f1fef131f055dc |+| 0x352edbb31062555be |+| 0x36fe97770daa37c30 |+| 0x38ce533b0af6ac932 |+| 0x3a9e0eff0847b3cc4 |+| 0x3c6dcac3059d4d6e6 |+| 0x3e3d868702f779798 |+| 0x400d424b005637eda |+| 0x41dcfe0efdb988cac |+| 0x43acb9d2fb216c10e |+| 0x457c7596f88de1c00 |+| 0x474c315af5fee9d82 |+| 0x491bed1ef37484594 |+| done
private theorem cost_13_5 : Band 8 44 13 5 :=
  0x142794d9add869cd8 |+| 0x14270f949bb494b4c |+| 0x14268a4f8990d7048 |+| 0x1426050a776d30bcc |+| 0x14257fc56549a1dd8 |+| 0x1424fa8053262a66c |+| 0x162c867694dd1eeee |+| 0x1834126cd69b92f00 |+| 0x1a3b9e631861866a2 |+| 0x1c432a595a2ef95d4 |+| 0x1e4ab64f9c03ebc96 |+| 0x20524245dde05dae8 |+| 0x2259ce3c1fc44f0ca |+| 0x24615a3261afbfe3c |+| 0x2668e628a3a2b033e |+| 0x2870721ee59d1ffd0 |+| 0x2a77fe15279f0f3f2 |+| 0x2c7f8a0b69a87dfa4 |+| 0x2e871601abb96c2e6 |+| 0x308ea1f7edd1d9db8 |+| 0x32962dee2ff1c701a |+| 0x349db9e4721933a0c |+| 0x36a545dab4481fb8e |+| 0x38acd1d0f67e8b4a0 |+| 0x3ab45dc738bc76542 |+| 0x3cbbe9bd7b01e0d74 |+| 0x3ec375b3bd4ecad36 |+| 0x40cb01a9ffa334488 |+| 0x42d28da041ff1d36a |+| 0x44da19968462859dc |+| 0x46e1a58cc6cd6d7de |+| 0x48e93183093fd4d70 |+| 0x4af0bd794bb9bba92 |+| 0x4cf8496f8e3b21f44 |+| 0x4effd565d0c407b86 |+| 0x5107615c13546cf58 |+| done
private theorem cost_13_6 : Band 7 44 13 6 :=
  0x14c85aa3359a62c68 |+| 0x14c7d560d58354808 |+| 0x14c7501e756c5da30 |+| 0x14c6cadc15557e2e0 |+| 0x14c64599b53eb6218 |+| 0x14c5c0575528057d8 |+| 0x14c53b14f5116c420 |+| 0x16e625e86cd52a652 |+| 0x190710bbe4a410554 |+| 0x1b27fb8f5c7e1e126 |+| 0x1d48e662d463539c8 |+| 0x1f69d1364c53b0f3a |+| 0x218abc09c44f3617c |+| 0x23aba6dd3c55e308e |+| 0x25cc91b0b467b7c70 |+| 0x27ed7c842c84b4522 |+| 0x2a0e6757a4acd8aa4 |+| 0x2c2f522b1ce024cf6 |+| 0x2e503cfe951e98c18 |+| 0x307127d20d683480a |+| 0x329212a585bcf80cc |+| 0x34b2fd78fe1ce365e |+| 0x36d3e84c7687f68c0 |+| 0x38f4d31feefe317f2 |+| 0x3b15bdf3677f943f4 |+| 0x3d36a8c6e00c1ecc6 |+| 0x3f57939a58a3d1268 |+| 0x41787e6dd146ab4da |+| 0x4399694149f4ad41c |+| 0x45ba5414c2add702e |+| 0x47db3ee83b7228910 |+| 0x49fc29bbb441a1ec2 |+| 0x4c1d148f2d1c43144 |+| 0x4e3dff62a6020c096 |+| 0x505eea361ef2fccb8 |+| 0x527fd50997ef155aa |+| 0x54a0bfdd10f655b6c |+| done
private theorem cost_14_0 : Band 14 39 14 0 :=
  0x74811f057db2f2ad |+| 0x7478cd00ee69b3d5 |+| 0x74707afc5f23620d |+| 0x746828f7cfdffd55 |+| 0x745fd6f3409f85ad |+| 0x745784eeb161fb15 |+| 0x744f32ea22275d8d |+| 0x7446e0e592efad15 |+| 0x743e8ee103bae9ad |+| 0x74363cdc74891355 |+| 0x742dead7e55a2a0d |+| 0x742598d3562e2dd5 |+| 0x741d46cec7051ead |+| 0x7414f4ca37defc95 |+| 0x740ca2c5a8bbc78d |+| 0x740450c1199b7f95 |+| 0x73fbfebc8a7e24ad |+| 0x73f3acb7fb63b6d5 |+| 0x73eb5ab36c4c360d |+| 0x73e308aedd37a255 |+| 0x73dab6aa4e25fbad |+| 0x73d264a5bf174215 |+| 0x73ca12a1300b758d |+| 0x73c1c09ca1029615 |+| 0x73b96e9811fca3ad |+| done
private theorem cost_14_1 : Band 13 39 14 1 :=
  0xa9747a142bfd7167 |+| 0xa96c2784141409bb |+| 0xb128c30590354d9b |+| 0xb8e55e870c597e8b |+| 0xc0a1fa0888809c8b |+| 0xc85e958a04aaa79b |+| 0xd01b310b80d79fbb |+| 0xd7d7cc8cfd0784eb |+| 0xdf94680e793a572b |+| 0xe751038ff570167b |+| 0xef0d9f1171a8c2db |+| 0xf6ca3a92ede45c4b |+| 0xfe86d6146a22e2cb |+| 0x106437195e664565b |+| 0x10e000d1762a8b6fb |+| 0x115bca898def004ab |+| 0x11d79441a5b3a3f6b |+| 0x12535df9bd787673b |+| 0x12cf27b1d53d77c1b |+| 0x134af169ed02a7e0b |+| 0x13c6bb2204c806d0b |+| 0x144284da1c8d9491b |+| 0x14be4e9234535123b |+| 0x153a184a4c193c86b |+| 0x15b5e20263df56bab |+| 0x1631abba7ba59fbfb |+| done
private theorem cost_14_2 : Band 12 39 14 2 :=
  0xeed0eb06891fb505 |+| 0xeec898767134d6d1 |+| 0xeec045e6594b6f25 |+| 0x100a2a946ede651a9 |+| 0x112850ca7828fd57d |+| 0x1246770081747faa1 |+| 0x13649d368ac0ec115 |+| 0x1482c36c940e428d9 |+| 0x15a0e9a29d5c831ed |+| 0x16bf0fd8a6abadc51 |+| 0x17dd360eaffbc2805 |+| 0x18fb5c44b94cc1509 |+| 0x1a19827ac29eaa35d |+| 0x1b37a8b0cbf17d301 |+| 0x1c55cee6d5453a3f5 |+| 0x1d73f51cde99e1639 |+| 0x1e921b52e7ef729cd |+| 0x1fb04188f145edeb1 |+| 0x20ce67befa9d534e5 |+| 0x21ec8df503f5a2c69 |+| 0x230ab42b0d4edc53d |+| 0x2428da6116a8fff61 |+| 0x2547009720040dad5 |+| 0x266526cd296005799 |+| 0x27834d0332bce75ad |+| 0x28a173393c1ab3511 |+| 0x29bf996f4579695c5 |+| done
private theorem cost_14_3 : Band 11 39 14 3 :=
  0x1272d0bc31b9b0e83 |+| 0x12724b93303aeb9c7 |+| 0x1271c66a2ebc3db93 |+| 0x127141412d3da73e7 |+| 0x141352d41b5de3883 |+| 0x15b564670980806ef |+| 0x175775f9f7a57df2b |+| 0x18f9878ce5ccdc137 |+| 0x1a9b991fd3f69ad13 |+| 0x1c3daab2c222ba2bf |+| 0x1ddfbc45b0513a23b |+| 0x1f81cdd89e821ab87 |+| 0x2123df6b8cb55bea3 |+| 0x22c5f0fe7aeafdb8f |+| 0x2468029169230024b |+| 0x260a1424575d632d7 |+| 0x27ac25b7459a26d33 |+| 0x294e374a33d94b15f |+| 0x2af048dd221acff5b |+| 0x2c925a70105eb5727 |+| 0x2e346c02fea4fb8c3 |+| 0x2fd67d95eceda242f |+| 0x31788f28db38a996b |+| 0x331aa0bbc98611877 |+| 0x34bcb24eb7d5da153 |+| 0x365ec3e1a628033ff |+| 0x3800d574947c8d07b |+| 0x39a2e70782d3776c7 |+| done
private theorem cost_14_4 : Band 10 39 14 4 :=
  0x1528557eddc174f17 |+| 0x1527d0588e4f76787 |+| 0x15274b323edd8f67f |+| 0x1526c60bef6bbfbff |+| 0x152640e59ffa07807 |+| 0x172dcca69ac7110ef |+| 0x193558679598ad067 |+| 0x1b3ce428906edb66f |+| 0x1d446fe98b499c307 |+| 0x1f4bfbaa8628ef62f |+| 0x2153876b810cd4fe7 |+| 0x235b132c7bf54d02f |+| 0x25629eed76e257707 |+| 0x276a2aae71d3f446f |+| 0x2971b66f6cca23867 |+| 0x2b79423067c4e52ef |+| 0x2d80cdf162c439407 |+| 0x2f8859b25dc81fbaf |+| 0x318fe57358d0989e7 |+| 0x3397713453dda3eaf |+| 0x359efcf54eef41a07 |+| 0x37a688b64a0571bef |+| 0x39ae1477452034467 |+| 0x3bb5a038403f8936f |+| 0x3dbd2bf93b6370907 |+| 0x3fc4b7ba368bea52f |+| 0x41cc437b31b8f67e7 |+| 0x43d3cf3c2cea9512f |+| 0x45db5afd2820c6107 |+| done
private theorem cost_14_5 : Band 9 39 14 5 :=
  0x170dd45b4694683cb |+| 0x170d4f37a92f30967 |+| 0x170cca140bca1058b |+| 0x170c44f06e6507837 |+| 0x170bbfccd1001616b |+| 0x170b3aa9339b3c127 |+| 0x1959cf57781461fab |+| 0x1ba86405bc95075bf |+| 0x1df6f8b4011d2c363 |+| 0x20458d6245acd0897 |+| 0x229422108a43f455b |+| 0x24e2b6becee2979af |+| 0x27314b6d1388ba593 |+| 0x297fe01b58365c907 |+| 0x2bce74c99ceb7e40b |+| 0x2e1d0977e1a81f69f |+| 0x306b9e26266c400c3 |+| 0x32ba32d46b37e0277 |+| 0x3508c782b00affbbb |+| 0x37575c30f4e59ec8f |+| 0x39a5f0df39c7bd4f3 |+| 0x3bf4858d7eb15b4e7 |+| 0x3e431a3bc3a278c6b |+| 0x4091aeea089b15b7f |+| 0x42e043984d9b32223 |+| 0x452ed84692a2ce057 |+| 0x477d6cf4d7b1e961b |+| 0x49cc01a31cc88436f |+| 0x4c1a965161e69e853 |+| 0x4e692affa70c384c7 |+| done
private theorem cost_14_6 : Band 8 39 14 6 :=
  0x18234ce6dea94fc5f |+| 0x1822c7c5f350def27 |+| 0x182242a507f885877 |+| 0x1821bd841ca04384f |+| 0x18213863314818eaf |+| 0x1820b34245f005b97 |+| 0x18202e215a9809f07 |+| 0x1a975a6cecf289747 |+| 0x1d0e86b87f5830c57 |+| 0x1f85b30411c8ffe37 |+| 0x21fcdf4fa444f6ce7 |+| 0x24740b9b36cc15867 |+| 0x26eb37e6c95e5c0b7 |+| 0x296264325bfbca5d7 |+| 0x2bd9907deea4607c7 |+| 0x2e50bcc981581e687 |+| 0x30c7e915141704217 |+| 0x333f1560a6e111a77 |+| 0x35b641ac39b646fa7 |+| 0x382d6df7cc96a41a7 |+| 0x3aa49a435f8229077 |+| 0x3d1bc68ef278d5c17 |+| 0x3f92f2da857aaa487 |+| 0x420a1f261887a69c7 |+| 0x44814b71ab9fcabd7 |+| 0x46f877bd3ec316ab7 |+| 0x496fa408d1f18a667 |+| 0x4be6d054652b25ee7 |+| 0x4e5dfc9ff86fe9437 |+| 0x50d528eb8bbfd4657 |+| 0x534c55371f1ae7547 |+| done
private theorem cost_14_7 : Band 7 39 14 7 :=
  0x186af6fb2f9c3a04b |+| 0x186a71dcf6509003f |+| 0x1869ecbebd04fd6bb |+| 0x186967a083b9823bf |+| 0x1868e2824a6e1e74b |+| 0x18685d641122d215f |+| 0x1867d845d7d79d1fb |+| 0x186753279e8c7f91f |+| 0x1ae8f6df96a6667f3 |+| 0x1d6a9a978ecfd8d17 |+| 0x1fec3e4f8708d688b |+| 0x226de2077f515fa4f |+| 0x24ef85bf77a974263 |+| 0x277129777011140c7 |+| 0x29f2cd2f68883f57b |+| 0x2c7470e7610ef607f |+| 0x2ef6149f59a5381d3 |+| 0x3177b857524b05977 |+| 0x33f95c0f4b005e76b |+| 0x367affc743c542baf |+| 0x38fca37f3c99b2643 |+| 0x3b7e4737357dad727 |+| 0x3dffeaef2e7133e5b |+| 0x40818ea7277445bdf |+| 0x4303325f2086e2fb3 |+| 0x4584d61719a90b9d7 |+| 0x480679cf12dabfa4b |+| 0x4a881d870c1bff10f |+| 0x4d09c13f056cc9e23 |+| 0x4f8b64f6fecd20187 |+| 0x520d08aef83d01b3b |+| 0x548eac66f1bc6eb3f |+| done
private theorem cost_15_0 : Band 15 33 15 0 :=
  0x7451eaf8e810be02 |+| 0x74499aeaa9c039c4 |+| 0x74414adc6b72a296 |+| 0x7438face2d27f878 |+| 0x7430aabfeee03b6a |+| 0x74285ab1b09b6b6c |+| 0x74200aa37259887e |+| 0x7417ba95341a92a0 |+| 0x740f6a86f5de89d2 |+| 0x74071a78b7a56e14 |+| 0x73feca6a796f3f66 |+| 0x73f67a5c3b3bfdc8 |+| 0x73ee2a4dfd0ba93a |+| 0x73e5da3fbede41bc |+| 0x73dd8a3180b3c74e |+| 0x73d53a23428c39f0 |+| 0x73ccea15046799a2 |+| 0x73c49a06c645e664 |+| done
private theorem cost_15_1 : Band 14 33 15 1 :=
  0xb1caff644a72a9d6 |+| 0xb1c2aec05da5359e |+| 0xba21a8bcc4f5e77c |+| 0xc280a2b92c49866a |+| 0xcadf9cb593a01268 |+| 0xd33e96b1faf98b76 |+| 0xdb9d90ae6255f194 |+| 0xe3fc8aaac9b544c2 |+| 0xec5b84a731178500 |+| 0xf4ba7ea3987cb24e |+| 0xfd19789fffe4ccac |+| 0x10578729c674fd41a |+| 0x10dd76c98cebdc898 |+| 0x116366695362eaa26 |+| 0x11e9560919da278c4 |+| 0x126f45a8e05193472 |+| 0x12f53548a6c92dd30 |+| 0x137b24e86d40f72fe |+| 0x1401148833b8ef5dc |+| done
private theorem cost_15_2 : Band 13 33 15 2 :=
  0x103344bbe054c79b0 |+| 0x1032bfb1a187d8ef0 |+| 0x10323aa762bb01ab8 |+| 0x1169bf70e6d2a8686 |+| 0x12a1443a6aeb393a4 |+| 0x13d8c903ef04b4212 |+| 0x15104dcd731f191d0 |+| 0x1647d296f73a682de |+| 0x177f57607b56a153c |+| 0x18b6dc29ff73c48ea |+| 0x19ee60f38391d1de8 |+| 0x1b25e5bd07b0c9436 |+| 0x1c5d6a868bd0aabd4 |+| 0x1d94ef500ff1764c2 |+| 0x1ecc741994132bf00 |+| 0x2003f8e31835cba8e |+| 0x213b7dac9c595576c |+| 0x22730276207dc959a |+| 0x23aa873fa4a327518 |+| 0x24e20c0928c96f5e6 |+| done
private theorem cost_15_3 : Band 12 33 15 3 :=
  0x146a9c13a6fa36468 |+| 0x146a1709682d30320 |+| 0x146991ff296041860 |+| 0x14690cf4ea936a428 |+| 0x1633b5cc328b0468a |+| 0x17fe5ea37a84ff2bc |+| 0x19c9077ac2815a8be |+| 0x1b93b0520a8016890 |+| 0x1d5e5929528133232 |+| 0x1f2902009a84b05a4 |+| 0x20f3aad7e28a8e2e6 |+| 0x22be53af2a92cc9f8 |+| 0x2488fc86729d6bada |+| 0x2653a55dbaaa6b58c |+| 0x281e4e3502b9cba0e |+| 0x29e8f70c4acb8c860 |+| 0x2bb39fe392dfae082 |+| 0x2d7e48badaf630274 |+| 0x2f48f192230f12e36 |+| 0x31139a696b2a563c8 |+| 0x32de4340b347fa32a |+| done
private theorem cost_15_4 : Band 11 33 15 4 :=
  0x17c27e0a7420a7d48 |+| 0x17c1f902e7606892c |+| 0x17c173fb5aa040b98 |+| 0x17c0eef3cde03048c |+| 0x17c069ec412037408 |+| 0x19ffc5a787bc67862 |+| 0x1c3f2162ce5d2a34c |+| 0x1e7e7d1e15027f4c6 |+| 0x20bdd8d95bac66cd0 |+| 0x22fd3494a25ae0b6a |+| 0x253c904fe90ded094 |+| 0x277bec0b2fc58bc4e |+| 0x29bb47c67681bce98 |+| 0x2bfaa381bd4280772 |+| 0x2e39ff3d0407d66dc |+| 0x30795af84ad1becd6 |+| 0x32b8b6b391a039960 |+| 0x34f8126ed87346c7a |+| 0x37376e2a1f4ae6624 |+| 0x3976c9e566271865e |+| 0x3bb625a0ad07dcd28 |+| 0x3df5815bf3ed33a82 |+| done
private theorem cost_15_5 : Band 10 33 15 5 :=
  0x1a3b21a0aa8b91c90 |+| 0x1a3a9c9bcfd8195a0 |+| 0x1a3a1796f524b8538 |+| 0x1a3992921a716eb58 |+| 0x1a390d8d3fbe3c800 |+| 0x1a388888650b21b30 |+| 0x1cce25ebfa399ac02 |+| 0x1f63c34f8f6f93464 |+| 0x21f960b324ad0b456 |+| 0x248efe16b9f202bd8 |+| 0x27249b7a4f3e79aea |+| 0x29ba38dde4927018c |+| 0x2c4fd64179ede5fbe |+| 0x2ee573a50f50db580 |+| 0x317b1108a4bb502d2 |+| 0x3410ae6c3a2d447b4 |+| 0x36a64bcfcfa6b8426 |+| 0x393be9336527ab828 |+| 0x3bd18696fab01e3ba |+| 0x3e6723fa9040106dc |+| 0x40fcc15e25d78218e |+| 0x43925ec1bb76733d0 |+| 0x4627fc25511ce3da2 |+| done
private theorem cost_15_6 : Band 9 33 15 6 :=
  0x1bd48664204c23c38 |+| 0x1bd40161f7a572274 |+| 0x1bd37c5fcefed7f38 |+| 0x1bd2f75da65855284 |+| 0x1bd2725b7db1e9c58 |+| 0x1bd1ed59550b95cb4 |+| 0x1bd168572c6559398 |+| 0x1e9ed6182749bbe32 |+| 0x216c43d922394659c |+| 0x2439b19a1d33f89d6 |+| 0x27071f5b1839d2ae0 |+| 0x29d48d1c134ad48ba |+| 0x2ca1fadd0e66fe364 |+| 0x2f6f689e098e4fade |+| 0x323cd65f04c0c8f28 |+| 0x350a441ffffe6a042 |+| 0x37d7b1e0fb4732e2c |+| 0x3aa51fa1f69b238e6 |+| 0x3d728d62f1fa3c070 |+| 0x403ffb23ed647c4ca |+| 0x430d68e4e8d9e45f4 |+| 0x45dad6a5e45a743ee |+| 0x48a84466dfe62beb8 |+| 0x4b75b227db7d0b652 |+| done
private theorem cost_15_7 : Band 8 33 15 7 :=
  0x1c8eabe2ab74a6498 |+| 0x1c8e26e334dabb800 |+| 0x1c8da1e3be40e81f0 |+| 0x1c8d1ce447a72c268 |+| 0x1c8c97e4d10d87968 |+| 0x1c8c12e55a73fa6f0 |+| 0x1c8b8de5e3da84b00 |+| 0x1c8b08e66d4126598 |+| 0x1f71d5aaac3501a1a |+| 0x2258a26eeb38684ec |+| 0x253f6f332a4b5a60e |+| 0x28263bf7696dd7d80 |+| 0x2b0d08bba89fe0b42 |+| 0x2df3d57fe7e174f54 |+| 0x30daa2442732949b6 |+| 0x33c16f0866933fa68 |+| 0x36a83bcca6037616a |+| 0x398f0890e58337ebc |+| 0x3c75d55525128525e |+| 0x3f5ca21964b15dc50 |+| 0x42436edda45fc1c92 |+| 0x452a3ba1e41db1324 |+| 0x4811086623eb2c006 |+| 0x4af7d52a63c832338 |+| 0x4ddea1eea3b4c3cba |+| done
private theorem cost_16_0 : Band 16 25 16 0 :=
  0x741f13e6fd6f6809 |+| 0x7416c62551b365cd |+| 0x740e7863a5fa50a1 |+| 0x74062aa1fa442885 |+| 0x73fddce04e90ed79 |+| 0x73f58f1ea2e09f7d |+| 0x73ed415cf7333e91 |+| 0x73e4f39b4b88cab5 |+| 0x73dca5d99fe143e9 |+| done
private theorem cost_16_1 : Band 15 25 16 1 :=
  0xbac03ddd6c83acf3 |+| 0xbab7ef7bec6df397 |+| 0xc3b948498089dadb |+| 0xccbaa11714a8af2f |+| 0xd5bbf9e4a8ca7093 |+| 0xdebd52b23cef1f07 |+| 0xe7beab7fd116ba8b |+| 0xf0c0044d6541431f |+| 0xf9c15d1af96eb8c3 |+| 0x102c2b5e88d9f1b77 |+| done
private theorem cost_16_2 : Band 14 25 16 2 :=
  0x11929f00505295ced |+| 0x11921a1a385122d09 |+| 0x11919534204fc73ad |+| 0x12e27896834f2302d |+| 0x14335bf8e64f68dfd |+| 0x15843f5b495098d1d |+| 0x16d522bdac52b2d8d |+| 0x182606200f55b6f4d |+| 0x1976e9827259a525d |+| 0x1ac7cce4d55e7d6bd |+| 0x1c18b04738643fc6d |+| done
private theorem cost_16_3 : Band 13 25 16 3 :=
  0x168ac44f8f65665f3 |+| 0x168a3f697763dbf87 |+| 0x1689ba835f6268fa3 |+| 0x1689359d47610d647 |+| 0x187c75be4d49c1dd7 |+| 0x1a6fb5df5334d6f37 |+| 0x1c62f60059224ca67 |+| 0x1e5636215f1222f67 |+| 0x20497642650459e37 |+| 0x223cb6636af8f16d7 |+| 0x242ff68470efe9947 |+| 0x262336a576e942587 |+| done
private theorem cost_16_4 : Band 12 25 16 4 :=
  0x1a947348219397271 |+| 0x1a93ee620991f557d |+| 0x1a93697bf1906af11 |+| 0x1a92e495d98ef7f2d |+| 0x1a925fafc18d9c5d1 |+| 0x1d098b680605d1951 |+| 0x1f80b7204a8299361 |+| 0x21f7e2d88f03f3401 |+| 0x246f0e90d389dfb31 |+| 0x26e63a4918145e8f1 |+| 0x295d66015ca36fd41 |+| 0x2bd491b9a13713821 |+| 0x2e4bbd71e5cf49991 |+| done
private theorem cost_16_5 : Band 11 25 16 5 :=
  0x1daf739d74f878525 |+| 0x1daeeeba0f039d55d |+| 0x1dae69d6a90ed9c1d |+| 0x1dade4f3431a2d965 |+| 0x1dad600fdd2598d35 |+| 0x1dacdb2c77311b78d |+| 0x208981480f21c5e61 |+| 0x23662763a719efcc5 |+| 0x2642cd7f3f19992b9 |+| 0x291f739ad720c203d |+| 0x2bfc19b66f2f6a551 |+| 0x2ed8bfd20745921f5 |+| 0x31b565ed9f6339629 |+| 0x34920c093788601ed |+| done
private theorem cost_16_6 : Band 10 25 16 6 :=
  0x1fdbfca32ab518de9 |+| 0x1fdb77c276cd04b4d |+| 0x1fdaf2e1c2e507f39 |+| 0x1fda6e010efd229ad |+| 0x1fd9e9205b1554aa9 |+| 0x1fd9643fa72d9e22d |+| 0x1fd8df5ef345ff039 |+| 0x22fc8e9808c1230e1 |+| 0x26203dd11e476ee59 |+| 0x2943ed0a33d8e28a1 |+| 0x2c679c4349757dfb9 |+| 0x2f8b4b7c5f1d413a1 |+| 0x32aefab574d02c459 |+| 0x35d2a9ee8a8e3f1e1 |+| 0x38f65927a05779c39 |+| done
private theorem cost_16_7 : Band 9 25 16 7 :=
  0x211a0ddf7c762bf4d |+| 0x211989017a9ade9dd |+| 0x2119042378bfa8af5 |+| 0x21187f4576e48a295 |+| 0x2117fa677509830bd |+| 0x21177589732e9356d |+| 0x2116f0ab7153bb0a5 |+| 0x21166bcd6f78fa265 |+| 0x2462b2cef3c68a631 |+| 0x27aef9d07823a604d |+| 0x2afb40d1fc904d0b9 |+| 0x2e4787d3810c7f775 |+| 0x3193ced505983d481 |+| 0x34e015d68a33867dd |+| 0x382c5cd80ede5b189 |+| 0x3b78a3d99398bb185 |+| done
private theorem cost_16_8 : Band 8 25 16 8 :=
  0x216c304b078090981 |+| 0x216bab6fb7b20a13d |+| 0x216b269467e39af81 |+| 0x216aa1b918154344d |+| 0x216a1cddc84702fa1 |+| 0x216998027878da17d |+| 0x2169132728aac89e1 |+| 0x21688e4bd8dcce8cd |+| 0x21680970890eebe41 |+| 0x24bec804811fab739 |+| 0x28158698794515441 |+| 0x2b6c452c717f29559 |+| 0x2ec303c069cde7a81 |+| 0x3219c2546231503b9 |+| 0x357080e85aa963101 |+| 0x38c73f7c533620259 |+| 0x3c1dfe104bd7877c1 |+| done
private theorem cost_17_0 : Band 17 16 17 0 :=
  by intro b hl hr; omega
private theorem cost_17_1 : Band 16 16 17 1 :=
  done
private theorem cost_17_2 : Band 15 16 17 2 :=
  0x130b92e873357f230 |+| done
private theorem cost_17_3 : Band 14 16 17 3 :=
  0x18d3bee56dd8d3568 |+| 0x18d33a1e188908270 |+| done
private theorem cost_17_4 : Band 13 16 17 4 :=
  0x1d9e3c232a532d688 |+| 0x1d9db75bd5034ad08 |+| 0x1d9d32947fb37fa10 |+| done
private theorem cost_17_5 : Band 12 16 17 5 :=
  0x216ad2a8551c5e188 |+| 0x216a4de3b1d942534 |+| 0x2169c91f0e963df68 |+| 0x2169445a6b5351024 |+| done
private theorem cost_17_6 : Band 11 16 17 6 :=
  0x2439b966182dc9178 |+| 0x243934a426f774250 |+| 0x2438afe235c1369b0 |+| 0x24382b20448b10798 |+| 0x2437a65e535501c08 |+| done
private theorem cost_17_7 : Band 10 16 17 7 :=
  0x260aefdb10ce8c320 |+| 0x260a6b1bd1a4fe124 |+| 0x2609e65c927b875b0 |+| 0x2609619d5352280c4 |+| 0x2608dcde1428e0260 |+| 0x2608581ed4ffafa84 |+| done
private theorem cost_17_8 : Band 9 16 17 8 :=
  0x26de7585dc46de1a8 |+| 0x26ddf0c94f2a16cd8 |+| 0x26dd6c0cc20d66e90 |+| 0x26dce75034f0ce6d0 |+| 0x26dc6293a7d44d598 |+| 0x26dbddd71ab7e3ae8 |+| 0x26db591a8d9b916c0 |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 17) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 97569357626446535532 := by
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
  · exact cost_8_0 b (by omega) hb
  · exact cost_8_1 b (by omega) hb
  · exact cost_8_2 b (by omega) hb
  · exact cost_8_3 b (by omega) hb
  · exact cost_8_4 b (by omega) hb
  · exact cost_9_0 b (by omega) hb
  · exact cost_9_1 b (by omega) hb
  · exact cost_9_2 b (by omega) hb
  · exact cost_9_3 b (by omega) hb
  · exact cost_9_4 b (by omega) hb
  · exact cost_10_0 b (by omega) hb
  · exact cost_10_1 b (by omega) hb
  · exact cost_10_2 b (by omega) hb
  · exact cost_10_3 b (by omega) hb
  · exact cost_10_4 b (by omega) hb
  · exact cost_10_5 b (by omega) hb
  · exact cost_11_0 b (by omega) hb
  · exact cost_11_1 b (by omega) hb
  · exact cost_11_2 b (by omega) hb
  · exact cost_11_3 b (by omega) hb
  · exact cost_11_4 b (by omega) hb
  · exact cost_11_5 b (by omega) hb
  · exact cost_12_0 b (by omega) hb
  · exact cost_12_1 b (by omega) hb
  · exact cost_12_2 b (by omega) hb
  · exact cost_12_3 b (by omega) hb
  · exact cost_12_4 b (by omega) hb
  · exact cost_12_5 b (by omega) hb
  · exact cost_12_6 b (by omega) hb
  · exact cost_13_0 b (by omega) hb
  · exact cost_13_1 b (by omega) hb
  · exact cost_13_2 b (by omega) hb
  · exact cost_13_3 b (by omega) hb
  · exact cost_13_4 b (by omega) hb
  · exact cost_13_5 b (by omega) hb
  · exact cost_13_6 b (by omega) hb
  · exact cost_14_0 b (by omega) hb
  · exact cost_14_1 b (by omega) hb
  · exact cost_14_2 b (by omega) hb
  · exact cost_14_3 b (by omega) hb
  · exact cost_14_4 b (by omega) hb
  · exact cost_14_5 b (by omega) hb
  · exact cost_14_6 b (by omega) hb
  · exact cost_14_7 b (by omega) hb
  · exact cost_15_0 b (by omega) hb
  · exact cost_15_1 b (by omega) hb
  · exact cost_15_2 b (by omega) hb
  · exact cost_15_3 b (by omega) hb
  · exact cost_15_4 b (by omega) hb
  · exact cost_15_5 b (by omega) hb
  · exact cost_15_6 b (by omega) hb
  · exact cost_15_7 b (by omega) hb
  · exact cost_16_0 b (by omega) hb
  · exact cost_16_1 b (by omega) hb
  · exact cost_16_2 b (by omega) hb
  · exact cost_16_3 b (by omega) hb
  · exact cost_16_4 b (by omega) hb
  · exact cost_16_5 b (by omega) hb
  · exact cost_16_6 b (by omega) hb
  · exact cost_16_7 b (by omega) hb
  · exact cost_16_8 b (by omega) hb
  · exact cost_17_0 b (by omega) hb
  · exact cost_17_1 b (by omega) hb
  · exact cost_17_2 b (by omega) hb
  · exact cost_17_3 b (by omega) hb
  · exact cost_17_4 b (by omega) hb
  · exact cost_17_5 b (by omega) hb
  · exact cost_17_6 b (by omega) hb
  · exact cost_17_7 b (by omega) hb
  · exact cost_17_8 b (by omega) hb

theorem list_tariff (a : Jn)
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a)
    (hc : 2 * a.C ≤ a.J) (ht : a.C ≤ a.B) (hi : a.J ≤ a.B + a.C) :
    commonFee a + offCommonFee a + lowFee small < gap A * (Profile.listCap + 1) := by
  rcases a with ⟨b, j, c⟩
  obtain ⟨hj, hb⟩ := limits capacity ht hi
  rw [total_eq]
  exact (total_le hj hb hc ht hi).trans_lt (by decide)

end Koala7000.ProfileList
end Z7000KListTariff
