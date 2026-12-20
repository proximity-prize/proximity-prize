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
    (hv : 47991 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

private theorem cutoff_0 : (gap A + 2) * Gq ⟨64, 0, 0⟩ < donorMargin := by
  refine excluded (n := 97) (v := 207468273250) (cofactor_zero 64) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨63, 1, 0⟩ < donorMargin := by
  refine excluded (n := 99) (v := 206244032625) (cofactor_index 63 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨61, 2, 0⟩ < donorMargin := by
  refine excluded (n := 102) (v := 208058308715) (cofactor_index 61 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨60, 3, 0⟩ < donorMargin := by
  refine excluded (n := 104) (v := 206350558531) (cofactor_index 60 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨58, 4, 0⟩ < donorMargin := by
  refine excluded (n := 107) (v := 207595980150) (cofactor_index 58 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨57, 5, 0⟩ < donorMargin := by
  refine excluded (n := 109) (v := 205283852603) (cofactor_index 57 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨55, 6, 0⟩ < donorMargin := by
  refine excluded (n := 113) (v := 205759744841) (cofactor_index 55 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨53, 7, 0⟩ < donorMargin := by
  refine excluded (n := 117) (v := 205735766029) (cofactor_index 53 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨50, 8, 0⟩ < donorMargin := by
  refine excluded (n := 125) (v := 208133755764) (cofactor_index 50 8 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_9 : (gap A + 2) * Gq ⟨48, 9, 0⟩ < donorMargin := by
  refine excluded (n := 130) (v := 206654233510) (cofactor_index 48 9 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_10 : (gap A + 2) * Gq ⟨45, 10, 0⟩ < donorMargin := by
  refine excluded (n := 138) (v := 207020993439) (cofactor_index 45 10 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_11 : (gap A + 2) * Gq ⟨42, 11, 0⟩ < donorMargin := by
  refine excluded (n := 148) (v := 205876126857) (cofactor_index 42 11 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_12 : (gap A + 2) * Gq ⟨37, 12, 0⟩ < donorMargin := by
  refine excluded (n := 163) (v := 207262479828) (cofactor_index 37 12 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_13 : (gap A + 2) * Gq ⟨31, 13, 0⟩ < donorMargin := by
  refine excluded (n := 150) (v := 207683549075) (cofactor_index 31 13 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_14 : (gap A + 2) * Gq ⟨24, 14, 0⟩ < donorMargin := by
  refine excluded (n := 139) (v := 207419537710) (cofactor_index 24 14 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_15 : (gap A + 2) * Gq ⟨15, 15, 0⟩ < donorMargin := by
  refine excluded (n := 130) (v := 208093495350) (cofactor_index 15 15 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_16 : (gap A + 2) * Gq ⟨8, 16, 0⟩ < donorMargin := by
  refine excluded (n := 122) (v := 204557055960) (cofactor_index 8 16 (by decide)) ?_ (by decide)
  decide +kernel

private def cutoff : ℕ → ℕ
  | 0 => 64
  | 1 => 63
  | 2 => 61
  | 3 => 60
  | 4 => 58
  | 5 => 57
  | 6 => 55
  | 7 => 53
  | 8 => 50
  | 9 => 48
  | 10 => 45
  | 11 => 42
  | 12 => 37
  | 13 => 31
  | 14 => 24
  | _ => 15

private theorem reject {a : Jn}
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (dNb hp hB hJ (Nat.zero_le a.C))))

private theorem limits {b j c : ℕ}
    (capacity : 0 < b → donorMargin ≤ (gap A + 2) * Gq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 15 ∧ b < cutoff j := by
  have hj : j ≤ 15 := by
    by_contra! h
    exact reject (a := ⟨b, j, c⟩) capacity (by decide : 0 < 8)
      (show 8 ≤ b by omega) (show 16 ≤ j by omega) cutoff_16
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
  have hp : 0 < cutoff j := by interval_cases j <;> decide
  exact ⟨hj, Nat.lt_of_not_ge fun hb => reject (a := ⟨b, j, c⟩) capacity hp hb le_rfl hc⟩

def lowFee (s : Source) : ℕ := errors A * R₁ s + gap A * H s ^ 2
def regularFee (s : Source) : ℕ := errors A * (2 * R₂ s) + gap A * s.B
def commonFee (a : Jn) : ℕ :=
  lowFee (tariffShape a) + if a.C = 0 then 0 else regularFee (tariffShape a)

def offCommonFee (a : Jn) : ℕ :=
  errors A * properDegree a + gap A * componentCap a

private theorem exact_chart :
    chartCaps = ⟨74971183, 23461264, 10616550⟩ := by
  have ha : a₀ small = 74971183 := rfl
  have hd : D small = 23461264 := rfl
  have he : e small = 10616550 := by
    have hx : t * (small.C - 1) + k - 2 = 10616550 := rfl
    have hy : D small / 2 = 11730632 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 3415738933460328504 := by decide +kernel

private def fee (r n : ℕ) := 83084 * r + 47989 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨74971183, 23461264, 10616550⟩) (componentCap a) + 3415738933460328504

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 83084 := rfl
  have hgap : gap A = 47989 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 66306141537890830461

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 66306141537890830461)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 64 0 0 :=
  0x42ba6770f5626c55 |+| 0x42b34f1fc9cf6ee8 |+| 0x42ac36ce9e3de865 |+| 0x42a51e8f32453955 |+| 0x429e064fc64f7819 |+| 0x4296ee105a5ca4b1 |+| 0x428fd5d0ee6cbf1d |+| 0x4288bd91827fc75d |+| 0x4281a5521695bd71 |+| 0x427a8d12aaaea159 |+| 0x427374d33eca7315 |+| 0x426c5c93d2e932a5 |+| 0x42654454670ae009 |+| 0x425e2c14fb2f7b41 |+| 0x425713d58f57044d |+| 0x424ffb9623817b2d |+| 0x4248e356b7aedfe1 |+| 0x4241cb174bdf3269 |+| 0x423ab2d7e01272c5 |+| 0x42339a987448a0f5 |+| 0x422c82590881bcf9 |+| 0x42256a199cbdc6d1 |+| 0x421e51da30fcbe7d |+| 0x4217399ac53ea3fd |+| 0x4210215b59837751 |+| 0x4209091bedcb3879 |+| 0x4201f0dc8215e775 |+| 0x41fad89d16638445 |+| 0x41f3c05daab40ee9 |+| 0x41eca81e3f078761 |+| 0x41e58fded35dedad |+| 0x41de779f67b741cd |+| 0x41d75f5ffc1383c1 |+| 0x41d047209072b389 |+| 0x41c92ee124d4d125 |+| 0x41c216a1b939dc95 |+| 0x41bafe624da1d5d9 |+| 0x41b3e622e20cbcf1 |+| 0x41accde3767a91dd |+| 0x41a5b5a40aeb549d |+| 0x419e9d649f5f0531 |+| 0x4197852533d5a399 |+| 0x41906ce5c84f2fd5 |+| 0x418954a65ccba9e5 |+| 0x41823c66f14b11c9 |+| 0x417b242785cd6781 |+| 0x41740be81a52ab0d |+| 0x416cf3a8aedadc6d |+| 0x4165db694365fba1 |+| 0x415ec329d7f408a9 |+| 0x4157aaea6c850385 |+| 0x415092ab0118ec35 |+| 0x41497a6b95afc2b9 |+| 0x4142622c2a498711 |+| 0x413b49ecbee6393d |+| 0x413431ad5385d93d |+| 0x412d196de8286711 |+| 0x4126012e7ccde2b9 |+| 0x411ee8ef11764c35 |+| 0x4117d0afa621a385 |+| 0x4110b8703acfe8a9 |+| 0x4109a030cf811ba1 |+| 0x410287f164353c6d |+| 0x40fb6fb1f8ec4b0d |+| done
private theorem cost_1_0 : Band 1 63 1 0 :=
  0x42928b0e91950560 |+| 0x428b745824687a6d |+| 0x42845db376d4c6ed |+| 0x427d470ec9440141 |+| 0x4276306a1bb62969 |+| 0x426f19c56e2b3f65 |+| 0x42680320c0a34335 |+| 0x4260ec7c131e34d9 |+| 0x4259d5d7659c1451 |+| 0x4252bf32b81ce19d |+| 0x424ba88e0aa09cbd |+| 0x424491e95d2745b1 |+| 0x423d7b44afb0dc79 |+| 0x423664a0023d6115 |+| 0x422f4dfb54ccd385 |+| 0x42283756a75f33c9 |+| 0x422120b1f9f481e1 |+| 0x421a0a0d4c8cbdcd |+| 0x4212f3689f27e78d |+| 0x420bdcc3f1c5ff21 |+| 0x4204c61f44670489 |+| 0x41fdaf7a970af7c5 |+| 0x41f698d5e9b1d8d5 |+| 0x41ef82313c5ba7b9 |+| 0x41e86b8c8f086471 |+| 0x41e154e7e1b80efd |+| 0x41da3e43346aa75d |+| 0x41d3279e87202d91 |+| 0x41cc10f9d9d8a199 |+| 0x41c4fa552c940375 |+| 0x41bde3b07f525325 |+| 0x41b6cd0bd21390a9 |+| 0x41afb66724d7bc01 |+| 0x41a89fc2779ed52d |+| 0x41a1891dca68dc2d |+| 0x419a72791d35d101 |+| 0x41935bd47005b3a9 |+| 0x418c452fc2d88425 |+| 0x41852e8b15ae4275 |+| 0x417e17e66886ee99 |+| 0x41770141bb628891 |+| 0x416fea9d0e41105d |+| 0x4168d3f8612285fd |+| 0x4161bd53b406e971 |+| 0x415aa6af06ee3ab9 |+| 0x4153900a59d879d5 |+| 0x414c7965acc5a6c5 |+| 0x414562c0ffb5c189 |+| 0x413e4c1c52a8ca21 |+| 0x41373577a59ec08d |+| 0x41301ed2f897a4cd |+| 0x4129082e4b9376e1 |+| 0x4121f1899e9236c9 |+| 0x411adae4f193e485 |+| 0x4113c44044988015 |+| 0x410cad9b97a00979 |+| 0x410596f6eaaa80b1 |+| 0x40fe80523db7e5bd |+| 0x40f769ad90c8389d |+| 0x40f05308e3db7951 |+| 0x40e93c6436f1a7d9 |+| 0x40e225bf8a0ac435 |+| done
private theorem cost_2_0 : Band 2 61 2 0 :=
  0x426a665538409a01 |+| 0x42635176635dd141 |+| 0x425c3c978e7df655 |+| 0x425527b8b9a1093d |+| 0x424e12d9e4c709f9 |+| 0x4246fdfb0feff889 |+| 0x423fe91c3b1bd4ed |+| 0x4238d43d664a9f25 |+| 0x4231bf5e917c5731 |+| 0x422aaa7fbcb0fd11 |+| 0x422395a0e7e890c5 |+| 0x421c80c21323124d |+| 0x42156be33e6081a9 |+| 0x420e570469a0ded9 |+| 0x4207422594e429dd |+| 0x42002d46c02a62b5 |+| 0x41f91867eb738961 |+| 0x41f2038916bf9de1 |+| 0x41eaeeaa420ea035 |+| 0x41e3d9cb6d60905d |+| 0x41dcc4ec98b56e59 |+| 0x41d5b00dc40d3a29 |+| 0x41ce9b2eef67f3cd |+| 0x41c786501ac59b45 |+| 0x41c0717146263091 |+| 0x41b95c927189b3b1 |+| 0x41b247b39cf024a5 |+| 0x41ab32d4c859836d |+| 0x41a41df5f3c5d009 |+| 0x419d09171f350a79 |+| 0x4195f4384aa732bd |+| 0x418edf59761c48d5 |+| 0x4187ca7aa1944cc1 |+| 0x4180b59bcd0f3e81 |+| 0x4179a0bcf88d1e15 |+| 0x41728bde240deb7d |+| 0x416b76ff4f91a6b9 |+| 0x416462207b184fc9 |+| 0x415d4d41a6a1e6ad |+| 0x41563862d22e6b65 |+| 0x414f2383fdbdddf1 |+| 0x41480ea529503e51 |+| 0x4140f9c654e58c85 |+| 0x4139e4e7807dc88d |+| 0x4132d008ac18f269 |+| 0x412bbb29d7b70a19 |+| 0x4124a64b03580f9d |+| 0x411d916c2efc02f5 |+| 0x41167c8d5aa2e421 |+| 0x410f67ae864cb321 |+| 0x410852cfb1f96ff5 |+| 0x41013df0dda91a9d |+| 0x40fa2912095bb319 |+| 0x40f3143335113969 |+| 0x40ebff5460c9ad8d |+| 0x40e4ea758c850f85 |+| 0x40ddd596b8435f51 |+| 0x40d6c0b7e4049cf1 |+| 0x40cfabd90fc8c865 |+| done
private theorem cost_2_1 : Band 1 61 2 1 :=
  0x42917df2620b07ea |+| 0x428a692ce7db56e7 |+| 0x42b0f7c8d3d8b81c |+| 0x42d78664bfd90725 |+| 0x42fe1500abdc4402 |+| 0x4324a39c97e26eb3 |+| 0x434b323883eb8738 |+| 0x4371c0d46ff78d91 |+| 0x43984f705c0681be |+| 0x43bede0c481863bf |+| 0x43e56ca8342d3394 |+| 0x440bfb442044f13d |+| 0x443289e00c5f9cba |+| 0x4459187bf87d360b |+| 0x447fa717e49dbd30 |+| 0x44a635b3d0c13229 |+| 0x44ccc44fbce794f6 |+| 0x44f352eba910e597 |+| 0x4519e187953d240c |+| 0x45407023816c5055 |+| 0x4566febf6d9e6a72 |+| 0x458d8d5b59d37263 |+| 0x45b41bf7460b6828 |+| 0x45daaa9332464bc1 |+| 0x4601392f1e841d2e |+| 0x4627c7cb0ac4dc6f |+| 0x464e5666f7088984 |+| 0x4674e502e34f246d |+| 0x469b739ecf98ad2a |+| 0x46c2023abbe523bb |+| 0x46e890d6a8348820 |+| 0x470f1f729486da59 |+| 0x4735ae0e80dc1a66 |+| 0x475c3caa6d344847 |+| 0x4782cb46598f63fc |+| 0x47a959e245ed6d85 |+| 0x47cfe87e324e64e2 |+| 0x47f6771a1eb24a13 |+| 0x481d05b60b191d18 |+| 0x48439451f782ddf1 |+| 0x486a22ede3ef8c9e |+| 0x4890b189d05f291f |+| 0x48b74025bcd1b374 |+| 0x48ddcec1a9472b9d |+| 0x49045d5d95bf919a |+| 0x492aebf9823ae56b |+| 0x49517a956eb92710 |+| 0x497809315b3a5689 |+| 0x499e97cd47be73d6 |+| 0x49c5266934457ef7 |+| 0x49ebb50520cf77ec |+| 0x4a1243a10d5c5eb5 |+| 0x4a38d23cf9ec3352 |+| 0x4a5f60d8e67ef5c3 |+| 0x4a85ef74d314a608 |+| 0x4aac7e10bfad4421 |+| 0x4ad30cacac48d00e |+| 0x4af99b4898e749cf |+| 0x4b2029e48588b164 |+| 0x4b46b880722d06cd |+| done
private theorem cost_3_0 : Band 3 60 3 0 :=
  0x42429219827062d1 |+| 0x423b7edf9048d5fd |+| 0x42346ba59e2436fd |+| 0x422d586bac0285d1 |+| 0x42264531b9e3c279 |+| 0x421f31f7c7c7ecf5 |+| 0x42181ebdd5af0545 |+| 0x42110b83e3990b69 |+| 0x4209f849f185ff61 |+| 0x4202e50fff75e12d |+| 0x41fbd1d60d68b0cd |+| 0x41f4be9c1b5e6e41 |+| 0x41edab6229571989 |+| 0x41e698283752b2a5 |+| 0x41df84ee45513995 |+| 0x41d871b45352ae59 |+| 0x41d15e7a615710f1 |+| 0x41ca4b406f5e615d |+| 0x41c338067d689f9d |+| 0x41bc24cc8b75cbb1 |+| 0x41b511929985e599 |+| 0x41adfe58a798ed55 |+| 0x41a6eb1eb5aee2e5 |+| 0x419fd7e4c3c7c649 |+| 0x4198c4aad1e39781 |+| 0x4191b170e002568d |+| 0x418a9e36ee24036d |+| 0x41838afcfc489e21 |+| 0x417c77c30a7026a9 |+| 0x41756489189a9d05 |+| 0x416e514f26c80135 |+| 0x41673e1534f85339 |+| 0x41602adb432b9311 |+| 0x415917a15161c0bd |+| 0x415204675f9adc3d |+| 0x414af12d6dd6e591 |+| 0x4143ddf37c15dcb9 |+| 0x413ccab98a57c1b5 |+| 0x4135b77f989c9485 |+| 0x412ea445a6e45529 |+| 0x4127910bb52f03a1 |+| 0x41207dd1c37c9fed |+| 0x41196a97d1cd2a0d |+| 0x4112575de020a201 |+| 0x410b4423ee7707c9 |+| 0x410430e9fcd05b65 |+| 0x40fd1db00b2c9cd5 |+| 0x40f60a76198bcc19 |+| 0x40eef73c27ede931 |+| 0x40e7e4023652f41d |+| 0x40e0d0c844baecdd |+| 0x40d9bd8e5325d371 |+| 0x40d2aa546193a7d9 |+| 0x40cb971a70046a15 |+| 0x40c483e07e781a25 |+| 0x40bd70a68ceeb809 |+| 0x40b65d6c9b6843c1 |+| done
private theorem cost_3_1 : Band 2 60 3 1 :=
  0x434ddcb21cb199d9 |+| 0x4346c98760e85b50 |+| 0x440a8bac4ced4c81 |+| 0x44ce4dd138f52b86 |+| 0x45920ff624fff85f |+| 0x4655d21b110db30c |+| 0x4719943ffd1e5b8d |+| 0x47dd5664e931f1e2 |+| 0x48a11889d548760b |+| 0x4964daaec161e808 |+| 0x4a289cd3ad7e47d9 |+| 0x4aec5ef8999d957e |+| 0x4bb0211d85bfd0f7 |+| 0x4c73e34271e4fa44 |+| 0x4d37a5675e0d1165 |+| 0x4dfb678c4a38165a |+| 0x4ebf29b136660923 |+| 0x4f82ebd62296e9c0 |+| 0x5046adfb0ecab831 |+| 0x510a701ffb017476 |+| 0x51ce3244e73b1e8f |+| 0x5291f469d377b67c |+| 0x5355b68ebfb73c3d |+| 0x541978b3abf9afd2 |+| 0x54dd3ad8983f113b |+| 0x55a0fcfd84876078 |+| 0x5664bf2270d29d89 |+| 0x572881475d20c86e |+| 0x57ec436c4971e127 |+| 0x58b0059135c5e7b4 |+| 0x5973c7b6221cdc15 |+| 0x5a3789db0e76be4a |+| 0x5afb4bfffad38e53 |+| 0x5bbf0e24e7334c30 |+| 0x5c82d049d395f7e1 |+| 0x5d46926ebffb9166 |+| 0x5e0a5493ac6418bf |+| 0x5ece16b898cf8dec |+| 0x5f91d8dd853df0ed |+| 0x60559b0271af41c2 |+| 0x61195d275e23806b |+| 0x61dd1f4c4a9aace8 |+| 0x62a0e1713714c739 |+| 0x6364a3962391cf5e |+| 0x642865bb1011c557 |+| 0x64ec27dffc94a924 |+| 0x65afea04e91a7ac5 |+| 0x6673ac29d5a33a3a |+| 0x67376e4ec22ee783 |+| 0x67fb3073aebd82a0 |+| 0x68bef2989b4f0b91 |+| 0x6982b4bd87e38256 |+| 0x6a4676e2747ae6ef |+| 0x6b0a39076115395c |+| 0x6bcdfb2c4db2799d |+| 0x6c91bd513a52a7b2 |+| 0x6d557f7626f5c39b |+| 0x6e19419b139bcd58 |+| done
private theorem cost_4_0 : Band 4 58 4 0 :=
  0x421a7f4acc776081 |+| 0x42136de0d756fec9 |+| 0x420c5c76e2398ae5 |+| 0x42054b0ced1f04d5 |+| 0x41fe39a2f8076c99 |+| 0x41f7283902f2c231 |+| 0x41f016cf0de1059d |+| 0x41e9056518d236dd |+| 0x41e1f3fb23c655f1 |+| 0x41dae2912ebd62d9 |+| 0x41d3d12739b75d95 |+| 0x41ccbfbd44b44625 |+| 0x41c5ae534fb41c89 |+| 0x41be9ce95ab6e0c1 |+| 0x41b78b7f65bc92cd |+| 0x41b07a1570c532ad |+| 0x41a968ab7bd0c061 |+| 0x41a2574186df3be9 |+| 0x419b45d791f0a545 |+| 0x4194346d9d04fc75 |+| 0x418d2303a81c4179 |+| 0x41861199b3367451 |+| 0x417f002fbe5394fd |+| 0x4177eec5c973a37d |+| 0x4170dd5bd4969fd1 |+| 0x4169cbf1dfbc89f9 |+| 0x4162ba87eae561f5 |+| 0x415ba91df61127c5 |+| 0x415497b4013fdb69 |+| 0x414d864a0c717ce1 |+| 0x414674e017a60c2d |+| 0x413f637622dd894d |+| 0x4138520c2e17f441 |+| 0x413140a239554d09 |+| 0x412a2f38449593a5 |+| 0x41231dce4fd8c815 |+| 0x411c0c645b1eea59 |+| 0x4114fafa6667fa71 |+| 0x410de99071b3f85d |+| 0x4106d8267d02e41d |+| 0x40ffc6bc8854bdb1 |+| 0x40f8b55293a98519 |+| 0x40f1a3e89f013a55 |+| 0x40ea927eaa5bdd65 |+| 0x40e38114b5b96e49 |+| 0x40dc6faac119ed01 |+| 0x40d55e40cc7d598d |+| 0x40ce4cd6d7e3b3ed |+| 0x40c73b6ce34cfc21 |+| 0x40c02a02eeb93229 |+| 0x40b91898fa285605 |+| 0x40b2072f059a67b5 |+| 0x40aaf5c5110f6739 |+| 0x40a3e45b1c875491 |+| done
private theorem cost_4_1 : Band 3 58 4 1 :=
  0x44b1494ab6668da0 |+| 0x44aa37e5d34fb0c1 |+| 0x46103fdfa322457e |+| 0x477647d972f7c80f |+| 0x48dc4fd342d03874 |+| 0x4a4257cd12ab96ad |+| 0x4ba85fc6e289e2ba |+| 0x4d0e67c0b26b1c9b |+| 0x4e746fba824f4450 |+| 0x4fda77b4523659d9 |+| 0x51407fae22205d36 |+| 0x52a687a7f20d4e67 |+| 0x540c8fa1c1fd2d6c |+| 0x5572979b91effa45 |+| 0x56d89f9561e5b4f2 |+| 0x583ea78f31de5d73 |+| 0x59a4af8901d9f3c8 |+| 0x5b0ab782d1d877f1 |+| 0x5c70bf7ca1d9e9ee |+| 0x5dd6c77671de49bf |+| 0x5f3ccf7041e59764 |+| 0x60a2d76a11efd2dd |+| 0x6208df63e1fcfc2a |+| 0x636ee75db20d134b |+| 0x64d4ef5782201840 |+| 0x663af75152360b09 |+| 0x67a0ff4b224eeba6 |+| 0x69070744f26aba17 |+| 0x6a6d0f3ec289765c |+| 0x6bd3173892ab2075 |+| 0x6d391f3262cfb862 |+| 0x6e9f272c32f73e23 |+| 0x70052f260321b1b8 |+| 0x716b371fd34f1321 |+| 0x72d13f19a37f625e |+| 0x7437471373b29f6f |+| 0x759d4f0d43e8ca54 |+| 0x770357071421e30d |+| 0x78695f00e45de99a |+| 0x79cf66fab49cddfb |+| 0x7b356ef484dec030 |+| 0x7c9b76ee55239039 |+| 0x7e017ee8256b4e16 |+| 0x7f6786e1f5b5f9c7 |+| 0x80cd8edbc603934c |+| 0x823396d596541aa5 |+| 0x83999ecf66a78fd2 |+| 0x84ffa6c936fdf2d3 |+| 0x8665aec3075743a8 |+| 0x87cbb6bcd7b38251 |+| 0x8931beb6a812aece |+| 0x8a97c6b07874c91f |+| 0x8bfdceaa48d9d144 |+| 0x8d63d6a41941c73d |+| 0x8ec9de9de9acab0a |+| done
private theorem cost_4_2 : Band 2 58 4 2 :=
  0x45e51ddee7967365 |+| 0x45de0ca51eca0ecc |+| 0x45d6fb6b55ff211d |+| 0x47e459b0de841daa |+| 0x49f1b7f66717bf5b |+| 0x4bff163befba0630 |+| 0x4e0c7481786af229 |+| 0x5019d2c7012a8346 |+| 0x5227310c89f8b987 |+| 0x54348f5212d594ec |+| 0x5641ed979bc11575 |+| 0x584f4bdd24bb3b22 |+| 0x5a5caa22adc405f3 |+| 0x5c6a086836db75e8 |+| 0x5e7766adc0018b01 |+| 0x6084c4f34936453e |+| 0x62922338d279a49f |+| 0x649f817e5bcba924 |+| 0x66acdfc3e52c52cd |+| 0x68ba3e096e9ba19a |+| 0x6ac79c4ef819958b |+| 0x6cd4fa9481a62ea0 |+| 0x6ee258da0b416cd9 |+| 0x70efb71f94eb5036 |+| 0x72fd15651ea3d8b7 |+| 0x750a73aaa86b065c |+| 0x7717d1f03240d925 |+| 0x79253035bc255112 |+| 0x7b328e7b46186e23 |+| 0x7d3fecc0d01a3058 |+| 0x7f4d4b065a2a97b1 |+| 0x815aa94be449a42e |+| 0x836807916e7755cf |+| 0x857565d6f8b3ac94 |+| 0x8782c41c82fea87d |+| 0x899022620d58498a |+| 0x8b9d80a797c08fbb |+| 0x8daadeed22377b10 |+| 0x8fb83d32acbd0b89 |+| 0x91c59b7837514126 |+| 0x93d2f9bdc1f41be7 |+| 0x95e058034ca59bcc |+| 0x97edb648d765c0d5 |+| 0x99fb148e62348b02 |+| 0x9c0872d3ed11fa53 |+| 0x9e15d11977fe0ec8 |+| 0xa0232f5f02f8c861 |+| 0xa2308da48e02271e |+| 0xa43debea191a2aff |+| 0xa64b4a2fa440d404 |+| 0xa858a8752f76222d |+| 0xaa6606bababa157a |+| 0xac736500460cadeb |+| 0xae80c345d16deb80 |+| 0xb08e218b5cddce39 |+| 0xb29b7fd0e85c5616 |+| done
private theorem cost_5_0 : Band 5 57 5 0 :=
  0x41f2b335c4a25915 |+| 0x41eba370b23d3349 |+| 0x41e493ab9fdafb51 |+| 0x41dd83e68d7bb12d |+| 0x41d674217b1f54dd |+| 0x41cf645c68c5e661 |+| 0x41c85497566f65b9 |+| 0x41c144d2441bd2e5 |+| 0x41ba350d31cb2de5 |+| 0x41b325481f7d76b9 |+| 0x41ac15830d32ad61 |+| 0x41a505bdfaead1dd |+| 0x419df5f8e8a5e42d |+| 0x4196e633d663e451 |+| 0x418fd66ec424d249 |+| 0x4188c6a9b1e8ae15 |+| 0x4181b6e49faf77b5 |+| 0x417aa71f8d792f29 |+| 0x4173975a7b45d471 |+| 0x416c87956915678d |+| 0x416577d056e7e87d |+| 0x415e680b44bd5741 |+| 0x415758463295b3d9 |+| 0x415048812070fe45 |+| 0x414938bc0e4f3685 |+| 0x414228f6fc305c99 |+| 0x413b1931ea147081 |+| 0x4134096cd7fb723d |+| 0x412cf9a7c5e561cd |+| 0x4125e9e2b3d23f31 |+| 0x411eda1da1c20a69 |+| 0x4117ca588fb4c375 |+| 0x4110ba937daa6a55 |+| 0x4109aace6ba2ff09 |+| 0x41029b09599e8191 |+| 0x40fb8b44479cf1ed |+| 0x40f47b7f359e501d |+| 0x40ed6bba23a29c21 |+| 0x40e65bf511a9d5f9 |+| 0x40df4c2fffb3fda5 |+| 0x40d83c6aedc11325 |+| 0x40d12ca5dbd11679 |+| 0x40ca1ce0c9e407a1 |+| 0x40c30d1bb7f9e69d |+| 0x40bbfd56a612b36d |+| 0x40b4ed91942e6e11 |+| 0x40adddcc824d1689 |+| 0x40a6ce07706eacd5 |+| 0x409fbe425e9330f5 |+| 0x4098ae7d4cbaa2e9 |+| 0x40919eb83ae502b1 |+| 0x408a8ef32912504d |+| done
private theorem cost_5_1 : Band 4 57 5 1 :=
  0x46b74a5bb60f6493 |+| 0x46b03a91915efa2e |+| 0x48b888352ab34347 |+| 0x4ac0d5d8c40a7a34 |+| 0x4cc9237c5d649ef5 |+| 0x4ed1711ff6c1b18a |+| 0x50d9bec39021b1f3 |+| 0x52e20c672984a030 |+| 0x54ea5a0ac2ea7c41 |+| 0x56f2a7ae5c534626 |+| 0x58faf551f5befddf |+| 0x5b0342f58f2da36c |+| 0x5d0b9099289f36cd |+| 0x5f13de3cc213b802 |+| 0x611c2be05b8b270b |+| 0x63247983f50583e8 |+| 0x652cc7278e82ce99 |+| 0x673514cb2803071e |+| 0x693d626ec1862d77 |+| 0x6b45b0125b0c41a4 |+| 0x6d4dfdb5f49543a5 |+| 0x6f564b598e21337a |+| 0x715e98fd27b01123 |+| 0x7366e6a0c141dca0 |+| 0x756f34445ad695f1 |+| 0x777781e7f46e3d16 |+| 0x797fcf8b8e08d20f |+| 0x7b881d2f27a654dc |+| 0x7d906ad2c146c57d |+| 0x7f98b8765aea23f2 |+| 0x81a10619f490703b |+| 0x83a953bd8e39aa58 |+| 0x85b1a16127e5d249 |+| 0x87b9ef04c194e80e |+| 0x89c23ca85b46eba7 |+| 0x8bca8a4bf4fbdd14 |+| 0x8dd2d7ef8eb3bc55 |+| 0x8fdb2593286e896a |+| 0x91e37336c22c4453 |+| 0x93ebc0da5beced10 |+| 0x95f40e7df5b083a1 |+| 0x97fc5c218f770806 |+| 0x9a04a9c529407a3f |+| 0x9c0cf768c30cda4c |+| 0x9e15450c5cdc282d |+| 0xa01d92aff6ae63e2 |+| 0xa225e05390838d6b |+| 0xa42e2df72a5ba4c8 |+| 0xa6367b9ac436a9f9 |+| 0xa83ec93e5e149cfe |+| 0xaa4716e1f7f57dd7 |+| 0xac4f648591d94c84 |+| 0xae57b2292bc00905 |+| done
private theorem cost_5_2 : Band 3 57 5 2 :=
  0x4a6a0de5ad32b91a |+| 0x4a62fe46a2ccc6fb |+| 0x4a5beea798684bc6 |+| 0x4df9e6735704956f |+| 0x5197de3f15af843c |+| 0x5535d60ad469182d |+| 0x58d3cdd693315142 |+| 0x5c71c5a252082f7b |+| 0x600fbd6e10edb2d8 |+| 0x63adb539cfe1db59 |+| 0x674bad058ee4a8fe |+| 0x6ae9a4d14df61bc7 |+| 0x6e879c9d0d1633b4 |+| 0x72259468cc44f0c5 |+| 0x75c38c348b8252fa |+| 0x796184004ace5a53 |+| 0x7cff7bcc0a2906d0 |+| 0x809d7397c9925871 |+| 0x843b6b63890a4f36 |+| 0x87d9632f4890eb1f |+| 0x8b775afb08262c2c |+| 0x8f1552c6c7ca125d |+| 0x92b34a92877c9db2 |+| 0x9651425e473dce2b |+| 0x99ef3a2a070da3c8 |+| 0x9d8d31f5c6ec1e89 |+| 0xa12b29c186d93e6e |+| 0xa4c9218d46d50377 |+| 0xa867195906df6da4 |+| 0xac051124c6f87cf5 |+| 0xafa308f08720316a |+| 0xb34100bc47568b03 |+| 0xb6def888079b89c0 |+| 0xba7cf053c7ef2da1 |+| 0xbe1ae81f885176a6 |+| 0xc1b8dfeb48c264cf |+| 0xc556d7b70941f81c |+| 0xc8f4cf82c9d0308d |+| 0xcc92c74e8a6d0e22 |+| 0xd030bf1a4b1890db |+| 0xd3ceb6e60bd2b8b8 |+| 0xd76caeb1cc9b85b9 |+| 0xdb0aa67d8d72f7de |+| 0xdea89e494e590f27 |+| 0xe24696150f4dcb94 |+| 0xe5e48de0d0512d25 |+| 0xe98285ac916333da |+| 0xed207d785283dfb3 |+| 0xf0be754413b330b0 |+| 0xf45c6d0fd4f126d1 |+| 0xf7fa64db963dc216 |+| 0xfb985ca75799027f |+| 0xff3654731902e80c |+| 0x102d44c3eda7b72bd |+| done
private theorem cost_6_0 : Band 6 55 6 0 :=
  0x41cab2478dadf661 |+| 0x41c3a452784ffbb1 |+| 0x41bc965d62f4eed5 |+| 0x41b588684d9ccfcd |+| 0x41ae7a7338479e99 |+| 0x41a76c7e22f55b39 |+| 0x41a05e890da605ad |+| 0x41995093f8599df5 |+| 0x4192429ee3102411 |+| 0x418b34a9cdc99801 |+| 0x418426b4b885f9c5 |+| 0x417d18bfa345495d |+| 0x41760aca8e0786c9 |+| 0x416efcd578ccb209 |+| 0x4167eee06394cb1d |+| 0x4160e0eb4e5fd205 |+| 0x4159d2f6392dc6c1 |+| 0x4152c50123fea951 |+| 0x414bb70c0ed279b5 |+| 0x4144a916f9a937ed |+| 0x413d9b21e482e3f9 |+| 0x41368d2ccf5f7dd9 |+| 0x412f7f37ba3f058d |+| 0x41287142a5217b15 |+| 0x4121634d9006de71 |+| 0x411a55587aef2fa1 |+| 0x4113476365da6ea5 |+| 0x410c396e50c89b7d |+| 0x41052b793bb9b629 |+| 0x40fe1d8426adbea9 |+| 0x40f70f8f11a4b4fd |+| 0x40f00199fc9e9925 |+| 0x40e8f3a4e79b6b21 |+| 0x40e1e5afd29b2af1 |+| 0x40dad7babd9dd895 |+| 0x40d3c9c5a8a3740d |+| 0x40ccbbd093abfd59 |+| 0x40c5addb7eb77479 |+| 0x40be9fe669c5d96d |+| 0x40b791f154d72c35 |+| 0x40b083fc3feb6cd1 |+| 0x40a976072b029b41 |+| 0x40a26812161cb785 |+| 0x409b5a1d0139c19d |+| 0x40944c27ec59b989 |+| 0x408d3e32d77c9f49 |+| 0x4086303dc2a272dd |+| 0x407f2248adcb3445 |+| 0x4078145398f6e381 |+| done
private theorem cost_6_1 : Band 5 55 6 1 :=
  0x495f50de9c55e8d6 |+| 0x495842da5057e01b |+| 0x4c02d652cd79ccc0 |+| 0x4ead69cb4a9ea739 |+| 0x5157fd43c7c66f86 |+| 0x540290bc44f125a7 |+| 0x56ad2434c21ec99c |+| 0x5957b7ad3f4f5b65 |+| 0x5c024b25bc82db02 |+| 0x5eacde9e39b94873 |+| 0x61577216b6f2a3b8 |+| 0x6402058f342eecd1 |+| 0x66ac9907b16e23be |+| 0x69572c802eb0487f |+| 0x6c01bff8abf55b14 |+| 0x6eac5371293d5b7d |+| 0x7156e6e9a68849ba |+| 0x74017a6223d625cb |+| 0x76ac0ddaa126efb0 |+| 0x7956a1531e7aa769 |+| 0x7c0134cb9bd14cf6 |+| 0x7eabc844192ae057 |+| 0x81565bbc9687618c |+| 0x8400ef3513e6d095 |+| 0x86ab82ad91492d72 |+| 0x895616260eae7823 |+| 0x8c00a99e8c16b0a8 |+| 0x8eab3d170981d701 |+| 0x9155d08f86efeb2e |+| 0x940064080460ed2f |+| 0x96aaf78081d4dd04 |+| 0x99558af8ff4bbaad |+| 0x9c001e717cc5862a |+| 0x9eaab1e9fa423f7b |+| 0xa155456277c1e6a0 |+| 0xa3ffd8daf5447b99 |+| 0xa6aa6c5372c9fe66 |+| 0xa954ffcbf0526f07 |+| 0xabff93446dddcd7c |+| 0xaeaa26bceb6c19c5 |+| 0xb154ba3568fd53e2 |+| 0xb3ff4dade6917bd3 |+| 0xb6a9e12664289198 |+| 0xb954749ee1c29531 |+| 0xbbff08175f5f869e |+| 0xbea99b8fdcff65df |+| 0xc1542f085aa232f4 |+| 0xc3fec280d847eddd |+| 0xc6a955f955f0969a |+| 0xc953e971d39c2d2b |+| done
private theorem cost_6_2 : Band 4 55 6 2 :=
  0x508e83e351674227 |+| 0x5087760a1fb3b1b2 |+| 0x50806830ee019827 |+| 0x55b40bcec67b427c |+| 0x5ae7af6c9f0391f5 |+| 0x601b530a779a8692 |+| 0x654ef6a850402053 |+| 0x6a829a4628f45f38 |+| 0x6fb63de401b74341 |+| 0x74e9e181da88cc6e |+| 0x7a1d851fb368fabf |+| 0x7f5128bd8c57ce34 |+| 0x8484cc5b655546cd |+| 0x89b86ff93e61648a |+| 0x8eec1397177c276b |+| 0x941fb734f0a58f70 |+| 0x99535ad2c9dd9c99 |+| 0x9e86fe70a3244ee6 |+| 0xa3baa20e7c79a657 |+| 0xa8ee45ac55dda2ec |+| 0xae21e94a2f5044a5 |+| 0xb3558ce808d18b82 |+| 0xb8893085e2617783 |+| 0xbdbcd423bc0008a8 |+| 0xc2f077c195ad3ef1 |+| 0xc8241b5f6f691a5e |+| 0xcd57befd49339aef |+| 0xd28b629b230cc0a4 |+| 0xd7bf0638fcf48b7d |+| 0xdcf2a9d6d6eafb7a |+| 0xe2264d74b0f0109b |+| 0xe759f1128b03cae0 |+| 0xec8d94b065262a49 |+| 0xf1c1384e3f572ed6 |+| 0xf6f4dbec1996d887 |+| 0xfc287f89f3e5275c |+| 0x1015c2327ce421b55 |+| 0x1068fc6c5a8adb472 |+| 0x10bc36a638327f2b3 |+| 0x110f70e015db0d618 |+| 0x1162ab19f38485ea1 |+| 0x11b5e553d12ee8c4e |+| 0x12091f8daeda35f1f |+| 0x125c59c78c866d714 |+| 0x12af94016a338f42d |+| 0x1302ce3b47e19b66a |+| 0x13560875259091dcb |+| 0x13a942af034072a50 |+| 0x13fc7ce8e0f13dbf9 |+| 0x144fb722bea2f32c6 |+| 0x14a2f15c9c5592eb7 |+| done
private theorem cost_6_3 : Band 3 55 6 3 :=
  0x5269ada23244daab |+| 0x52629ff41adbc27c |+| 0x525b924603742137 |+| 0x52548497ec0df6dc |+| 0x582f7f609ca7f5a7 |+| 0x5e0a7a294d680836 |+| 0x63e574f1fe4e2e89 |+| 0x69c06fbaaf5a68a0 |+| 0x6f9b6a83608cb67b |+| 0x7576654c11e5181a |+| 0x7b516014c3638d7d |+| 0x812c5add750816a4 |+| 0x870755a626d2b38f |+| 0x8ce2506ed8c3643e |+| 0x92bd4b378ada28b1 |+| 0x989846003d1700e8 |+| 0x9e7340c8ef79ece3 |+| 0xa44e3b91a202eca2 |+| 0xaa29365a54b20025 |+| 0xb00431230787276c |+| 0xb5df2bebba826277 |+| 0xbbba26b46da3b146 |+| 0xc195217d20eb13d9 |+| 0xc7701c45d4588a30 |+| 0xcd4b170e87ec144b |+| 0xd32611d73ba5b22a |+| 0xd9010c9fef8563cd |+| 0xdedc0768a38b2934 |+| 0xe4b7023157b7025f |+| 0xea91fcfa0c08ef4e |+| 0xf06cf7c2c080f001 |+| 0xf647f28b751f0478 |+| 0xfc22ed5429e32cb3 |+| 0x101fde81cdecd68b2 |+| 0x107d8e2e593ddb875 |+| 0x10db3ddae49141bfc |+| 0x1138ed876fe709347 |+| 0x11969d33fb3f31e56 |+| 0x11f44ce08699bbd29 |+| 0x1251fc8d11f6a6fc0 |+| 0x12afac399d55f361b |+| 0x130d5be628b7a103a |+| 0x136b0b92b41bafe1d |+| 0x13c8bb3f3f821ffc4 |+| 0x14266aebcaeaf152f |+| 0x14841a98565623e5e |+| 0x14e1ca44e1c3b7b51 |+| 0x153f79f16d33acc08 |+| 0x159d299df8a603083 |+| 0x15fad94a841aba8c2 |+| 0x165888f70f91d34c5 |+| 0x16b638a39b0b4d48c |+| done
private theorem cost_7_0 : Band 7 53 7 0 :=
  0x41a2ee5933d41eb9 |+| 0x419be20901315ff5 |+| 0x4194d5b8ce918f05 |+| 0x418dc9689bf4abe9 |+| 0x4186bd18695ab6a1 |+| 0x417fb0c836c3af2d |+| 0x4178a478042f958d |+| 0x41719827d19e69c1 |+| 0x416a8bd79f102bc9 |+| 0x41637f876c84dba5 |+| 0x415c733739fc7955 |+| 0x415566e7077704d9 |+| 0x414e5a96d4f47e31 |+| 0x41474e46a274e55d |+| 0x414041f66ff83a5d |+| 0x413935a63d7e7d31 |+| 0x413229560b07add9 |+| 0x412b1d05d893cc55 |+| 0x412410b5a622d8a5 |+| 0x411d046573b4d2c9 |+| 0x4115f8154149bac1 |+| 0x410eebc50ee1908d |+| 0x4107df74dc7c542d |+| 0x4100d324aa1a05a1 |+| 0x40f9c6d477baa4e9 |+| 0x40f2ba84455e3205 |+| 0x40ebae341304acf5 |+| 0x40e4a1e3e0ae15b9 |+| 0x40dd9593ae5a6c51 |+| 0x40d689437c09b0bd |+| 0x40cf7cf349bbe2fd |+| 0x40c870a317710311 |+| 0x40c16452e52910f9 |+| 0x40ba5802b2e40cb5 |+| 0x40b34bb280a1f645 |+| 0x40ac3f624e62cda9 |+| 0x40a533121c2692e1 |+| 0x409e26c1e9ed45ed |+| 0x40971a71b7b6e6cd |+| 0x40900e2185837581 |+| 0x408901d15352f209 |+| 0x4081f58121255c65 |+| 0x407ae930eefab495 |+| 0x4073dce0bcd2fa99 |+| 0x406cd0908aae2e71 |+| 0x4065c440588c501d |+| done
private theorem cost_7_1 : Band 6 53 7 1 :=
  0x4ca9e2201786e06d |+| 0x4ca2d5b689ef4a2c |+| 0x4fefaed8d092eb2d |+| 0x533c87fb17397a02 |+| 0x5689611d5de2f6ab |+| 0x59d63a3fa48f6128 |+| 0x5d231361eb3eb979 |+| 0x606fec8431f0ff9e |+| 0x63bcc5a678a63397 |+| 0x67099ec8bf5e5564 |+| 0x6a5677eb06196505 |+| 0x6da3510d4cd7627a |+| 0x70f02a2f93984dc3 |+| 0x743d0351da5c26e0 |+| 0x7789dc742122edd1 |+| 0x7ad6b59667eca296 |+| 0x7e238eb8aeb9452f |+| 0x817067daf588d59c |+| 0x84bd40fd3c5b53dd |+| 0x880a1a1f8330bff2 |+| 0x8b56f341ca0919db |+| 0x8ea3cc6410e46198 |+| 0x91f0a58657c29729 |+| 0x953d7ea89ea3ba8e |+| 0x988a57cae587cbc7 |+| 0x9bd730ed2c6ecad4 |+| 0x9f240a0f7358b7b5 |+| 0xa270e331ba45926a |+| 0xa5bdbc5401355af3 |+| 0xa90a957648281150 |+| 0xac576e988f1db581 |+| 0xafa447bad6164786 |+| 0xb2f120dd1d11c75f |+| 0xb63df9ff6410350c |+| 0xb98ad321ab11908d |+| 0xbcd7ac43f215d9e2 |+| 0xc0248566391d110b |+| 0xc3715e8880273608 |+| 0xc6be37aac73448d9 |+| 0xca0b10cd0e44497e |+| 0xcd57e9ef555737f7 |+| 0xd0a4c3119c6d1444 |+| 0xd3f19c33e385de65 |+| 0xd73e75562aa1965a |+| 0xda8b4e7871c03c23 |+| 0xddd8279ab8e1cfc0 |+| 0xe12500bd00065131 |+| done
private theorem cost_7_2 : Band 5 53 7 2 :=
  0x5848f456919f6b80 |+| 0x5841e8181e524d85 |+| 0x583adbd9ab06a674 |+| 0x5f042b1e8311c245 |+| 0x65cd7a635b2b833a |+| 0x6c96c9a83353e953 |+| 0x736018ed0b8af490 |+| 0x7a296831e3d0a4f1 |+| 0x80f2b776bc24fa76 |+| 0x87bc06bb9487f51f |+| 0x8e8556006cf994ec |+| 0x954ea5454579d9dd |+| 0x9c17f48a1e08c3f2 |+| 0xa2e143cef6a6532b |+| 0xa9aa9313cf528788 |+| 0xb073e258a80d6109 |+| 0xb73d319d80d6dfae |+| 0xbe0680e259af0377 |+| 0xc4cfd0273295cc64 |+| 0xcb991f6c0b8b3a75 |+| 0xd2626eb0e48f4daa |+| 0xd92bbdf5bda20603 |+| 0xdff50d3a96c36380 |+| 0xe6be5c7f6ff36621 |+| 0xed87abc449320de6 |+| 0xf450fb09227f5acf |+| 0xfb1a4a4dfbdb4cdc |+| 0x101e39992d545e40d |+| 0x108ace8d7aebf2062 |+| 0x10f76381c884701db |+| 0x1163f876161dd8878 |+| 0x11d08d6a63b82b439 |+| 0x123d225eb1536851e |+| 0x12a9b752feef8fb27 |+| 0x13164c474c8ca1654 |+| 0x1382e13b9a2a9d6a5 |+| 0x13ef762fe7c983c1a |+| 0x145c0b243569546b3 |+| 0x14c8a018830a0f670 |+| 0x1535350cd0abb4b51 |+| 0x15a1ca011e4e44556 |+| 0x160e5ef56bf1be47f |+| 0x167af3e9b996228cc |+| 0x16e788de073b7123d |+| 0x17541dd254e1aa0d2 |+| 0x17c0b2c6a288cd48b |+| 0x182d47baf030dad68 |+| 0x1899dcaf3dd9d2b69 |+| done
private theorem cost_7_3 : Band 4 53 7 3 :=
  0x5d9162732df0bbe4 |+| 0x5d8a565fd4ee162f |+| 0x5d834a4c7bece764 |+| 0x5d7c3e3922ed2f83 |+| 0x65db38d66254841a |+| 0x6e3a3373a1e1ec75 |+| 0x76992e10e1956894 |+| 0x7ef828ae216ef877 |+| 0x8757234b616e9c1e |+| 0x8fb61de8a1945389 |+| 0x98151885e1e01eb8 |+| 0xa07413232251fdab |+| 0xa8d30dc062e9f062 |+| 0xb132085da3a7f6dd |+| 0xb99102fae48c111c |+| 0xc1effd9825963f1f |+| 0xca4ef83566c680e6 |+| 0xd2adf2d2a81cd671 |+| 0xdb0ced6fe9993fc0 |+| 0xe36be80d2b3bbcd3 |+| 0xebcae2aa6d044daa |+| 0xf429dd47aef2f245 |+| 0xfc88d7e4f107aaa4 |+| 0x104e7d282334276c7 |+| 0x10d46cd1f75a356ae |+| 0x115a5c7bcb82a4a59 |+| 0x11e04c259fad751c8 |+| 0x12663bcf73daa6cfb |+| 0x12ec2b79480a39bf2 |+| 0x13721b231c3c2dead |+| 0x13f80accf0708352c |+| 0x147dfa76c4a739f6f |+| 0x1503ea2098e051d76 |+| 0x1589d9ca6d1bcaf41 |+| 0x160fc9744159a54d0 |+| 0x1695b91e1599e0e23 |+| 0x171ba8c7e9dc7db3a |+| 0x17a19871be217bc15 |+| 0x1827881b9268db0b4 |+| 0x18ad77c566b29b917 |+| 0x1933676f3afebd53e |+| 0x19b957190f4d40529 |+| 0x1a3f46c2e39e248d8 |+| 0x1ac5366cb7f16a04b |+| 0x1b4b26168c4710b82 |+| 0x1bd115c0609f18a7d |+| 0x1c57056a34f981d3c |+| 0x1cdcf51409564c3bf |+| 0x1d62e4bdddb577e06 |+| done
private theorem cost_8_0 : Band 8 50 8 0 :=
  0x417aff4b7be45ba1 |+| 0x4173f4cb4648c7f9 |+| 0x416cea4b10b02225 |+| 0x4165dfcadb1a6a25 |+| 0x415ed54aa5879ff9 |+| 0x4157caca6ff7c3a1 |+| 0x4150c04a3a6ad51d |+| 0x4149b5ca04e0d46d |+| 0x4142ab49cf59c191 |+| 0x413ba0c999d59c89 |+| 0x4134964964546555 |+| 0x412d8bc92ed61bf5 |+| 0x41268148f95ac069 |+| 0x411f76c8c3e252b1 |+| 0x41186c488e6cd2cd |+| 0x411161c858fa40bd |+| 0x410a5748238a9c81 |+| 0x41034cc7ee1de619 |+| 0x40fc4247b8b41d85 |+| 0x40f537c7834d42c5 |+| 0x40ee2d474de955d9 |+| 0x40e722c7188856c1 |+| 0x40e01846e32a457d |+| 0x40d90dc6adcf220d |+| 0x40d203467876ec71 |+| 0x40caf8c64321a4a9 |+| 0x40c3ee460dcf4ab5 |+| 0x40bce3c5d87fde95 |+| 0x40b5d945a3336049 |+| 0x40aecec56de9cfd1 |+| 0x40a7c44538a32d2d |+| 0x40a0b9c5035f785d |+| 0x4099af44ce1eb161 |+| 0x4092a4c498e0d839 |+| 0x408b9a4463a5ece5 |+| 0x40848fc42e6def65 |+| 0x407d8543f938dfb9 |+| 0x40767ac3c406bde1 |+| 0x406f70438ed789dd |+| 0x406865c359ab43ad |+| 0x40615b432481eb51 |+| 0x405a50c2ef5b80c9 |+| done
private theorem cost_8_1 : Band 7 50 8 1 :=
  0x5096828d4a5ef52c |+| 0x508f77e99579c095 |+| 0x547e96e0bfeb0522 |+| 0x586db5d7ea5f3783 |+| 0x5c5cd4cf14d657b8 |+| 0x604bf3c63f5065c1 |+| 0x643b12bd69cd619e |+| 0x682a31b4944d4b4f |+| 0x6c1950abbed022d4 |+| 0x70086fa2e955e82d |+| 0x73f78e9a13de9b5a |+| 0x77e6ad913e6a3c5b |+| 0x7bd5cc8868f8cb30 |+| 0x7fc4eb7f938a47d9 |+| 0x83b40a76be1eb256 |+| 0x87a3296de8b60aa7 |+| 0x8b924865135050cc |+| 0x8f81675c3ded84c5 |+| 0x93708653688da692 |+| 0x975fa54a9330b633 |+| 0x9b4ec441bdd6b3a8 |+| 0x9f3de338e87f9ef1 |+| 0xa32d0230132b780e |+| 0xa71c21273dda3eff |+| 0xab0b401e688bf3c4 |+| 0xaefa5f159340965d |+| 0xb2e97e0cbdf826ca |+| 0xb6d89d03e8b2a50b |+| 0xbac7bbfb13701120 |+| 0xbeb6daf23e306b09 |+| 0xc2a5f9e968f3b2c6 |+| 0xc69518e093b9e857 |+| 0xca8437d7be830bbc |+| 0xce7356cee94f1cf5 |+| 0xd26275c6141e1c02 |+| 0xd65194bd3ef008e3 |+| 0xda40b3b469c4e398 |+| 0xde2fd2ab949cac21 |+| 0xe21ef1a2bf77627e |+| 0xe60e1099ea5506af |+| 0xe9fd2f91153598b4 |+| 0xedec4e884019188d |+| 0xf1db6d7f6aff863a |+| done
private theorem cost_8_2 : Band 6 50 8 2 :=
  0x6198d038ee84ff49 |+| 0x6191c5c053ea42f8 |+| 0x618abb47b950fd91 |+| 0x69e9b65eab397a0e |+| 0x7248b1759d309baf |+| 0x7aa7ac8c8f366274 |+| 0x8306a7a3814ace5d |+| 0x8b65a2ba736ddf6a |+| 0x93c49dd1659f959b |+| 0x9c2398e857dff0f0 |+| 0xa48293ff4a2ef169 |+| 0xace18f163c8c9706 |+| 0xb5408a2d2ef8e1c7 |+| 0xbd9f85442173d1ac |+| 0xc5fe805b13fd66b5 |+| 0xce5d7b720695a0e2 |+| 0xd6bc7688f93c8033 |+| 0xdf1b719febf204a8 |+| 0xe77a6cb6deb62e41 |+| 0xefd967cdd188fcfe |+| 0xf83862e4c46a70df |+| 0x100975dfbb75a89e4 |+| 0x108f65912aa59480d |+| 0x1115554299d66ab5a |+| 0x119b44f409082b3cb |+| 0x122134a5783ad6160 |+| 0x12a72456e76e6b419 |+| 0x132d140856a2eabf6 |+| 0x13b303b9c5d8548f7 |+| 0x1438f36b350ea8b1c |+| 0x14bee31ca445e7265 |+| 0x1544d2ce137e0fed2 |+| 0x15cac27f82b723063 |+| 0x1650b230f1f120718 |+| 0x16d6a1e2612c082f1 |+| 0x175c9193d067da3ee |+| 0x17e281453fa496a0f |+| 0x186870f6aee23d554 |+| 0x18ee60a81e20ce5bd |+| 0x197450598d6049b4a |+| 0x19fa400afca0af5fb |+| 0x1a802fbc6be1ff5d0 |+| 0x1b061f6ddb2439ac9 |+| 0x1b8c0f1f4a675e4e6 |+| done
private theorem cost_8_3 : Band 5 50 8 3 :=
  0x6b5115aa2a650d85 |+| 0x6b4a0b5caa14c97a |+| 0x6b43010f29c5fc59 |+| 0x6b3bf6c1a978a622 |+| 0x7624037f5b736415 |+| 0x810c103d0d9435cc |+| 0x8bf41cfabfdb1b47 |+| 0x96dc29b872481486 |+| 0xa1c4367624db2189 |+| 0xacac4333d7944250 |+| 0xb7944ff18a7376db |+| 0xc27c5caf3d78bf2a |+| 0xcd64696cf0a41b3d |+| 0xd84c762aa3f58b14 |+| 0xe33482e8576d0eaf |+| 0xee1c8fa60b0aa60e |+| 0xf9049c63bece5131 |+| 0x103eca92172b81018 |+| 0x10ed4b5df26c7e2c3 |+| 0x119bcc29cdafdc932 |+| 0x124a4cf5a8f59c365 |+| 0x12f8cdc1843dbd15c |+| 0x13a74e8d5f883f317 |+| 0x1455cf593ad522896 |+| 0x150450251624671d9 |+| 0x15b2d0f0f1760cee0 |+| 0x166151bcccca13fab |+| 0x170fd288a8207c43a |+| 0x17be5354837945c8d |+| 0x186cd4205ed4708a4 |+| 0x191b54ec3a31fc87f |+| 0x19c9d5b81591e9c1e |+| 0x1a785683f0f438381 |+| 0x1b26d74fcc58e7ea8 |+| 0x1bd5581ba7bff8d93 |+| 0x1c83d8e783296b042 |+| 0x1d3259b35e953e6b5 |+| 0x1de0da7f3a03730ec |+| 0x1e8f5b4b157408ee7 |+| 0x1f3ddc16f0e7000a6 |+| 0x1fec5ce2cc5c58629 |+| 0x209addaea7d411f70 |+| 0x21495e7a834e2cc7b |+| 0x21f7df465ecaa8d4a |+| 0x22a660123a49861dd |+| done
private theorem cost_8_4 : Band 4 50 8 4 :=
  0x6dd3974cfce06191 |+| 0x6dcc8d2a96da95cc |+| 0x6dc5830830d640f1 |+| 0x6dbe78e5cad36300 |+| 0x6db76ec364d1fbf9 |+| 0x7946d3c7e86abd96 |+| 0x84d638cc6c4cb8e7 |+| 0x90659dd0f077edec |+| 0x9bf502d574ec5ca5 |+| 0xa78467d9f9aa0512 |+| 0xb313ccde7eb0e733 |+| 0xbea331e304010308 |+| 0xca3296e7899a5891 |+| 0xd5c1fbec0f7ce7ce |+| 0xe15160f095a8b0bf |+| 0xece0c5f51c1db364 |+| 0xf8702af9a2dbefbd |+| 0x103ff8ffe29e365ca |+| 0x10f8ef502b134158b |+| 0x11b1e5a0738cdff00 |+| 0x126adbf0bc0b12229 |+| 0x1323d241048dd7f06 |+| 0x13dcc8914d1531597 |+| 0x1495bee195a11e5dc |+| 0x154eb531de319efd5 |+| 0x1607ab8226c6b3382 |+| 0x16c0a1d26f605b0e3 |+| 0x17799822b7fe967f8 |+| 0x18328e7300a1658c1 |+| 0x18eb84c34948c833e |+| 0x19a47b1391f4be76f |+| 0x1a5d7163daa548554 |+| 0x1b1667b4235a65ced |+| 0x1bcf5e046c1416e3a |+| 0x1c885454b4d25b93b |+| 0x1d414aa4fd9533df0 |+| 0x1dfa40f5465c9fc59 |+| 0x1eb337458f289f476 |+| 0x1f6c2d95d7f932647 |+| 0x202523e620ce591cc |+| 0x20de1a3669a813705 |+| 0x21971086b286615f2 |+| 0x225006d6fb6942e93 |+| 0x2308fd274450b80e8 |+| 0x23c1f3778d3cc0cf1 |+| 0x247ae9c7d62d5d2ae |+| done
private theorem cost_9_0 : Band 9 48 9 0 :=
  0x41534383d005b3bd |+| 0x414c3aa87d255c01 |+| 0x414531cd2a47f219 |+| 0x413e28f1d76d7605 |+| 0x413720168495e7c5 |+| 0x4130173b31c14759 |+| 0x41290e5fdeef94c1 |+| 0x412205848c20cffd |+| 0x411afca93954f90d |+| 0x4113f3cde68c0ff1 |+| 0x410ceaf293c614a9 |+| 0x4105e21741030735 |+| 0x40fed93bee42e795 |+| 0x40f7d0609b85b5c9 |+| 0x40f0c78548cb71d1 |+| 0x40e9bea9f6141bad |+| 0x40e2b5cea35fb35d |+| 0x40dbacf350ae38e1 |+| 0x40d4a417fdffac39 |+| 0x40cd9b3cab540d65 |+| 0x40c6926158ab5c65 |+| 0x40bf898606059939 |+| 0x40b880aab362c3e1 |+| 0x40b177cf60c2dc5d |+| 0x40aa6ef40e25e2ad |+| 0x40a36618bb8bd6d1 |+| 0x409c5d3d68f4b8c9 |+| 0x4095546216608895 |+| 0x408e4b86c3cf4635 |+| 0x408742ab7140f1a9 |+| 0x408039d01eb58af1 |+| 0x407930f4cc2d120d |+| 0x4072281979a786fd |+| 0x406b1f3e2724e9c1 |+| 0x40641662d4a53a59 |+| 0x405d0d87822878c5 |+| 0x405604ac2faea505 |+| 0x404efbd0dd37bf19 |+| 0x4047f2f58ac3c701 |+| done
private theorem cost_9_1 : Band 8 48 9 1 :=
  0x5525a3ff41180d67 |+| 0x551e9af64a994b4a |+| 0x59afff973e8c4433 |+| 0x5e41643832822af0 |+| 0x62d2c8d9267aff81 |+| 0x67642d7a1a76c1e6 |+| 0x6bf5921b0e75721f |+| 0x7086f6bc0277102c |+| 0x75185b5cf67b9c0d |+| 0x79a9bffdea8315c2 |+| 0x7e3b249ede8d7d4b |+| 0x82cc893fd29ad2a8 |+| 0x875dede0c6ab15d9 |+| 0x8bef5281babe46de |+| 0x9080b722aed465b7 |+| 0x95121bc3a2ed7264 |+| 0x99a3806497096ce5 |+| 0x9e34e5058b28553a |+| 0xa2c649a67f4a2b63 |+| 0xa757ae47736eef60 |+| 0xabe912e86796a131 |+| 0xb07a77895bc140d6 |+| 0xb50bdc2a4feece4f |+| 0xb99d40cb441f499c |+| 0xbe2ea56c3852b2bd |+| 0xc2c00a0d2c8909b2 |+| 0xc7516eae20c24e7b |+| 0xcbe2d34f14fe8118 |+| 0xd07437f0093da189 |+| 0xd5059c90fd7fafce |+| 0xd9970131f1c4abe7 |+| 0xde2865d2e60c95d4 |+| 0xe2b9ca73da576d95 |+| 0xe74b2f14cea5332a |+| 0xebdc93b5c2f5e693 |+| 0xf06df856b74987d0 |+| 0xf4ff5cf7aba016e1 |+| 0xf990c1989ff993c6 |+| 0xfe2226399455fe7f |+| 0x102b38ada88b5570c |+| done
private theorem cost_9_2 : Band 7 48 9 2 :=
  0x6c7e9cd71664c386 |+| 0x6c7793f93a3079af |+| 0x6c708b1b5dfda6c2 |+| 0x766531d94f7794bb |+| 0x8059d897410027d8 |+| 0x8a4e7f5532976019 |+| 0x94432613243d3d7e |+| 0x9e37ccd115f1c007 |+| 0xa82c738f07b4e7b4 |+| 0xb2211a4cf986b485 |+| 0xbc15c10aeb67267a |+| 0xc60a67c8dd563d93 |+| 0xcfff0e86cf53f9d0 |+| 0xd9f3b544c1605b31 |+| 0xe3e85c02b37b61b6 |+| 0xeddd02c0a5a50d5f |+| 0xf7d1a97e97dd5e2c |+| 0x101c6503c8a24541d |+| 0x10bbaf6fa7c79ef32 |+| 0x115af9db86ede2f6b |+| 0x11fa44476615114c8 |+| 0x12998eb3453d29f49 |+| 0x1338d91f24662ceee |+| 0x13d8238b03901a3b7 |+| 0x14776df6e2baf1da4 |+| 0x1516b862c1e6b3cb5 |+| 0x15b602cea113600ea |+| 0x16554d3a8040f6a43 |+| 0x16f497a65f6f778c0 |+| 0x1793e2123e9ee2c61 |+| 0x18332c7e1dcf38526 |+| 0x18d276e9fd007830f |+| 0x1971c155dc32a261c |+| 0x1a110bc1bb65b6e4d |+| 0x1ab0562d9a99b5ba2 |+| 0x1b4fa09979ce9ee1b |+| 0x1beeeb055904725b8 |+| 0x1c8e3571383b30279 |+| 0x1d2d7fdd1772d845e |+| 0x1dccca48f6ab6ab67 |+| 0x1e6c14b4d5e4e7794 |+| done
private theorem cost_9_3 : Band 6 48 9 3 :=
  0x7b9a29a51b930822 |+| 0x7b9320f259a93691 |+| 0x7b8c183f97c0dbea |+| 0x7b850f8cd5d9f82d |+| 0x88f62e3fe01c304c |+| 0x96674cf2ea847c2f |+| 0xa3d86ba5f512dbd6 |+| 0xb1498a58ffc74f41 |+| 0xbebaa90c0aa1d670 |+| 0xcc2bc7bf15a27163 |+| 0xd99ce67220c9201a |+| 0xe70e05252c15e295 |+| 0xf47f23d83788b8d4 |+| 0x101f0428b4321a2d7 |+| 0x10f61613e4ee0a09e |+| 0x11cd27ff15ac5b229 |+| 0x12a439ea466d0d778 |+| 0x137b4bd577302108b |+| 0x14525dc0a7f595d62 |+| 0x15296fabd8bd6bdfd |+| 0x160081970987a325c |+| 0x16d793823a543ba7f |+| 0x17aea56d6b2335666 |+| 0x1885b7589bf490611 |+| 0x195cc943ccc84c980 |+| 0x1a33db2efd9e6a0b3 |+| 0x1b0aed1a2e76e8baa |+| 0x1be1ff055f51c8a65 |+| 0x1cb910f0902f09ce4 |+| 0x1d9022dbc10eac327 |+| 0x1e6734c6f1f0afd2e |+| 0x1f3e46b222d514af9 |+| 0x2015589d53bbdac88 |+| 0x20ec6a8884a5021db |+| 0x21c37c73b5908aaf2 |+| 0x229a8e5ee67e747cd |+| 0x2371a04a176ebf86c |+| 0x2448b23548616bccf |+| 0x251fc4207956794f6 |+| 0x25f6d60baa4de80e1 |+| 0x26cde7f6db47b8090 |+| 0x27a4f9e20c43e9403 |+| done
private theorem cost_9_4 : Band 5 48 9 4 :=
  0x827845ce514d50a2 |+| 0x82713d46a9adf757 |+| 0x826a34bf021014f6 |+| 0x82632c375a73a97f |+| 0x825c23afb2d8b4f2 |+| 0x9162ef28409b209b |+| 0xa069baa0cea6c5f8 |+| 0xaf7086195cfba509 |+| 0xbe775191eb99bdce |+| 0xcd7e1d0a7a811047 |+| 0xdc84e88309b19c74 |+| 0xeb8bb3fb992b6255 |+| 0xfa927f7428ee61ea |+| 0x109994aecb8fa9b33 |+| 0x118a0166549500e30 |+| 0x127a6e1ddd9eebae1 |+| 0x136adad566ad6a146 |+| 0x145b478cefc07c15f |+| 0x154bb44478d821b2c |+| 0x163c20fc01f45aead |+| 0x172c8db38b1527be2 |+| 0x181cfa6b143a882cb |+| 0x190d67229d647c368 |+| 0x19fdd3da269303db9 |+| 0x1aee4091afc61f1be |+| 0x1bdead4938fdcdf77 |+| 0x1ccf1a00c23a106e4 |+| 0x1dbf86b84b7ae6805 |+| 0x1eaff36fd4c0502da |+| 0x1fa060275e0a4d763 |+| 0x2090ccdee758de5a0 |+| 0x2181399670ac02d91 |+| 0x2271a64dfa03baf36 |+| 0x23621305836006a8f |+| 0x24527fbd0cc0e5f9c |+| 0x2542ec74962658e5d |+| 0x2633592c1f905f6d2 |+| 0x2723c5e3a8fef98fb |+| 0x2814329b3272274d8 |+| 0x29049f52bbe9e8a69 |+| 0x29f50c0a45663d9ae |+| 0x2ae578c1cee7262a7 |+| 0x2bd5e579586ca2554 |+| done
private theorem cost_10_0 : Band 10 45 10 0 :=
  0x4127ead6c097aef5 |+| 0x4120e3f6850a7185 |+| 0x4119dd16498021e9 |+| 0x4112d6360df8c021 |+| 0x410bcf55d2744c2d |+| 0x4104c87596f2c60d |+| 0x40fdc1955b742dc1 |+| 0x40f6bab51ff88349 |+| 0x40efb3d4e47fc6a5 |+| 0x40e8acf4a909f7d5 |+| 0x40e1a6146d9716d9 |+| 0x40da9f34322723b1 |+| 0x40d39853f6ba1e5d |+| 0x40cc9173bb5006dd |+| 0x40c58a937fe8dd31 |+| 0x40be83b34484a159 |+| 0x40b77cd309235355 |+| 0x40b075f2cdc4f325 |+| 0x40a96f12926980c9 |+| 0x40a268325710fc41 |+| 0x409b61521bbb658d |+| 0x40945a71e068bcad |+| 0x408d5391a51901a1 |+| 0x40864cb169cc3469 |+| 0x407f45d12e825505 |+| 0x40783ef0f33b6375 |+| 0x40713810b7f75fb9 |+| 0x406a31307cb649d1 |+| 0x40632a50417821bd |+| 0x405c2370063ce77d |+| 0x40551c8fcb049b11 |+| 0x404e15af8fcf3c79 |+| 0x40470ecf549ccbb5 |+| 0x404007ef196d48c5 |+| 0x4039010ede40b3a9 |+| done
private theorem cost_10_1 : Band 9 45 10 1 :=
  0x5a56de56c081b2a2 |+| 0x5a4fd713a2b5522f |+| 0x5f8381897a75eea4 |+| 0x64b72bff523978ed |+| 0x69ead67529fff10a |+| 0x6f1e80eb01c956fb |+| 0x74522b60d995aac0 |+| 0x7985d5d6b164ec59 |+| 0x7eb9804c89371bc6 |+| 0x83ed2ac2610c3907 |+| 0x8920d53838e4441c |+| 0x8e547fae10bf3d05 |+| 0x93882a23e89d23c2 |+| 0x98bbd499c07df853 |+| 0x9def7f0f9861bab8 |+| 0xa323298570486af1 |+| 0xa856d3fb483208fe |+| 0xad8a7e71201e94df |+| 0xb2be28e6f80e0e94 |+| 0xb7f1d35cd000761d |+| 0xbd257dd2a7f5cb7a |+| 0xc25928487fee0eab |+| 0xc78cd2be57e93fb0 |+| 0xccc07d342fe75e89 |+| 0xd1f427aa07e86b36 |+| 0xd727d21fdfec65b7 |+| 0xdc5b7c95b7f34e0c |+| 0xe18f270b8ffd2435 |+| 0xe6c2d1816809e832 |+| 0xebf67bf740199a03 |+| 0xf12a266d182c39a8 |+| 0xf65dd0e2f041c721 |+| 0xfb917b58c85a426e |+| 0x100c525cea075ab8f |+| 0x105f8d04478940284 |+| 0x10b2c7aba50b5474d |+| done
private theorem cost_10_2 : Band 8 45 10 2 :=
  0x78f9de9e2bfb620b |+| 0x78f2d786287979de |+| 0x78ebd06e24f9089b |+| 0x847622fe30505740 |+| 0x9000758e3bb64b09 |+| 0x9b8ac81e472ae3f6 |+| 0xa7151aae52ae2207 |+| 0xb29f6d3e5e40053c |+| 0xbe29bfce69e08d95 |+| 0xc9b4125e758fbb12 |+| 0xd53e64ee814d8db3 |+| 0xe0c8b77e8d1a0578 |+| 0xec530a0e98f52261 |+| 0xf7dd5c9ea4dee46e |+| 0x10367af2eb0d74b9f |+| 0x10ef201bebcde57f4 |+| 0x11a7c544ec8f4096d |+| 0x12606a6ded518600a |+| 0x13190f96ee14b5bcb |+| 0x13d1b4bfeed8cfcb0 |+| 0x148a59e8ef9dd42b9 |+| 0x1542ff11f063c2de6 |+| 0x15fba43af12a9be37 |+| 0x16b44963f1f25f3ac |+| 0x176cee8cf2bb0ce45 |+| 0x182593b5f384a4e02 |+| 0x18de38def44f272e3 |+| 0x1996de07f51a93ce8 |+| 0x1a4f8330f5e6eac11 |+| 0x1b082859f6b42c05e |+| 0x1bc0cd82f782579cf |+| 0x1c7972abf8516d864 |+| 0x1d3217d4f9216dc1d |+| 0x1deabcfdf9f2584fa |+| 0x1ea36226fac42d2fb |+| 0x1f5c074ffb96ec620 |+| 0x2014ac78fc6a95e69 |+| done
private theorem cost_10_3 : Band 7 45 10 3 :=
  0x8e6c0f5d822475df |+| 0x8e65087098ed05f8 |+| 0x8e5e0183afb70cfb |+| 0x8e56fa96c6828ae8 |+| 0x9e512b6a43582c63 |+| 0xae4b5c3dc053e1a2 |+| 0xbe458d113d75aaa5 |+| 0xce3fbde4babd876c |+| 0xde39eeb8382b77f7 |+| 0xee341f8bb5bf7c46 |+| 0xfe2e505f33799459 |+| 0x10e288132b159c030 |+| 0x11e22b2062f5fffcb |+| 0x12e1ce2d9ad8c532a |+| 0x13e1713ad2bdeba4d |+| 0x14e114480aa573534 |+| 0x15e0b755428f5c3df |+| 0x16e05a627a7ba664e |+| 0x17dffd6fb26a51c81 |+| 0x18dfa07cea5b5e678 |+| 0x19df438a224ecc433 |+| 0x1adee6975a449b5b2 |+| 0x1bde89a4923ccbaf5 |+| 0x1cde2cb1ca375d3fc |+| 0x1dddcfbf0234500c7 |+| 0x1edd72cc3a33a4156 |+| 0x1fdd15d97235595a9 |+| 0x20dcb8e6aa396fdc0 |+| 0x21dc5bf3e23fe799b |+| 0x22dbff011a48c093a |+| 0x23dba20e5253fac9d |+| 0x24db451b8a61963c4 |+| 0x25dae828c27192eaf |+| 0x26da8b35fa83f0d5e |+| 0x27da2e433298affd1 |+| 0x28d9d1506aafd0608 |+| 0x29d9745da2c952003 |+| 0x2ad9176adae534dc2 |+| done
private theorem cost_10_4 : Band 6 45 10 4 :=
  0x9aad6b75eb5928bb |+| 0x9aa664b41c6c311a |+| 0x9a9f5df24d80b063 |+| 0x9a9857307e96a696 |+| 0x9a91506eafae13b3 |+| 0xad1494a72b603cf8 |+| 0xbf97d8dfa75b9ff1 |+| 0xd21b1d1823a03c9e |+| 0xe49e6150a02e12ff |+| 0xf721a5891d052314 |+| 0x109a4e9c19a256cdd |+| 0x11c282dfa178ef05a |+| 0x12eab72329541ad8b |+| 0x1412eb66b133da470 |+| 0x153b1faa39182d509 |+| 0x166353edc10113f56 |+| 0x178b883148ee8e357 |+| 0x18b3bc74d0e09c10c |+| 0x19dbf0b858d73d875 |+| 0x1b0424fbe0d272992 |+| 0x1c2c593f68d23b463 |+| 0x1d548d82f0d6978e8 |+| 0x1e7cc1c678df87721 |+| 0x1fa4f60a00ed0af0e |+| 0x20cd2a4d88ff220af |+| 0x21f55e911115ccc04 |+| 0x231d92d499310b10d |+| 0x2445c7182150dcfca |+| 0x256dfb5ba9754283b |+| 0x26962f9f319e3ba60 |+| 0x27be63e2b9cbc8639 |+| 0x28e6982641fde8bc6 |+| 0x2a0ecc69ca349cb07 |+| 0x2b3700ad526fe43fc |+| 0x2c5f34f0daafbf6a5 |+| 0x2d87693462f42e302 |+| 0x2eaf9d77eb3d30913 |+| 0x2fd7d1bb738ac68d8 |+| 0x310005fefbdcf0251 |+| done
private theorem cost_10_5 : Band 5 45 10 5 :=
  0x9dd748ca4f7b4573 |+| 0x9dd042339ad8c618 |+| 0x9dc93b9ce637bda7 |+| 0x9dc2350631982c20 |+| 0x9dbb2e6f7cfa1183 |+| 0x9db427d8c85d6dd0 |+| 0xb0dec5c531e3287b |+| 0xc40963b19be0fa1a |+| 0xd734019e0656e2ad |+| 0xea5e9f8a7144e234 |+| 0xfd893d76dcaaf8af |+| 0x110b3db634889261e |+| 0x123de794fb4df6a81 |+| 0x13709173c21adc5d8 |+| 0x14a33b5288ef43823 |+| 0x15d5e5314fcb2c162 |+| 0x17088f1016ae96195 |+| 0x183b38eedd99818bc |+| 0x196de2cda48bee6d7 |+| 0x1aa08cac6b85dcbe6 |+| 0x1bd3368b32874c7e9 |+| 0x1d05e069f9903dae0 |+| 0x1e388a48c0a0b04cb |+| 0x1f6b342787b8a45aa |+| 0x209dde064ed819d7d |+| 0x21d087e515ff10c44 |+| 0x230331c3dd2d891ff |+| 0x2435dba2a46382eae |+| 0x256885816ba0fe251 |+| 0x269b2f6032e5face8 |+| 0x27cdd93efa3278e73 |+| 0x2900831dc186786f2 |+| 0x2a332cfc88e1f9665 |+| 0x2b65d6db5044fbccc |+| 0x2c9880ba17af7fa27 |+| 0x2dcb2a98df2184e76 |+| 0x2efdd477a69b0b9b9 |+| 0x30307e566e1c13bf0 |+| 0x3163283535a49d51b |+| 0x3295d213fd34a853a |+| done
private theorem cost_11_0 : Band 11 42 11 0 :=
  0x41003c12ab38eec1 |+| 0x40f936d75266ed3d |+| 0x40f2319bf997d98d |+| 0x40eb2c60a0cbb3b1 |+| 0x40e4272548027ba9 |+| 0x40dd21e9ef3c3175 |+| 0x40d61cae9678d515 |+| 0x40cf17733db86689 |+| 0x40c81237e4fae5d1 |+| 0x40c10cfc8c4052ed |+| 0x40ba07c13388addd |+| 0x40b30285dad3f6a1 |+| 0x40abfd4a82222d39 |+| 0x40a4f80f297351a5 |+| 0x409df2d3d0c763e5 |+| 0x4096ed98781e63f9 |+| 0x408fe85d1f7851e1 |+| 0x4088e321c6d52d9d |+| 0x4081dde66e34f72d |+| 0x407ad8ab1597ae91 |+| 0x4073d36fbcfd53c9 |+| 0x406cce346465e6d5 |+| 0x4065c8f90bd167b5 |+| 0x405ec3bdb33fd669 |+| 0x4057be825ab132f1 |+| 0x4050b94702257d4d |+| 0x4049b40ba99cb57d |+| 0x4042aed05116db81 |+| 0x403ba994f893ef59 |+| 0x4034a459a013f105 |+| 0x402d9f1e4796e085 |+| done
private theorem cost_11_1 : Band 10 42 11 1 :=
  0x602a8ff932c2eb81 |+| 0x60238a50d35cfd88 |+| 0x65f97a70749f4e59 |+| 0x6bcf6a9015e48cfe |+| 0x71a55aafb72cb977 |+| 0x777b4acf5877d3c4 |+| 0x7d513aeef9c5dbe5 |+| 0x83272b0e9b16d1da |+| 0x88fd1b2e3c6ab5a3 |+| 0x8ed30b4dddc18740 |+| 0x94a8fb6d7f1b46b1 |+| 0x9a7eeb8d2077f3f6 |+| 0xa054dbacc1d78f0f |+| 0xa62acbcc633a17fc |+| 0xac00bbec049f8ebd |+| 0xb1d6ac0ba607f352 |+| 0xb7ac9c2b477345bb |+| 0xbd828c4ae8e185f8 |+| 0xc3587c6a8a52b409 |+| 0xc92e6c8a2bc6cfee |+| 0xcf045ca9cd3dd9a7 |+| 0xd4da4cc96eb7d134 |+| 0xdab03ce91034b695 |+| 0xe0862d08b1b489ca |+| 0xe65c1d2853374ad3 |+| 0xec320d47f4bcf9b0 |+| 0xf207fd6796459661 |+| 0xf7dded8737d120e6 |+| 0xfdb3dda6d95f993f |+| 0x10389cdc67af0ff6c |+| 0x1095fbde61c85536d |+| 0x10f35ae05be1c9542 |+| done
private theorem cost_11_2 : Band 9 42 11 2 :=
  0x870b07673b82c12c |+| 0x870401e9f6674b79 |+| 0x86fcfc6cb14d4cb0 |+| 0x941cfaa3bc360cd1 |+| 0xa13cf8dac72d7216 |+| 0xae5cf711d2337c7f |+| 0xbb7cf548dd482c0c |+| 0xc89cf37fe86b80bd |+| 0xd5bcf1b6f39d7a92 |+| 0xe2dcefedfede198b |+| 0xeffcee250a2d5da8 |+| 0xfd1cec5c158b46e9 |+| 0x10a3cea9320f7d54e |+| 0x1175ce8ca2c7308d7 |+| 0x1247ce70137fce184 |+| 0x1319ce53843955f55 |+| 0x13ebce36f4f3c824a |+| 0x14bdce1a65af24a63 |+| 0x158fcdfdd66b6b7a0 |+| 0x1661cde147289ca01 |+| 0x1733cdc4b7e6b8186 |+| 0x1805cda828a5bde2f |+| 0x18d7cd8b9965adffc |+| 0x19a9cd6f0a26886ed |+| 0x1a7bcd527ae84d302 |+| 0x1b4dcd35ebaafc43b |+| 0x1c1fcd195c6e95a98 |+| 0x1cf1ccfccd3319619 |+| 0x1dc3cce03df8876be |+| 0x1e95ccc3aebedfc87 |+| 0x1f67cca71f8622774 |+| 0x2039cc8a904e4f785 |+| 0x210bcc6e011766cba |+| done
private theorem cost_11_3 : Band 8 42 11 3 :=
  0xa3c74c200c661cc0 |+| 0xa3c046cde1951f53 |+| 0xa3b9417bb6c598d0 |+| 0xa3b23c298bf78937 |+| 0xb6357ef26114a4de |+| 0xc8b8c1bb3657d449 |+| 0xdb3c04840bc11778 |+| 0xedbf474ce1506e6b |+| 0x100428a15b705d922 |+| 0x112c5ccde8ce1579d |+| 0x125490fa762e2e9dc |+| 0x137cc5270390a8fdf |+| 0x14a4f95390f5849a6 |+| 0x15cd2d801e5cc1731 |+| 0x16f561acabc65f880 |+| 0x181d95d939325ed93 |+| 0x1945ca05c6a0bf66a |+| 0x1a6dfe32541181305 |+| 0x1b96325ee184a4364 |+| 0x1cbe668b6efa28787 |+| 0x1de69ab7fc720df6e |+| 0x1f0ecee489ec54b19 |+| 0x203703111768fca88 |+| 0x215f373da4e805dbb |+| 0x22876b6a3269704b2 |+| 0x23af9f96bfed3bf6d |+| 0x24d7d3c34d7368dec |+| 0x260007efdafbf702f |+| 0x27283c1c6886e6636 |+| 0x28507048f61437001 |+| 0x2978a47583a3e8d90 |+| 0x2aa0d8a21135fbee3 |+| 0x2bc90cce9eca703fa |+| 0x2cf140fb2c6145cd5 |+| done
private theorem cost_11_4 : Band 7 42 11 4 :=
  0xb65f5880f57afe10 |+| 0xb6585359e4f478e9 |+| 0xb6514e32d46f6aac |+| 0xb64a490bc3ebd359 |+| 0xb64343e4b369b2f0 |+| 0xcc4300b202bfaaa1 |+| 0xe242bd7f525edc06 |+| 0xf8427a4ca247471f |+| 0x10e423719f278ebec |+| 0x12441f3e742f3ca6d |+| 0x13a41b0b493b7e2a2 |+| 0x150416d81e4c5348b |+| 0x166412a4f361bc028 |+| 0x17c40e71c87bb8579 |+| 0x19240a3e9d9a4847e |+| 0x1a84060b72bd6bd37 |+| 0x1be401d847e522fa4 |+| 0x1d43fda51d116dbc5 |+| 0x1ea3f971f2424c19a |+| 0x2003f53ec777be123 |+| 0x2163f10b9cb1c3a60 |+| 0x22c3ecd871f05cd51 |+| 0x2423e8a54733899f6 |+| 0x2583e4721c7b4a04f |+| 0x26e3e03ef1c79e05c |+| 0x2843dc0bc71885a1d |+| 0x29a3d7d89c6e00d92 |+| 0x2b03d3a571c80fabb |+| 0x2c63cf724726b2198 |+| 0x2dc3cb3f1c89e8229 |+| 0x2f23c70bf1f1b1c6e |+| 0x3083c2d8c75e0f067 |+| 0x31e3bea59cceffe14 |+| 0x3343ba72724484575 |+| 0x34a3b63f47be9c68a |+| done
private theorem cost_11_5 : Band 6 42 11 5 :=
  0xbed3274f3b4708b8 |+| 0xbecc2253450afbd7 |+| 0xbec51d574ed065e0 |+| 0xbebe185b589746d3 |+| 0xbeb7135f625f9eb0 |+| 0xbeb00e636c296d77 |+| 0xd64579b47ddb71fe |+| 0xeddae50590058d79 |+| 0x105705056a2a7bfe8 |+| 0x11d05bba7b5c2094b |+| 0x1349b26f8c95469a2 |+| 0x14c309249dd5ee0ed |+| 0x163c5fd9af1e16f2c |+| 0x17b5b68ec06dc145f |+| 0x192f0d43d1c4ed086 |+| 0x1aa863f8e3239a3a1 |+| 0x1c21baadf489c8db0 |+| 0x1d9b116305f778eb3 |+| 0x1f146818176caa6aa |+| 0x208dbecd28e95d595 |+| 0x220715823a6d91b74 |+| 0x23806c374bf947847 |+| 0x24f9c2ec5d8c7ec0e |+| 0x267319a16f27376c9 |+| 0x27ec705680c971878 |+| 0x2965c70b92732d11b |+| 0x2adf1dc0a4246a0b2 |+| 0x2c587475b5dd2873d |+| 0x2dd1cb2ac79d684bc |+| 0x2f4b21dfd9652992f |+| 0x30c47894eb346c496 |+| 0x323dcf49fd0b306f1 |+| 0x33b725ff0ee976040 |+| 0x35307cb420cf3d083 |+| 0x36a9d36932bc857ba |+| 0x38232a1e44b14f5e5 |+| done
private theorem cost_12_0 : Band 12 37 12 0 :=
  0x40d4f0bf66e2b009 |+| 0x40cded7f2563c8d1 |+| 0x40c6ea3ee3e7cf6d |+| 0x40bfe6fea26ec3dd |+| 0x40b8e3be60f8a621 |+| 0x40b1e07e1f857639 |+| 0x40aadd3dde153425 |+| 0x40a3d9fd9ca7dfe5 |+| 0x409cd6bd5b3d7979 |+| 0x4095d37d19d600e1 |+| 0x408ed03cd871761d |+| 0x4087ccfc970fd92d |+| 0x4080c9bc55b12a11 |+| 0x4079c67c145568c9 |+| 0x4072c33bd2fc9555 |+| 0x406bbffb91a6afb5 |+| 0x4064bcbb5053b7e9 |+| 0x405db97b0f03adf1 |+| 0x4056b63acdb691cd |+| 0x404fb2fa8c6c637d |+| 0x4048afba4b252301 |+| 0x4041ac7a09e0d059 |+| 0x403aa939c89f6b85 |+| 0x4033a5f98760f485 |+| 0x402ca2b946256b59 |+| done
private theorem cost_12_1 : Band 11 37 12 1 :=
  0x669ce8bb283b3fec |+| 0x6695e503bbd3a2cd |+| 0x6d0e1b235b2f865a |+| 0x73865142fa8e57bb |+| 0x79fe876299f016f0 |+| 0x8076bd823954c3f9 |+| 0x86eef3a1d8bc5ed6 |+| 0x8d6729c17826e787 |+| 0x93df5fe117945e0c |+| 0x9a579600b704c265 |+| 0xa0cfcc2056781492 |+| 0xa748023ff5ee5493 |+| 0xadc0385f95678268 |+| 0xb4386e7f34e39e11 |+| 0xbab0a49ed462a78e |+| 0xc128dabe73e49edf |+| 0xc7a110de13698404 |+| 0xce1946fdb2f156fd |+| 0xd4917d1d527c17ca |+| 0xdb09b33cf209c66b |+| 0xe181e95c919a62e0 |+| 0xe7fa1f7c312ded29 |+| 0xee72559bd0c46546 |+| 0xf4ea8bbb705dcb37 |+| 0xfb62c1db0ffa1efc |+| 0x101daf7faaf996095 |+| done
private theorem cost_12_2 : Band 10 37 12 2 :=
  0x96b1af1309ca6a6d |+| 0x96aaab5b9d615664 |+| 0x96a3a7a430f9b945 |+| 0xa55951ad55bfda12 |+| 0xb40efbb67a94a003 |+| 0xc2c4a5bf9f780b18 |+| 0xd17a4fc8c46a1b51 |+| 0xe02ff9d1e96ad0ae |+| 0xeee5a3db0e7a2b2f |+| 0xfd9b4de433982ad4 |+| 0x10c50f7ed58c4cf9d |+| 0x11b06a1f67e00198a |+| 0x129bc4bffa34a089b |+| 0x13871f608c8a29cd0 |+| 0x14727a011ee09d629 |+| 0x155dd4a1b137fb4a6 |+| 0x16492f42439043847 |+| 0x173489e2d5e97610c |+| 0x181fe483684392ef5 |+| 0x190b3f23fa9e9a202 |+| 0x19f699c48cfa8ba33 |+| 0x1ae1f4651f5767788 |+| 0x1bcd4f05b1b52da01 |+| 0x1cb8a9a64413de19e |+| 0x1da40446d67378e5f |+| 0x1e8f5ee768d3fe044 |+| 0x1f7ab987fb356d74d |+| done
private theorem cost_12_3 : Band 9 37 12 3 :=
  0xbbab6459dd14a699 |+| 0xbba460cd8af60ad6 |+| 0xbb9d5d4138d8e5fd |+| 0xbb9659b4e6bd380e |+| 0xd0a2ae9e2e6dbd11 |+| 0xe5af0387764455d8 |+| 0xfabb5870be410263 |+| 0x10fc7ad5a0663c2b2 |+| 0x124d402434eac96c5 |+| 0x139e0572c971b7e9c |+| 0x14eecac15dfb07a37 |+| 0x163f900ff286b8996 |+| 0x1790555e8714cacb9 |+| 0x18e11aad1ba53e3a0 |+| 0x1a31dffbb03812e4b |+| 0x1b82a54a44cd48cba |+| 0x1cd36a98d964dfeed |+| 0x1e242fe76dfed84e4 |+| 0x1f74f536029b31e9f |+| 0x20c5ba849739ecc1e |+| 0x22167fd32bdb08d61 |+| 0x23674521c07e86268 |+| 0x24b80a70552464b33 |+| 0x2608cfbee9cca47c2 |+| 0x2759950d7e7745815 |+| 0x28aa5a5c132447c2c |+| 0x29fb1faaa7d3ab407 |+| 0x2b4be4f93c856ffa6 |+| done
private theorem cost_12_4 : Band 8 37 12 4 :=
  0xd58d7de8f05c9ac5 |+| 0xd5867a87b8887748 |+| 0xd57f772680b5cab5 |+| 0xd57873c548e4950c |+| 0xd57170641114d64d |+| 0xeeeda5f14e5a8b9a |+| 0x10869db7e8be97a9b |+| 0x121e6110bc9c1a350 |+| 0x13b62469907e305b9 |+| 0x154de7c26464da1d6 |+| 0x16e5ab1b3850177a7 |+| 0x187d6e740c3fe872c |+| 0x1a1531cce0344d065 |+| 0x1bacf525b42d45352 |+| 0x1d44b87e882ad0ff3 |+| 0x1edc7bd75c2cf0648 |+| 0x20743f303033a3651 |+| 0x220c0289043eea00e |+| 0x23a3c5e1d84ec437f |+| 0x253b893aac63320a4 |+| 0x26d34c93807c3377d |+| 0x286b0fec5499c880a |+| 0x2a02d34528bbf124b |+| 0x2b9a969dfce2ad640 |+| 0x2d3259f6d10dfd3e9 |+| 0x2eca1d4fa53de0b46 |+| 0x3061e0a8797257c57 |+| 0x31f9a4014dab6271c |+| 0x3391675a21e900b95 |+| done
private theorem cost_12_5 : Band 7 37 12 5 :=
  0xe457f60bd42e7935 |+| 0xe450f2d5b6a4cdfe |+| 0xe449ef9f991c99b1 |+| 0xe442ec697b95dc4e |+| 0xe43be9335e1095d5 |+| 0xe434e5fd408cc646 |+| 0x1003a30fede312839 |+| 0x11c3f7c007c4da120 |+| 0x13844c7021ae230fb |+| 0x1544a1203b9eed7ca |+| 0x1704f5d055973958d |+| 0x18c54a806f9706a44 |+| 0x1a859f30899e555ef |+| 0x1c45f3e0a3ad2588e |+| 0x1e064890bdc377221 |+| 0x1fc69d40d7e14a2a8 |+| 0x2186f1f0f2069ea23 |+| 0x234746a10c3374892 |+| 0x25079b512667cbdf5 |+| 0x26c7f00140a3a4a4c |+| 0x288844b15ae6fed97 |+| 0x2a4899617531da7d6 |+| 0x2c08ee118f8437909 |+| 0x2dc942c1a9de16130 |+| 0x2f899771c43f7604b |+| 0x3149ec21dea85765a |+| 0x330a40d1f918ba35d |+| 0x34ca958213909e754 |+| 0x368aea322e100423f |+| 0x384b3ee24896eb41e |+| done
private theorem cost_12_6 : Band 6 37 12 6 :=
  0xe82933d2d204e165 |+| 0xe82230c7cec5ae74 |+| 0xe81b2dbccb87f26d |+| 0xe8142ab1c84bad50 |+| 0xe80d27a6c510df1d |+| 0xe806249bc1d787d4 |+| 0xe7ff2190be9fa775 |+| 0x104abc80489050712 |+| 0x121586e78541d1233 |+| 0x13e0514ec1fe7c8d8 |+| 0x15ab1bb5fec652b01 |+| 0x1775e61d3b99538ae |+| 0x1940b08478777f1df |+| 0x1b0b7aebb560d5694 |+| 0x1cd64552f255566cd |+| 0x1ea10fba2f550228a |+| 0x206bda216c5fd89cb |+| 0x2236a488a975d9c90 |+| 0x24016eefe69705ad9 |+| 0x25cc395723c35c4a6 |+| 0x279703be60fadd9f7 |+| 0x2961ce259e3d89acc |+| 0x2b2c988cdb8b60725 |+| 0x2cf762f418e461f02 |+| 0x2ec22d5b56488e263 |+| 0x308cf7c293b7e5148 |+| 0x3257c229d13266bb1 |+| 0x34228c910eb81319e |+| 0x35ed56f84c48ea30f |+| 0x37b8215f89e4ec004 |+| 0x3982ebc6c78c1887d |+| done
private theorem cost_13_0 : Band 13 31 13 0 :=
  0x40ad4efee803d785 |+| 0x40a64d6389402c39 |+| 0x409f4bc82a7f6ec1 |+| 0x40984a2ccbc19f1d |+| 0x409148916d06bd4d |+| 0x408a46f60e4ec951 |+| 0x4083455aaf99c329 |+| 0x407c43bf50e7aad5 |+| 0x40754223f2388055 |+| 0x406e4088938c43a9 |+| 0x40673eed34e2f4d1 |+| 0x40603d51d63c93cd |+| 0x40593bb67799209d |+| 0x40523a1b18f89b41 |+| 0x404b387fba5b03b9 |+| 0x404436e45bc05a05 |+| 0x403d3548fd289e25 |+| 0x403633ad9e93d019 |+| done
private theorem cost_13_1 : Band 12 31 13 1 :=
  0x6db52f6afe89515b |+| 0x6dae2d4e508826b6 |+| 0x74c8a917b965be9f |+| 0x7be324e12246445c |+| 0x82fda0aa8b29b7ed |+| 0x8a181c73f4101952 |+| 0x9132983d5cf9688b |+| 0x984d1406c5e5a598 |+| 0x9f678fd02ed4d079 |+| 0xa6820b9997c6e92e |+| 0xad9c876300bbefb7 |+| 0xb4b7032c69b3e414 |+| 0xbbd17ef5d2aec645 |+| 0xc2ebfabf3bac964a |+| 0xca067688a4ad5423 |+| 0xd120f2520db0ffd0 |+| 0xd83b6e1b76b79951 |+| 0xdf55e9e4dfc120a6 |+| 0xe67065ae48cd95cf |+| done
private theorem cost_13_2 : Band 11 31 13 2 :=
  0xa7ee340700f96472 |+| 0xa7e731ea52f6c2e3 |+| 0xa7e02fcda4f5983e |+| 0xb82b857dc94d2a87 |+| 0xc876db2dedb361f4 |+| 0xd8c230de12283e85 |+| 0xe90d868e36abc03a |+| 0xf958dc3e5b3de713 |+| 0x109a431ee7fdeb310 |+| 0x119ef879ea48e2431 |+| 0x12a3add4ec94c3a76 |+| 0x13a8632feee18f5df |+| 0x14ad188af12f4566c |+| 0x15b1cde5f37de5c1d |+| 0x16b68340f5cd706f2 |+| 0x17bb389bf81de56eb |+| 0x18bfedf6fa6f44c08 |+| 0x19c4a351fcc18e649 |+| 0x1ac958acff14c25ae |+| 0x1bce0e080168e0a37 |+| done
private theorem cost_13_3 : Band 10 31 13 3 :=
  0xd618c9e40069f9be |+| 0xd611c7f26cb1d075 |+| 0xd60ac600d8fb1e16 |+| 0xd603c40f4545e2a1 |+| 0xed992aede53de1d0 |+| 0x1052e91cc855bf4c3 |+| 0x11cc3f8ab25a01b7a |+| 0x134595f89c60a55f5 |+| 0x14beec668669aa434 |+| 0x163842d4707510637 |+| 0x17b199425a82d7bfe |+| 0x192aefb0449300589 |+| 0x1aa4461e2ea58a2d8 |+| 0x1c1d9c8c18ba753eb |+| 0x1d96f2fa02d1c18c2 |+| 0x1f104967eceb6f15d |+| 0x20899fd5d7077ddbc |+| 0x2202f643c125edddf |+| 0x237c4cb1ab46bf1c6 |+| 0x24f5a31f9569f1971 |+| 0x266ef98d7f8f854e0 |+| done
private theorem cost_13_4 : Band 9 31 13 4 :=
  0xf83860fa8a4ac4de |+| 0xf8315f3410dd13db |+| 0xf82a5d6d9770d9c2 |+| 0xf8235ba71e061693 |+| 0xf81c59e0a49cca4e |+| 0x115150802b5864e07 |+| 0x1320db624c6b90b74 |+| 0x14f066446d8350295 |+| 0x16bff1268e9fa336a |+| 0x188f7c08afc089df3 |+| 0x1a5f06ead0e604230 |+| 0x1c2e91ccf21012021 |+| 0x1dfe1caf133eb37c6 |+| 0x1fcda7913471e891f |+| 0x219d327355a9b142c |+| 0x236cbd5576e60d8ed |+| 0x253c48379826fd762 |+| 0x270bd319b96c80f8b |+| 0x28db5dfbdab698168 |+| 0x2aaae8ddfc0542cf9 |+| 0x2c7a73c01d588123e |+| 0x2e49fea23eb053137 |+| done
private theorem cost_13_5 : Band 8 31 13 5 :=
  0x10e4cf31c7b2e86be |+| 0x10e45f1811c0b4e01 |+| 0x10e3eefe5bce98c2e |+| 0x10e37ee4a5dc94145 |+| 0x10e30ecaefeaa6d46 |+| 0x10e29eb139f8d1031 |+| 0x12e9f159aaed7e060 |+| 0x14f144021be9ac783 |+| 0x16f896aa8ced5c59a |+| 0x18ffe952fdf88daa5 |+| 0x1b073bfb6f0b406a4 |+| 0x1d0e8ea3e02574997 |+| 0x1f15e14c51472a37e |+| 0x211d33f4c27061459 |+| 0x2324869d33a119c28 |+| 0x252bd945a4d953aeb |+| 0x27332bee16190f0a2 |+| 0x293a7e9687604bd4d |+| 0x2b41d13ef8af0a0ec |+| 0x2d4923e76a0549b7f |+| 0x2f50768fdb630ad06 |+| 0x3157c9384cc84d581 |+| 0x335f1be0be35114f0 |+| done
private theorem cost_13_6 : Band 7 31 13 6 :=
  0x118567a1bafb99342 |+| 0x1184f78ab6ae0d2cb |+| 0x11848773b2609893e |+| 0x1184175cae133b69b |+| 0x1183a745a9c5f5ae2 |+| 0x1183372ea578c7613 |+| 0x1182c717a12bb082e |+| 0x13a374c9445f59d07 |+| 0x15c4227ae79e2dd64 |+| 0x17e4d02c8ae82c945 |+| 0x1a057dde2e3d560aa |+| 0x1c262b8fd19daa393 |+| 0x1e46d941750929200 |+| 0x206786f3187fd2bf1 |+| 0x228834a4bc01a7166 |+| 0x24a8e2565f8ea625f |+| 0x26c990080326cfedc |+| 0x28ea3db9a6ca246dd |+| 0x2b0aeb6b4a78a3a62 |+| 0x2d2b991cee324d96b |+| 0x2f4c46ce91f7223f8 |+| 0x316cf48035c721a09 |+| 0x338da231d9a24bb9e |+| 0x35ae4fe37d88a08b7 |+| done
private theorem cost_14_0 : Band 14 24 14 0 :=
  0x408211056ec55edd |+| 0x407b11652754cddd |+| 0x407411c4dfe72ab1 |+| 0x406d1224987c7559 |+| 0x406612845114add5 |+| 0x405f12e409afd425 |+| 0x40581343c24de849 |+| 0x405113a37aeeea41 |+| 0x404a14033392da0d |+| 0x40431462ec39b7ad |+| done
private theorem cost_14_1 : Band 13 24 14 1 :=
  0x756c1d908ca65cb6 |+| 0x75651d64d1a382eb |+| 0x7d21df2e389aad90 |+| 0x84dea0f79f94c609 |+| 0x8c9b62c10691cc56 |+| 0x9458248a6d91c077 |+| 0x9c14e653d494a26c |+| 0xa3d1a81d3b9a7235 |+| 0xab8e69e6a2a32fd2 |+| 0xb34b2bb009aedb43 |+| 0xbb07ed7970bd7488 |+| done
private theorem cost_14_2 : Band 12 24 14 2 :=
  0xbabcc617b16f3723 |+| 0xbab5c5ebf66ae66e |+| 0xbaaec5c03b680ca3 |+| 0xcc8fc76d93e8eec8 |+| 0xde70c91aec787611 |+| 0xf051cac84516a27e |+| 0x10232cc759dc3740f |+| 0x11413ce22f67eeac4 |+| 0x125f4cfd04f49069d |+| 0x137d5d17da821c79a |+| 0x149b6d32b01092dbb |+| 0x15b97d4d859ff3900 |+| done
private theorem cost_14_3 : Band 11 24 14 3 :=
  0xf30f149f3b359fb3 |+| 0xf3081473802fd814 |+| 0xf3011447c52b875f |+| 0xf2fa141c0a28ad94 |+| 0x10d188d1b1cb4161f |+| 0x12737061a2f65926e |+| 0x141557f19423d2281 |+| 0x15b73f818553ac658 |+| 0x175927117685e7df3 |+| 0x18fb0ea167ba84952 |+| 0x1a9cf63158f182875 |+| 0x1c3eddc14a2ae1b5c |+| 0x1de0c5513b66a2207 |+| done
private theorem cost_14_4 : Band 10 24 14 4 :=
  0x11e5f8622e602262f |+| 0x11e5886224546d6d6 |+| 0x11e518621a48cfe67 |+| 0x11e4a862103d49ce2 |+| 0x11e438620631db247 |+| 0x13eb8ad0261f6f39c |+| 0x15f2dd3e461196ea5 |+| 0x17fa2fac660852362 |+| 0x1a01821a8603a11d3 |+| 0x1c08d488a603839f8 |+| 0x1e1026f6c607f9bd1 |+| 0x20177964e6110375e |+| 0x221ecbd3061ea0c9f |+| 0x24261e412630d1b94 |+| done
private theorem cost_14_5 : Band 9 24 14 5 :=
  0x13cb18f7ab0f0fb77 |+| 0x13caa8fa52a802464 |+| 0x13ca38fcfa410c43b |+| 0x13c9c8ffa1da2dafc |+| 0x13c959024973668a7 |+| 0x13c8e904f10cb6d3c |+| 0x161739a86ac089ad7 |+| 0x18658a4be47bddf66 |+| 0x1ab3daef5e3eb3ae9 |+| 0x1d022b92d8090ad60 |+| 0x1f507c3651dae36cb |+| 0x219eccd9cbb43d72a |+| 0x23ed1d7d459518e7d |+| 0x263b6e20bf7d75cc4 |+| 0x2889bec4396d541ff |+| done
private theorem cost_14_6 : Band 8 24 14 6 :=
  0x14e0529fec4ad0217 |+| 0x14dfe2a545886a34a |+| 0x14df72aa9ec61bb67 |+| 0x14df02aff803e4a6e |+| 0x14de92b55141c505f |+| 0x14de22baaa7fbcd3a |+| 0x14ddb2c003bdcc0ff |+| 0x175494e0cbbb29ea4 |+| 0x19cb770193c3b27cd |+| 0x1c4259225bd765c7a |+| 0x1eb93b4323f643cab |+| 0x21301d63ec204c860 |+| 0x23a6ff84b4557ff99 |+| 0x261de1a57c95de256 |+| 0x2894c3c644e167097 |+| 0x2b0ba5e70d381aa5c |+| done
private theorem cost_14_7 : Band 7 24 14 7 :=
  0x1527dcdeccc49ae33 |+| 0x15276ce6d7a6dc7ac |+| 0x1526fceee2893580f |+| 0x15268cf6ed6ba5f5c |+| 0x15261cfef84e2dd93 |+| 0x1525ad070330cd2b4 |+| 0x15253d0f0e1383ebf |+| 0x1524cd1718f6521b4 |+| 0x17a6250ff9da147cf |+| 0x1a277d08dacd6654e |+| 0x1ca8d501bbd047a31 |+| 0x1f2a2cfa9ce2b8678 |+| 0x21ab84f37e04b8a23 |+| 0x242cdcec5f3648532 |+| 0x26ae34e54077677a5 |+| 0x292f8cde21c81617c |+| 0x2bb0e4d70328542b7 |+| done
private theorem cost_15_0 : Band 15 15 15 0 :=
  done
private theorem cost_15_1 : Band 14 15 15 1 :=
  0x7dc8f94dc70146b5 |+| done
private theorem cost_15_2 : Band 13 15 15 2 :=
  0xcf24ac1378ca83f8 |+| 0xcf1dad827c2ca5bd |+| done
private theorem cost_15_3 : Band 12 15 15 3 :=
  0x1128ea2f0f79e9f1c |+| 0x11287a45ffaff49f7 |+| 0x11280a5cefe616bbc |+| done
private theorem cost_15_4 : Band 11 15 15 4 :=
  0x148035f3b0fbca50c |+| 0x147fc60d52d67c82d |+| 0x147f5626f4b146238 |+| 0x147ee640968c2732d |+| done
private theorem cost_15_5 : Band 10 15 15 5 :=
  0x16f86507323c29d64 |+| 0x16f7f52385bb838cb |+| 0x16f7853fd93af4b1c |+| 0x16f7155c2cba7d457 |+| 0x16f6a578803a1d47c |+| done
private theorem cost_15_6 : Band 9 15 15 6 :=
  0x189176f77a861f958 |+| 0x189107167faa20d05 |+| 0x1890973584ce3979c |+| 0x1890275489f26991d |+| 0x188fb7738f16b1188 |+| 0x188f4792943b100dd |+| done
private theorem cost_15_7 : Band 8 15 15 7 :=
  0x194b6b527125dbd14 |+| 0x194afb7427ee84907 |+| 0x194a8b95deb744be4 |+| 0x194a1bb795801c5ab |+| 0x1949abd94c490b65c |+| 0x19493bfb031211df7 |+| 0x1948cc1cb9db2fc7c |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 15) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 66306141537890830461 := by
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
