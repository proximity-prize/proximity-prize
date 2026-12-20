import ProximityPrize.SubmissionLower.KListCompanion7000

open Koala7000.WiderDonor (wider widerShape wideCaps wideGq wideMonotone wideCofactorIndex wideCofactorZero wideCofactor wideCapRow wideRows mem_wideRows wideLayerBound wideLayerCost wideTelescope wideLayer wider_prefix wider_moments)

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option Elab.async false

section Z7000KListTariff
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000

namespace Koala7000.ProfileList

open i4 Finset
open P5_8 (Jn   tariffShape tW)
open P5_8_6 (   emptySum extendSum )
open scoped BigOperators

private theorem excluded {b j n v : ℕ}
    (h : wideGq ⟨b, j, 0⟩ = ∑ i ∈ range n, wideCapRow b j i)
    (hs : (∑ i ∈ range n, wideCapRow b j i) = v)
    (hv : 47981 * v < donorMargin) : (gap A + 2) * wideGq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

private theorem cutoff_0 : (gap A + 2) * wideGq ⟨63, 0, 0⟩ < donorMargin := by
  refine excluded (n := 112) (v := 367342938050) (wideCofactorZero 63) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * wideGq ⟨61, 1, 0⟩ < donorMargin := by
  refine excluded (n := 116) (v := 371402047233) (wideCofactorIndex 61 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * wideGq ⟨60, 2, 0⟩ < donorMargin := by
  refine excluded (n := 118) (v := 369102315804) (wideCofactorIndex 60 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * wideGq ⟨58, 3, 0⟩ < donorMargin := by
  refine excluded (n := 122) (v := 372324899829) (wideCofactorIndex 58 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * wideGq ⟨57, 4, 0⟩ < donorMargin := by
  refine excluded (n := 124) (v := 369058748579) (wideCofactorIndex 57 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * wideGq ⟨55, 5, 0⟩ < donorMargin := by
  refine excluded (n := 129) (v := 371110459928) (wideCofactorIndex 55 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * wideGq ⟨53, 6, 0⟩ < donorMargin := by
  refine excluded (n := 133) (v := 372408630674) (wideCofactorIndex 53 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * wideGq ⟨51, 7, 0⟩ < donorMargin := by
  refine excluded (n := 139) (v := 372779799715) (wideCofactorIndex 51 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * wideGq ⟨49, 8, 0⟩ < donorMargin := by
  refine excluded (n := 144) (v := 372022732905) (wideCofactorIndex 49 8 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_9 : (gap A + 2) * wideGq ⟨47, 9, 0⟩ < donorMargin := by
  refine excluded (n := 151) (v := 369912583295) (wideCofactorIndex 47 9 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_10 : (gap A + 2) * wideGq ⟨44, 10, 0⟩ < donorMargin := by
  refine excluded (n := 161) (v := 371248231285) (wideCofactorIndex 44 10 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_11 : (gap A + 2) * wideGq ⟨41, 11, 0⟩ < donorMargin := by
  refine excluded (n := 173) (v := 369839079852) (wideCofactorIndex 41 11 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_12 : (gap A + 2) * wideGq ⟨36, 12, 0⟩ < donorMargin := by
  refine excluded (n := 190) (v := 373135953125) (wideCofactorIndex 36 12 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_13 : (gap A + 2) * wideGq ⟨31, 13, 0⟩ < donorMargin := by
  refine excluded (n := 175) (v := 371207395108) (wideCofactorIndex 31 13 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_14 : (gap A + 2) * wideGq ⟨24, 14, 0⟩ < donorMargin := by
  refine excluded (n := 163) (v := 371798584656) (wideCofactorIndex 24 14 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_15 : (gap A + 2) * wideGq ⟨16, 15, 0⟩ < donorMargin := by
  refine excluded (n := 152) (v := 371445058366) (wideCofactorIndex 16 15 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_16 : (gap A + 2) * wideGq ⟨8, 16, 0⟩ < donorMargin := by
  refine excluded (n := 142) (v := 368241796780) (wideCofactorIndex 8 16 (by decide)) ?_ (by decide)
  decide +kernel

private def cutoff : ℕ → ℕ
  | 0 => 63
  | 1 => 61
  | 2 => 60
  | 3 => 58
  | 4 => 57
  | 5 => 55
  | 6 => 53
  | 7 => 51
  | 8 => 49
  | 9 => 47
  | 10 => 44
  | 11 => 41
  | 12 => 36
  | 13 => 31
  | 14 => 24
  | _ => 16

private theorem reject {a : Jn}
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * wideGq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A + 2) * wideGq ⟨b, j, 0⟩ < donorMargin) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (wideMonotone hp hB hJ (Nat.zero_le a.C))))

private theorem limits {b j c : ℕ}
    (capacity : 0 < b → donorMargin ≤ (gap A + 2) * wideGq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 15 ∧ b < cutoff j := by
  have hj : j ≤ 15 := by
    by_contra! h
    exact reject (a := ⟨b, j, c⟩) capacity (by decide : 0 < 8)
      (show 8 ≤ b by omega) (show 16 ≤ j by omega) cutoff_16
  have hc : (gap A + 2) * wideGq ⟨cutoff j, j, 0⟩ < donorMargin := by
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
    chartCaps = ⟨55048771, 17169976, 8257317⟩ := by
  have ha : a₀ small = 55048771 := rfl
  have hd : D small = 17169976 := rfl
  have he : e small = 8257317 := by
    have hx : t * (small.C - 1) + k - 2 = 8257317 := rfl
    have hy : D small / 2 = 8584988 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 1058445164776710201 := by decide +kernel

private def fee (r n : ℕ) := 83094 * r + 47979 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (wideCaps.wD a).repair
      ⟨55048771, 17169976, 8257317⟩) (componentCap a) + 1058445164776710201

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 83094 := rfl
  have hgap : gap A = 47979 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 61397862838899546681

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 61397862838899546681)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 63 0 0 :=
  0x1ac1b57dd79b094d |+| 0x1abbbe51d8924a8b |+| 0x1ab5c725d98b029f |+| 0x1aafd00b9aa89140 |+| 0x1aa9d8f15bc90d8d |+| 0x1aa3e1d71cec7786 |+| 0x1a9deabcde12cf2b |+| 0x1a97f3a29f3c147c |+| 0x1a91fc8860684779 |+| 0x1a8c056e21976822 |+| 0x1a860e53e2c97677 |+| 0x1a801739a3fe7278 |+| 0x1a7a201f65365c25 |+| 0x1a7429052671337e |+| 0x1a6e31eae7aef883 |+| 0x1a683ad0a8efab34 |+| 0x1a6243b66a334b91 |+| 0x1a5c4c9c2b79d99a |+| 0x1a565581ecc3554f |+| 0x1a505e67ae0fbeb0 |+| 0x1a4a674d6f5f15bd |+| 0x1a44703330b15a76 |+| 0x1a3e7918f2068cdb |+| 0x1a3881feb35eacec |+| 0x1a328ae474b9baa9 |+| 0x1a2c93ca3617b612 |+| 0x1a269caff7789f27 |+| 0x1a20a595b8dc75e8 |+| 0x1a1aae7b7a433a55 |+| 0x1a14b7613bacec6e |+| 0x1a0ec046fd198c33 |+| 0x1a08c92cbe8919a4 |+| 0x1a02d2127ffb94c1 |+| 0x19fcdaf84170fd8a |+| 0x19f6e3de02e953ff |+| 0x19f0ecc3c4649820 |+| 0x19eaf5a985e2c9ed |+| 0x19e4fe8f4763e966 |+| 0x19df077508e7f68b |+| 0x19d9105aca6ef15c |+| 0x19d319408bf8d9d9 |+| 0x19cd22264d85b002 |+| 0x19c72b0c0f1573d7 |+| 0x19c133f1d0a82558 |+| 0x19bb3cd7923dc485 |+| 0x19b545bd53d6515e |+| 0x19af4ea31571cbe3 |+| 0x19a95788d7103414 |+| 0x19a3606e98b189f1 |+| 0x199d69545a55cd7a |+| 0x1997723a1bfcfeaf |+| 0x19917b1fdda71d90 |+| 0x198b84059f542a1d |+| 0x19858ceb61042456 |+| 0x197f95d122b70c3b |+| 0x19799eb6e46ce1cc |+| 0x1973a79ca625a509 |+| 0x196db08267e155f2 |+| 0x1967b968299ff487 |+| 0x1961c24deb6180c8 |+| 0x195bcb33ad25fab5 |+| 0x1955d4196eed624e |+| 0x194fdcff30b7b793 |+| done
private theorem cost_1_0 : Band 1 61 1 0 :=
  0x1a9fa8c4261e5923 |+| 0x1a99b2d7a893b893 |+| 0x1a93bcfceb2dee90 |+| 0x1a8dc7222dcb1239 |+| 0x1a87d147706b238e |+| 0x1a81db6cb30e228f |+| 0x1a7be591f5b40f3c |+| 0x1a75efb7385ce995 |+| 0x1a6ff9dc7b08b19a |+| 0x1a6a0401bdb7674b |+| 0x1a640e2700690aa8 |+| 0x1a5e184c431d9bb1 |+| 0x1a58227185d51a66 |+| 0x1a522c96c88f86c7 |+| 0x1a4c36bc0b4ce0d4 |+| 0x1a4640e14e0d288d |+| 0x1a404b0690d05df2 |+| 0x1a3a552bd3968103 |+| 0x1a345f51165f91c0 |+| 0x1a2e6976592b9029 |+| 0x1a28739b9bfa7c3e |+| 0x1a227dc0decc55ff |+| 0x1a1c87e621a11d6c |+| 0x1a16920b6478d285 |+| 0x1a109c30a753754a |+| 0x1a0aa655ea3105bb |+| 0x1a04b07b2d1183d8 |+| 0x19febaa06ff4efa1 |+| 0x19f8c4c5b2db4916 |+| 0x19f2ceeaf5c49037 |+| 0x19ecd91038b0c504 |+| 0x19e6e3357b9fe77d |+| 0x19e0ed5abe91f7a2 |+| 0x19daf7800186f573 |+| 0x19d501a5447ee0f0 |+| 0x19cf0bca8779ba19 |+| 0x19c915efca7780ee |+| 0x19c320150d78356f |+| 0x19bd2a3a507bd79c |+| 0x19b7345f93826775 |+| 0x19b13e84d68be4fa |+| 0x19ab48aa1998502b |+| 0x19a552cf5ca7a908 |+| 0x199f5cf49fb9ef91 |+| 0x19996719e2cf23c6 |+| 0x1993713f25e745a7 |+| 0x198d7b6469025534 |+| 0x19878589ac20526d |+| 0x19818faeef413d52 |+| 0x197b99d4326515e3 |+| 0x1975a3f9758bdc20 |+| 0x196fae1eb8b59009 |+| 0x1969b843fbe2319e |+| 0x1963c2693f11c0df |+| 0x195dcc8e82443dcc |+| 0x1957d6b3c579a865 |+| 0x1951e0d908b200aa |+| 0x194beafe4bed469b |+| 0x1945f5238f2b7a38 |+| 0x193fff48d26c9b81 |+| done
private theorem cost_2_0 : Band 2 60 2 0 :=
  0x1a7d91093a656bd7 |+| 0x1a779c7aac4176a4 |+| 0x1a71a7ec1e206f1d |+| 0x1a6bb35d90025542 |+| 0x1a65becf01e72913 |+| 0x1a5fca4073ceea90 |+| 0x1a59d5b1e5b999b9 |+| 0x1a53e12357a7368e |+| 0x1a4dec94c997c10f |+| 0x1a47f8063b8b393c |+| 0x1a420377ad819f15 |+| 0x1a3c0ee91f7af29a |+| 0x1a361a5a917733cb |+| 0x1a3025cc037662a8 |+| 0x1a2a313d75787f31 |+| 0x1a243caee77d8966 |+| 0x1a1e482059858147 |+| 0x1a185391cb9066d4 |+| 0x1a125f033d9e3a0d |+| 0x1a0c6a74afaefaf2 |+| 0x1a0675e621c2a983 |+| 0x1a00815793d945c0 |+| 0x19fa8cc905f2cfa9 |+| 0x19f4983a780f473e |+| 0x19eea3abea2eac7f |+| 0x19e8af1d5c50ff6c |+| 0x19e2ba8ece764005 |+| 0x19dcc600409e6e4a |+| 0x19d6d171b2c98a3b |+| 0x19d0dce324f793d8 |+| 0x19cae85497288b21 |+| 0x19c4f3c6095c7016 |+| 0x19beff377b9342b7 |+| 0x19b90aa8edcd0304 |+| 0x19b3161a6009b0fd |+| 0x19ad218bd2494ca2 |+| 0x19a72cfd448bd5f3 |+| 0x19a1386eb6d14cf0 |+| 0x199b43e02919b199 |+| 0x19954f519b6503ee |+| 0x198f5ac30db343ef |+| 0x198966348004719c |+| 0x198371a5f2588cf5 |+| 0x197d7d1764af95fa |+| 0x19778888d7098cab |+| 0x197193fa49667108 |+| 0x196b9f6bbbc64311 |+| 0x1965aadd2e2902c6 |+| 0x195fb64ea08eb027 |+| 0x1959c1c012f74b34 |+| 0x1953cd318562d3ed |+| 0x194dd8a2f7d14a52 |+| 0x1947e4146a42ae63 |+| 0x1941ef85dcb70020 |+| 0x193bfaf74f2e3f89 |+| 0x19360668c1a86c9e |+| 0x193011da3425875f |+| 0x192a1d4ba6a58fcc |+| done
private theorem cost_2_1 : Band 1 60 2 1 :=
  0x1aa5db415202f8ed |+| 0x1a9fe6adb17f5aa1 |+| 0x1ac796e374bcceb5 |+| 0x1aef471937fd3075 |+| 0x1b16f74efb407fe1 |+| 0x1b3ea784be86bcf9 |+| 0x1b6657ba81cfe7bd |+| 0x1b8e07f0451c002d |+| 0x1bb5b826086b0649 |+| 0x1bdd685bcbbcfa11 |+| 0x1c0518918f11db85 |+| 0x1c2cc8c75269aaa5 |+| 0x1c5478fd15c46771 |+| 0x1c7c2932d92211e9 |+| 0x1ca3d9689c82aa0d |+| 0x1ccb899e5fe62fdd |+| 0x1cf339d4234ca359 |+| 0x1d1aea09e6b60481 |+| 0x1d429a3faa225355 |+| 0x1d6a4a756d918fd5 |+| 0x1d91faab3103ba01 |+| 0x1db9aae0f478d1d9 |+| 0x1de15b16b7f0d75d |+| 0x1e090b4c7b6bca8d |+| 0x1e30bb823ee9ab69 |+| 0x1e586bb8026a79f1 |+| 0x1e801bedc5ee3625 |+| 0x1ea7cc238974e005 |+| 0x1ecf7c594cfe7791 |+| 0x1ef72c8f108afcc9 |+| 0x1f1edcc4d41a6fad |+| 0x1f468cfa97acd03d |+| 0x1f6e3d305b421e79 |+| 0x1f95ed661eda5a61 |+| 0x1fbd9d9be27583f5 |+| 0x1fe54dd1a6139b35 |+| 0x200cfe0769b4a021 |+| 0x2034ae3d2d5892b9 |+| 0x205c5e72f0ff72fd |+| 0x20840ea8b4a940ed |+| 0x20abbede7855fc89 |+| 0x20d36f143c05a5d1 |+| 0x20fb1f49ffb83cc5 |+| 0x2122cf7fc36dc165 |+| 0x214a7fb5872633b1 |+| 0x21722feb4ae193a9 |+| 0x2199e0210e9fe14d |+| 0x21c19056d2611c9d |+| 0x21e9408c96254599 |+| 0x2210f0c259ec5c41 |+| 0x2238a0f81db66095 |+| 0x2260512de1835295 |+| 0x22880163a5533241 |+| 0x22afb1996925ff99 |+| 0x22d761cf2cfbba9d |+| 0x22ff1204f0d4634d |+| 0x2326c23ab4aff9a9 |+| 0x234e7270788e7db1 |+| 0x237622a63c6fef65 |+| done
private theorem cost_3_0 : Band 3 58 3 0 :=
  0x1a5b8a6c195ba59a |+| 0x1a559727315a9793 |+| 0x1a4fa3e2495c7738 |+| 0x1a49b09d61614489 |+| 0x1a43bd587968ff86 |+| 0x1a3dca139173a82f |+| 0x1a37d6cea9813e84 |+| 0x1a31e389c191c285 |+| 0x1a2bf044d9a53432 |+| 0x1a25fcfff1bb938b |+| 0x1a2009bb09d4e090 |+| 0x1a1a167621f11b41 |+| 0x1a1423313a10439e |+| 0x1a0e2fec523259a7 |+| 0x1a083ca76a575d5c |+| 0x1a024962827f4ebd |+| 0x19fc561d9aaa2dca |+| 0x19f662d8b2d7fa83 |+| 0x19f06f93cb08b4e8 |+| 0x19ea7c4ee33c5cf9 |+| 0x19e48909fb72f2b6 |+| 0x19de95c513ac761f |+| 0x19d8a2802be8e734 |+| 0x19d2af3b442845f5 |+| 0x19ccbbf65c6a9262 |+| 0x19c6c8b174afcc7b |+| 0x19c0d56c8cf7f440 |+| 0x19bae227a54309b1 |+| 0x19b4eee2bd910cce |+| 0x19aefb9dd5e1fd97 |+| 0x19a90858ee35dc0c |+| 0x19a31514068ca82d |+| 0x199d21cf1ee661fa |+| 0x19972e8a37430973 |+| 0x19913b454fa29e98 |+| 0x198b480068052169 |+| 0x198554bb806a91e6 |+| 0x197f617698d2f00f |+| 0x19796e31b13e3be4 |+| 0x19737aecc9ac7565 |+| 0x196d87a7e21d9c92 |+| 0x19679462fa91b16b |+| 0x1961a11e1308b3f0 |+| 0x195badd92b82a421 |+| 0x1955ba9443ff81fe |+| 0x194fc74f5c7f4d87 |+| 0x1949d40a750206bc |+| 0x1943e0c58d87ad9d |+| 0x193ded80a610422a |+| 0x1937fa3bbe9bc463 |+| 0x193206f6d72a3448 |+| 0x192c13b1efbb91d9 |+| 0x1926206d084fdd16 |+| 0x19202d2820e715ff |+| 0x191a39e339813c94 |+| done
private theorem cost_3_1 : Band 2 58 3 1 :=
  0x1b680daf2496c3b9 |+| 0x1b621a5b0591439f |+| 0x1c2702967d15fea7 |+| 0x1cebead1f49da75b |+| 0x1db0d30d6c283dbb |+| 0x1e75bb48e3b5c1c7 |+| 0x1f3aa3845b46337f |+| 0x1fff8bbfd2d992e3 |+| 0x20c473fb4a6fdff3 |+| 0x21895c36c2091aaf |+| 0x224e447239a54317 |+| 0x23132cadb144592b |+| 0x23d814e928e65ceb |+| 0x249cfd24a08b4e57 |+| 0x2561e56018332d6f |+| 0x2626cd9b8fddfa33 |+| 0x26ebb5d7078bb4a3 |+| 0x27b09e127f3c5cbf |+| 0x2875864df6eff287 |+| 0x293a6e896ea675fb |+| 0x29ff56c4e65fe71b |+| 0x2ac43f005e1c45e7 |+| 0x2b89273bd5db925f |+| 0x2c4e0f774d9dcc83 |+| 0x2d12f7b2c562f453 |+| 0x2dd7dfee3d2b09cf |+| 0x2e9cc829b4f60cf7 |+| 0x2f61b0652cc3fdcb |+| 0x302698a0a494dc4b |+| 0x30eb80dc1c68a877 |+| 0x31b06917943f624f |+| 0x327551530c1909d3 |+| 0x333a398e83f59f03 |+| 0x33ff21c9fbd521df |+| 0x34c40a0573b79267 |+| 0x3588f240eb9cf09b |+| 0x364dda7c63853c7b |+| 0x3712c2b7db707607 |+| 0x37d7aaf3535e9d3f |+| 0x389c932ecb4fb223 |+| 0x39617b6a4343b4b3 |+| 0x3a2663a5bb3aa4ef |+| 0x3aeb4be1333482d7 |+| 0x3bb0341cab314e6b |+| 0x3c751c58233107ab |+| 0x3d3a04939b33ae97 |+| 0x3dfeeccf1339432f |+| 0x3ec3d50a8b41c573 |+| 0x3f88bd46034d3563 |+| 0x404da5817b5b92ff |+| 0x41128dbcf36cde47 |+| 0x41d775f86b81173b |+| 0x429c5e33e3983ddb |+| 0x4361466f5bb25227 |+| 0x44262eaad3cf541f |+| 0x44eb16e64bef43c3 |+| done
private theorem cost_4_0 : Band 4 57 4 0 :=
  0x1a38557fa2fa62e1 |+| 0x1a32639dbca696ee |+| 0x1a2c71bbd655b8a7 |+| 0x1a267fd9f007c80c |+| 0x1a208df809bcc51d |+| 0x1a1a9c162374afda |+| 0x1a14aa343d2f8843 |+| 0x1a0eb85256ed4e58 |+| 0x1a08c67070ae0219 |+| 0x1a02d48e8a71a386 |+| 0x19fce2aca438329f |+| 0x19f6f0cabe01af64 |+| 0x19f0fee8d7ce19d5 |+| 0x19eb0d06f19d71f2 |+| 0x19e51b250b6fb7bb |+| 0x19df29432544eb30 |+| 0x19d937613f1d0c51 |+| 0x19d3457f58f81b1e |+| 0x19cd539d72d61797 |+| 0x19c761bb8cb701bc |+| 0x19c16fd9a69ad98d |+| 0x19bb7df7c0819f0a |+| 0x19b58c15da6b5233 |+| 0x19af9a33f457f308 |+| 0x19a9a8520e478189 |+| 0x19a3b6702839fdb6 |+| 0x199dc48e422f678f |+| 0x1997d2ac5c27bf14 |+| 0x1991e0ca76230445 |+| 0x198beee890213722 |+| 0x1985fd06aa2257ab |+| 0x19800b24c42665e0 |+| 0x197a1942de2d61c1 |+| 0x19742760f8374b4e |+| 0x196e357f12442287 |+| 0x1968439d2c53e76c |+| 0x196251bb466699fd |+| 0x195c5fd9607c3a3a |+| 0x19566df77a94c823 |+| 0x19507c1594b043b8 |+| 0x194a8a33aeceacf9 |+| 0x19449851c8f003e6 |+| 0x193ea66fe314487f |+| 0x1938b48dfd3b7ac4 |+| 0x1932c2ac17659ab5 |+| 0x192cd0ca3192a852 |+| 0x1926dee84bc2a39b |+| 0x1920ed0665f58c90 |+| 0x191afb24802b6331 |+| 0x191509429a64277e |+| 0x190f1760b49fd977 |+| 0x1909257ecede791c |+| 0x1903339ce920066d |+| done
private theorem cost_4_1 : Band 3 57 4 1 :=
  0x1cd1907381bbc385 |+| 0x1ccb9e6b91f98f11 |+| 0x1e32d102348ce331 |+| 0x1f9a0398d72324fd |+| 0x2101362f79bc5475 |+| 0x226868c61c587199 |+| 0x23cf9b5cbef77c69 |+| 0x2536cdf3619974e5 |+| 0x269e008a043e5b0d |+| 0x28053320a6e62ee1 |+| 0x296c65b74990f061 |+| 0x2ad3984dec3e9f8d |+| 0x2c3acae48eef3c65 |+| 0x2da1fd7b31a2c6e9 |+| 0x2f093011d4593f19 |+| 0x307062a87712a4f5 |+| 0x31d7953f19cef87d |+| 0x333ec7d5bc8e39b1 |+| 0x34a5fa6c5f506891 |+| 0x360d2d030215851d |+| 0x37745f99a4dd8f55 |+| 0x38db923047a88739 |+| 0x3a42c4c6ea766cc9 |+| 0x3ba9f75d8d474005 |+| 0x3d1129f4301b00ed |+| 0x3e785c8ad2f1af81 |+| 0x3fdf8f2175cb4bc1 |+| 0x4146c1b818a7d5ad |+| 0x42adf44ebb874d45 |+| 0x441526e55e69b289 |+| 0x457c597c014f0579 |+| 0x46e38c12a4374615 |+| 0x484abea94722745d |+| 0x49b1f13fea109051 |+| 0x4b1923d68d0199f1 |+| 0x4c80566d2ff5913d |+| 0x4de78903d2ec7635 |+| 0x4f4ebb9a75e648d9 |+| 0x50b5ee3118e30929 |+| 0x521d20c7bbe2b725 |+| 0x5384535e5ee552cd |+| 0x54eb85f501eadc21 |+| 0x5652b88ba4f35321 |+| 0x57b9eb2247feb7cd |+| 0x59211db8eb0d0a25 |+| 0x5a88504f8e1e4a29 |+| 0x5bef82e6313277d9 |+| 0x5d56b57cd4499335 |+| 0x5ebde81377639c3d |+| 0x60251aaa1a8092f1 |+| 0x618c4d40bda07751 |+| 0x62f37fd760c3495d |+| 0x645ab26e03e90915 |+| 0x65c1e504a711b679 |+| done
private theorem cost_4_2 : Band 2 57 4 2 :=
  0x1e06a0ddd8950aff |+| 0x1e00aee296968d29 |+| 0x1dfabce754998629 |+| 0x20094ad333188c65 |+| 0x2217d8bf11a636fd |+| 0x242666aaf04285f1 |+| 0x2634f496ceed7941 |+| 0x28438282ada710ed |+| 0x2a52106e8c6f4cf5 |+| 0x2c609e5a6b462d59 |+| 0x2e6f2c464a2bb219 |+| 0x307dba32291fdb35 |+| 0x328c481e0822a8ad |+| 0x349ad609e7341a81 |+| 0x36a963f5c65430b1 |+| 0x38b7f1e1a582eb3d |+| 0x3ac67fcd84c04a25 |+| 0x3cd50db9640c4d69 |+| 0x3ee39ba54366f509 |+| 0x40f2299122d04105 |+| 0x4300b77d0248315d |+| 0x450f4568e1cec611 |+| 0x471dd354c163ff21 |+| 0x492c6140a107dc8d |+| 0x4b3aef2c80ba5e55 |+| 0x4d497d18607b8479 |+| 0x4f580b04404b4ef9 |+| 0x516698f02029bdd5 |+| 0x537526dc0016d10d |+| 0x5583b4c7e01288a1 |+| 0x579242b3c01ce491 |+| 0x59a0d09fa035e4dd |+| 0x5baf5e8b805d8985 |+| 0x5dbdec776093d289 |+| 0x5fcc7a6340d8bfe9 |+| 0x61db084f212c51a5 |+| 0x63e9963b018e87bd |+| 0x65f82426e1ff6231 |+| 0x6806b212c27ee101 |+| 0x6a153ffea30d042d |+| 0x6c23cdea83a9cbb5 |+| 0x6e325bd664553799 |+| 0x7040e9c2450f47d9 |+| 0x724f77ae25d7fc75 |+| 0x745e059a06af556d |+| 0x766c9385e79552c1 |+| 0x787b2171c889f471 |+| 0x7a89af5da98d3a7d |+| 0x7c983d498a9f24e5 |+| 0x7ea6cb356bbfb3a9 |+| 0x80b559214ceee6c9 |+| 0x82c3e70d2e2cbe45 |+| 0x84d274f90f793a1d |+| 0x86e102e4f0d45a51 |+| 0x88ef90d0d23e1ee1 |+| done
private theorem cost_5_0 : Band 5 55 5 0 :=
  0x1a165888568ca224 |+| 0x1a1067f0165bbd5d |+| 0x1a0a7757d62dc642 |+| 0x1a0486bf9602bcd3 |+| 0x19fe962755daa110 |+| 0x19f8a58f15b572f9 |+| 0x19f2b4f6d593328e |+| 0x19ecc45e9573dfcf |+| 0x19e6d3c655577abc |+| 0x19e0e32e153e0355 |+| 0x19daf295d527799a |+| 0x19d501fd9513dd8b |+| 0x19cf116555032f28 |+| 0x19c920cd14f56e71 |+| 0x19c33034d4ea9b66 |+| 0x19bd3f9c94e2b607 |+| 0x19b74f0454ddbe54 |+| 0x19b15e6c14dbb44d |+| 0x19ab6dd3d4dc97f2 |+| 0x19a57d3b94e06943 |+| 0x199f8ca354e72840 |+| 0x19999c0b14f0d4e9 |+| 0x1993ab72d4fd6f3e |+| 0x198dbada950cf73f |+| 0x1987ca42551f6cec |+| 0x1981d9aa1534d045 |+| 0x197be911d54d214a |+| 0x1975f87995685ffb |+| 0x197007e155868c58 |+| 0x196a174915a7a661 |+| 0x196426b0d5cbae16 |+| 0x195e361895f2a377 |+| 0x19584580561c8684 |+| 0x195254e81649573d |+| 0x194c644fd67915a2 |+| 0x194673b796abc1b3 |+| 0x1940831f56e15b70 |+| 0x193a92871719e2d9 |+| 0x1934a1eed75557ee |+| 0x192eb1569793baaf |+| 0x1928c0be57d50b1c |+| 0x1922d02618194935 |+| 0x191cdf8dd86074fa |+| 0x1916eef598aa8e6b |+| 0x1910fe5d58f79588 |+| 0x190b0dc519478a51 |+| 0x19051d2cd99a6cc6 |+| 0x18ff2c9499f03ce7 |+| 0x18f93bfc5a48fab4 |+| 0x18f34b641aa4a62d |+| done
private theorem cost_5_1 : Band 4 55 5 1 :=
  0x1edd6d505c0fa5dd |+| 0x1ed77c87edcb8f9b |+| 0x20e0f96d0da84f5f |+| 0x22ea76522d87fccf |+| 0x24f3f3374d6a97eb |+| 0x26fd701c6d5020b3 |+| 0x2906ed018d389727 |+| 0x2b1069e6ad23fb47 |+| 0x2d19e6cbcd124d13 |+| 0x2f2363b0ed038c8b |+| 0x312ce0960cf7b9af |+| 0x33365d7b2ceed47f |+| 0x353fda604ce8dcfb |+| 0x374957456ce5d323 |+| 0x3952d42a8ce5b6f7 |+| 0x3b5c510face88877 |+| 0x3d65cdf4ccee47a3 |+| 0x3f6f4ad9ecf6f47b |+| 0x4178c7bf0d028eff |+| 0x438244a42d11172f |+| 0x458bc1894d228d0b |+| 0x47953e6e6d36f093 |+| 0x499ebb538d4e41c7 |+| 0x4ba83838ad6880a7 |+| 0x4db1b51dcd85ad33 |+| 0x4fbb3202eda5c76b |+| 0x51c4aee80dc8cf4f |+| 0x53ce2bcd2deec4df |+| 0x55d7a8b24e17a81b |+| 0x57e125976e437903 |+| 0x59eaa27c8e723797 |+| 0x5bf41f61aea3e3d7 |+| 0x5dfd9c46ced87dc3 |+| 0x6007192bef10055b |+| 0x621096110f4a7a9f |+| 0x641a12f62f87dd8f |+| 0x66238fdb4fc82e2b |+| 0x682d0cc0700b6c73 |+| 0x6a3689a590519867 |+| 0x6c40068ab09ab207 |+| 0x6e49836fd0e6b953 |+| 0x70530054f135ae4b |+| 0x725c7d3a118790ef |+| 0x7465fa1f31dc613f |+| 0x766f770452341f3b |+| 0x7878f3e9728ecae3 |+| 0x7a8270ce92ec6437 |+| 0x7c8bedb3b34ceb37 |+| 0x7e956a98d3b05fe3 |+| 0x809ee77df416c23b |+| 0x82a864631480123f |+| done
private theorem cost_5_2 : Band 3 55 5 2 :=
  0x22917f67d2eb46f9 |+| 0x228b8eac126ae755 |+| 0x22859df051ebfe87 |+| 0x2624d15f03021c0f |+| 0x29c404cdb426ddf3 |+| 0x2d63383c655a4433 |+| 0x31026bab169c4ecf |+| 0x34a19f19c7ecfdc7 |+| 0x3840d288794c511b |+| 0x3be005f72aba48cb |+| 0x3f7f3965dc36e4d7 |+| 0x431e6cd48dc2253f |+| 0x46bda0433f5c0a03 |+| 0x4a5cd3b1f1049323 |+| 0x4dfc0720a2bbc09f |+| 0x519b3a8f54819277 |+| 0x553a6dfe065608ab |+| 0x58d9a16cb839233b |+| 0x5c78d4db6a2ae227 |+| 0x6018084a1c2b456f |+| 0x63b73bb8ce3a4d13 |+| 0x67566f278057f913 |+| 0x6af5a2963284496f |+| 0x6e94d604e4bf3e27 |+| 0x723409739708d73b |+| 0x75d33ce2496114ab |+| 0x79727050fbc7f677 |+| 0x7d11a3bfae3d7c9f |+| 0x80b0d72e60c1a723 |+| 0x84500a9d13547603 |+| 0x87ef3e0bc5f5e93f |+| 0x8b8e717a78a600d7 |+| 0x8f2da4e92b64bccb |+| 0x92ccd857de321d1b |+| 0x966c0bc6910e21c7 |+| 0x9a0b3f3543f8cacf |+| 0x9daa72a3f6f21833 |+| 0xa149a612a9fa09f3 |+| 0xa4e8d9815d10a00f |+| 0xa8880cf01035da87 |+| 0xac27405ec369b95b |+| 0xafc673cd76ac3c8b |+| 0xb365a73c29fd6417 |+| 0xb704daaadd5d2fff |+| 0xbaa40e1990cba043 |+| 0xbe4341884448b4e3 |+| 0xc1e274f6f7d46ddf |+| 0xc581a865ab6ecb37 |+| 0xc920dbd45f17cceb |+| 0xccc00f4312cf72fb |+| 0xd05f42b1c695bd67 |+| 0xd3fe76207a6aac2f |+| done
private theorem cost_6_0 : Band 6 53 6 0 :=
  0x19f32d5b1051bfd3 |+| 0x19ed3e25d1ce1d20 |+| 0x19e74ef0934d6819 |+| 0x19e15fbb54cfa0be |+| 0x19db70861654c70f |+| 0x19d58150d7dcdb0c |+| 0x19cf921b9967dcb5 |+| 0x19c9a2e65af5cc0a |+| 0x19c3b3b11c86a90b |+| 0x19bdc47bde1a73b8 |+| 0x19b7d5469fb12c11 |+| 0x19b1e611614ad216 |+| 0x19abf6dc22e765c7 |+| 0x19a607a6e486e724 |+| 0x19a01871a629562d |+| 0x199a293c67ceb2e2 |+| 0x19943a072976fd43 |+| 0x198e4ad1eb223550 |+| 0x19885b9cacd05b09 |+| 0x19826c676e816e6e |+| 0x197c7d3230356f7f |+| 0x19768dfcf1ec5e3c |+| 0x19709ec7b3a63aa5 |+| 0x196aaf92756304ba |+| 0x1964c05d3722bc7b |+| 0x195ed127f8e561e8 |+| 0x1958e1f2baaaf501 |+| 0x1952f2bd7c7375c6 |+| 0x194d03883e3ee437 |+| 0x19471453000d4054 |+| 0x1941251dc1de8a1d |+| 0x193b35e883b2c192 |+| 0x193546b34589e6b3 |+| 0x192f577e0763f980 |+| 0x19296848c940f9f9 |+| 0x192379138b20e81e |+| 0x191d89de4d03c3ef |+| 0x19179aa90ee98d6c |+| 0x1911ab73d0d24495 |+| 0x190bbc3e92bde96a |+| 0x1905cd0954ac7beb |+| 0x18ffddd4169dfc18 |+| 0x18f9ee9ed89269f1 |+| 0x18f3ff699a89c576 |+| 0x18ee10345c840ea7 |+| 0x18e820ff1e814584 |+| 0x18e231c9e0816a0d |+| done
private theorem cost_6_1 : Band 5 53 6 1 :=
  0x218a64e2b8329031 |+| 0x2184757326f6f309 |+| 0x24303cc01fa77959 |+| 0x26dc040d185aed55 |+| 0x2987cb5a11114efd |+| 0x2c3392a709ca9e51 |+| 0x2edf59f40286db51 |+| 0x318b2140fb4605fd |+| 0x3436e88df4081e55 |+| 0x36e2afdaeccd2459 |+| 0x398e7727e5951809 |+| 0x3c3a3e74de5ff965 |+| 0x3ee605c1d72dc86d |+| 0x4191cd0ecffe8521 |+| 0x443d945bc8d22f81 |+| 0x46e95ba8c1a8c78d |+| 0x499522f5ba824d45 |+| 0x4c40ea42b35ec0a9 |+| 0x4eecb18fac3e21b9 |+| 0x519878dca5207075 |+| 0x544440299e05acdd |+| 0x56f0077696edd6f1 |+| 0x599bcec38fd8eeb1 |+| 0x5c47961088c6f41d |+| 0x5ef35d5d81b7e735 |+| 0x619f24aa7aabc7f9 |+| 0x644aebf773a29669 |+| 0x66f6b3446c9c5285 |+| 0x69a27a916598fc4d |+| 0x6c4e41de5e9893c1 |+| 0x6efa092b579b18e1 |+| 0x71a5d07850a08bad |+| 0x745197c549a8ec25 |+| 0x76fd5f1242b43a49 |+| 0x79a9265f3bc27619 |+| 0x7c54edac34d39f95 |+| 0x7f00b4f92de7b6bd |+| 0x81ac7c4626febb91 |+| 0x845843932018ae11 |+| 0x87040ae019358e3d |+| 0x89afd22d12555c15 |+| 0x8c5b997a0b781799 |+| 0x8f0760c7049dc0c9 |+| 0x91b32813fdc657a5 |+| 0x945eef60f6f1dc2d |+| 0x970ab6adf0204e61 |+| 0x99b67dfae951ae41 |+| 0x9c624547e285fbcd |+| done
private theorem cost_6_2 : Band 4 53 6 2 :=
  0x28bc2e0e3f24acfb |+| 0x28b63e9eade798fd |+| 0x28b04f2f1cabfbd5 |+| 0x2de53a76172082cd |+| 0x331a25bd11a3ae21 |+| 0x384f11040c357dd1 |+| 0x3d83fc4b06d5f1dd |+| 0x42b8e79201850a45 |+| 0x47edd2d8fc42c709 |+| 0x4d22be1ff70f2829 |+| 0x5257a966f1ea2da5 |+| 0x578c94adecd3d77d |+| 0x5cc17ff4e7cc25b1 |+| 0x61f66b3be2d31841 |+| 0x672b5682dde8af2d |+| 0x6c6041c9d90cea75 |+| 0x71952d10d43fca19 |+| 0x76ca1857cf814e19 |+| 0x7bff039ecad17675 |+| 0x8133eee5c630432d |+| 0x8668da2cc19db441 |+| 0x8b9dc573bd19c9b1 |+| 0x90d2b0bab8a4837d |+| 0x96079c01b43de1a5 |+| 0x9b3c8748afe5e429 |+| 0xa071728fab9c8b09 |+| 0xa5a65dd6a761d645 |+| 0xaadb491da335c5dd |+| 0xb01034649f1859d1 |+| 0xb5451fab9b099221 |+| 0xba7a0af297096ecd |+| 0xbfaef6399317efd5 |+| 0xc4e3e1808f351539 |+| 0xca18ccc78b60def9 |+| 0xcf4db80e879b4d15 |+| 0xd482a35583e45f8d |+| 0xd9b78e9c803c1661 |+| 0xdeec79e37ca27191 |+| 0xe421652a7917711d |+| 0xe9565071759b1505 |+| 0xee8b3bb8722d5d49 |+| 0xf3c026ff6ece49e9 |+| 0xf8f512466b7ddae5 |+| 0xfe29fd8d683c103d |+| 0x1035ee8d46508e9f1 |+| 0x10893d41b61e46801 |+| 0x10dc8bf625ece8a6d |+| 0x112fdaaa95bc75135 |+| 0x1183295f058cebc59 |+| done
private theorem cost_6_3 : Band 3 53 6 3 :=
  0x2a9899be9cadbfe6 |+| 0x2a92aa5bb9346286 |+| 0x2a8cbaf8d5bc7bfc |+| 0x2a86cb95f2460c48 |+| 0x306313114ef425be |+| 0x363f5a8cabc850f0 |+| 0x3c1ba20808c28dde |+| 0x41f7e98365e2dc88 |+| 0x47d430fec3293cee |+| 0x4db0787a2095af10 |+| 0x538cbff57e2832ee |+| 0x59690770dbe0c888 |+| 0x5f454eec39bf6fde |+| 0x6521966797c428f0 |+| 0x6afddde2f5eef3be |+| 0x70da255e543fd048 |+| 0x76b66cd9b2b6be8e |+| 0x7c92b4551153be90 |+| 0x826efbd07016d04e |+| 0x884b434bcefff3c8 |+| 0x8e278ac72e0f28fe |+| 0x9403d2428d446ff0 |+| 0x99e019bdec9fc89e |+| 0x9fbc61394c213308 |+| 0xa598a8b4abc8af2e |+| 0xab74f0300b963d10 |+| 0xb15137ab6b89dcae |+| 0xb72d7f26cba38e08 |+| 0xbd09c6a22be3511e |+| 0xc2e60e1d8c4925f0 |+| 0xc8c25598ecd50c7e |+| 0xce9e9d144d8704c8 |+| 0xd47ae48fae5f0ece |+| 0xda572c0b0f5d2a90 |+| 0xe03373867081580e |+| 0xe60fbb01d1cb9748 |+| 0xebec027d333be83e |+| 0xf1c849f894d24af0 |+| 0xf7a49173f68ebf5e |+| 0xfd80d8ef58714588 |+| 0x1035d206aba79dd6e |+| 0x1093967e61ca88710 |+| 0x10f15af617efd426e |+| 0x114f1f6dce1780f88 |+| 0x11ace3e584418ee5e |+| 0x120aa85d3a6dfdef0 |+| 0x12686cd4f09cce13e |+| 0x12c6314ca6cdff548 |+| 0x1323f5c45d0191b0e |+| 0x1381ba3c133785290 |+| done
private theorem cost_7_0 : Band 7 51 7 0 :=
  0x19d13a0998800496 |+| 0x19cb4c1e001f490f |+| 0x19c55e3267c17b34 |+| 0x19bf7046cf669b05 |+| 0x19b9825b370ea882 |+| 0x19b3946f9eb9a3ab |+| 0x19ada68406678c80 |+| 0x19a7b8986e186301 |+| 0x19a1caacd5cc272e |+| 0x199bdcc13d82d907 |+| 0x1995eed5a53c788c |+| 0x199000ea0cf905bd |+| 0x198a12fe74b8809a |+| 0x19842512dc7ae923 |+| 0x197e372744403f58 |+| 0x1978493bac088339 |+| 0x19725b5013d3b4c6 |+| 0x196c6d647ba1d3ff |+| 0x19667f78e372e0e4 |+| 0x1960918d4b46db75 |+| 0x195aa3a1b31dc3b2 |+| 0x1954b5b61af7999b |+| 0x194ec7ca82d45d30 |+| 0x1948d9deeab40e71 |+| 0x1942ebf35296ad5e |+| 0x193cfe07ba7c39f7 |+| 0x1937101c2264b43c |+| 0x193122308a501c2d |+| 0x192b3444f23e71ca |+| 0x192546595a2fb513 |+| 0x191f586dc223e608 |+| 0x19196a822a1b04a9 |+| 0x19137c96921510f6 |+| 0x190d8eaafa120aef |+| 0x1907a0bf6211f294 |+| 0x1901b2d3ca14c7e5 |+| 0x18fbc4e8321a8ae2 |+| 0x18f5d6fc9a233b8b |+| 0x18efe911022ed9e0 |+| 0x18e9fb256a3d65e1 |+| 0x18e40d39d24edf8e |+| 0x18de1f4e3a6346e7 |+| 0x18d83162a27a9bec |+| 0x18d243770a94de9d |+| done
private theorem cost_7_1 : Band 6 51 7 1 :=
  0x24dadd6f156f80f9 |+| 0x24d4ef3f05b20203 |+| 0x282300da7babf3f7 |+| 0x2b711275f1a8d397 |+| 0x2ebf241167a8a0e3 |+| 0x320d35acddab5bdb |+| 0x355b474853b1047f |+| 0x38a958e3c9b99acf |+| 0x3bf76a7f3fc51ecb |+| 0x3f457c1ab5d39073 |+| 0x42938db62be4efc7 |+| 0x45e19f51a1f93cc7 |+| 0x492fb0ed18107773 |+| 0x4c7dc2888e2a9fcb |+| 0x4fcbd4240447b5cf |+| 0x5319e5bf7a67b97f |+| 0x5667f75af08aaadb |+| 0x59b608f666b089e3 |+| 0x5d041a91dcd95697 |+| 0x60522c2d530510f7 |+| 0x63a03dc8c933b903 |+| 0x66ee4f643f654ebb |+| 0x6a3c60ffb599d21f |+| 0x6d8a729b2bd1432f |+| 0x70d88436a20ba1eb |+| 0x742695d21848ee53 |+| 0x7774a76d8e892867 |+| 0x7ac2b90904cc5027 |+| 0x7e10caa47b126593 |+| 0x815edc3ff15b68ab |+| 0x84aceddb67a7596f |+| 0x87faff76ddf637df |+| 0x8b491112544803fb |+| 0x8e9722adca9cbdc3 |+| 0x91e5344940f46537 |+| 0x953345e4b74efa57 |+| 0x988157802dac7d23 |+| 0x9bcf691ba40ced9b |+| 0x9f1d7ab71a704bbf |+| 0xa26b8c5290d6978f |+| 0xa5b99dee073fd10b |+| 0xa907af897dabf833 |+| 0xac55c124f41b0d07 |+| 0xafa3d2c06a8d0f87 |+| 0xb2f1e45be101ffb3 |+| done
private theorem cost_7_2 : Band 5 51 7 2 :=
  0x307ca44a46dcc5e1 |+| 0x3076b61a371dd015 |+| 0x3070c7ea2760511f |+| 0x373b6afcbd6e1413 |+| 0x3e060e0f538a7b63 |+| 0x44d0b121e9b5870f |+| 0x4b9b54347fef3717 |+| 0x5265f74716378b7b |+| 0x59309a59ac8e843b |+| 0x5ffb3d6c42f42157 |+| 0x66c5e07ed96862cf |+| 0x6d9083916feb48a3 |+| 0x745b26a4067cd2d3 |+| 0x7b25c9b69d1d015f |+| 0x81f06cc933cbd447 |+| 0x88bb0fdbca894b8b |+| 0x8f85b2ee6155672b |+| 0x96505600f8302727 |+| 0x9d1af9138f198b7f |+| 0xa3e59c2626119433 |+| 0xaab03f38bd184143 |+| 0xb17ae24b542d92af |+| 0xb845855deb518877 |+| 0xbf1028708284229b |+| 0xc5dacb8319c5611b |+| 0xcca56e95b11543f7 |+| 0xd37011a84873cb2f |+| 0xda3ab4badfe0f6c3 |+| 0xe10557cd775cc6b3 |+| 0xe7cffae00ee73aff |+| 0xee9a9df2a68053a7 |+| 0xf56541053e2810ab |+| 0xfc2fe417d5de720b |+| 0x102fa872a6da377c7 |+| 0x109c52a3d057721df |+| 0x1108fcd4f9d597053 |+| 0x1175a7062354a6323 |+| 0x11e251374cd49fa4f |+| 0x124efb687655835d7 |+| 0x12bba5999fd7515bb |+| 0x13284fcac95a099fb |+| 0x1394f9fbf2ddac297 |+| 0x1401a42d1c6238f8f |+| 0x146e4e5e45e7b00e3 |+| 0x14daf88f6f6e11693 |+| 0x1547a2c098f55d09f |+| done
private theorem cost_7_3 : Band 4 51 7 3 :=
  0x35c66e67aed07c2c |+| 0x35c080444cd53cfe |+| 0x35ba9220eadb74a6 |+| 0x35b4a3fd88e32324 |+| 0x3e14fec9fb9e6c0e |+| 0x467559966e7fc6b4 |+| 0x4ed5b462e1873316 |+| 0x57360f2f54b4b134 |+| 0x5f9669fbc808410e |+| 0x67f6c4c83b81e2a4 |+| 0x70571f94af2195f6 |+| 0x78b77a6122e75b04 |+| 0x8117d52d96d331ce |+| 0x89782ffa0ae51a54 |+| 0x91d88ac67f1d1496 |+| 0x9a38e592f37b2094 |+| 0xa299405f67ff3e4e |+| 0xaaf99b2bdca96dc4 |+| 0xb359f5f85179aef6 |+| 0xbbba50c4c67001e4 |+| 0xc41aab913b8c668e |+| 0xcc7b065db0cedcf4 |+| 0xd4db612a26376516 |+| 0xdd3bbbf69bc5fef4 |+| 0xe59c16c3117aaa8e |+| 0xedfc718f875567e4 |+| 0xf65ccc5bfd5636f6 |+| 0xfebd2728737d17c4 |+| 0x1071d81f4e9ca0a4e |+| 0x10f7ddcc1603d0e94 |+| 0x117de378dd6d62496 |+| 0x1203e925a4d954c54 |+| 0x1289eed26c47a85ce |+| 0x130ff47f33b85d104 |+| 0x1395fa2bfb2b72df6 |+| 0x141bffd8c2a0e9ca4 |+| 0x14a205858a18c1d0e |+| 0x15280b325192faf34 |+| 0x15ae10df190f95316 |+| 0x1634168be08e908b4 |+| 0x16ba1c38a80fed00e |+| 0x174021e56f93aa924 |+| 0x17c627923719c93f6 |+| 0x184c2d3efea249084 |+| 0x18d232ebc62d29ece |+| 0x195838988dba6bed4 |+| 0x19de3e45554a0f096 |+| done
private theorem cost_8_0 : Band 8 49 8 0 :=
  0x19ae189b826b82ad |+| 0x19a82c12ebb8093a |+| 0x19a23f8a55077d73 |+| 0x199c5301be59df58 |+| 0x1996667927af2ee9 |+| 0x199079f091076c26 |+| 0x198a8d67fa62970f |+| 0x1984a0df63c0afa4 |+| 0x197eb456cd21b5e5 |+| 0x1978c7ce3685a9d2 |+| 0x1972db459fec8b6b |+| 0x196ceebd09565ab0 |+| 0x1967023472c317a1 |+| 0x196115abdc32c23e |+| 0x195b292345a55a87 |+| 0x19553c9aaf1ae07c |+| 0x194f50121893541d |+| 0x19496389820eb56a |+| 0x19437700eb8d0463 |+| 0x193d8a78550e4108 |+| 0x19379defbe926b59 |+| 0x1931b16728198356 |+| 0x192bc4de91a388ff |+| 0x1925d855fb307c54 |+| 0x191febcd64c05d55 |+| 0x1919ff44ce532c02 |+| 0x191412bc37e8e85b |+| 0x190e2633a1819260 |+| 0x190839ab0b1d2a11 |+| 0x19024d2274bbaf6e |+| 0x18fc6099de5d2277 |+| 0x18f674114801832c |+| 0x18f08788b1a8d18d |+| 0x18ea9b001b530d9a |+| 0x18e4ae7785003753 |+| 0x18dec1eeeeb04eb8 |+| 0x18d8d566586353c9 |+| 0x18d2e8ddc2194686 |+| 0x18ccfc552bd226ef |+| 0x18c70fcc958df504 |+| 0x18c12343ff4cb0c5 |+| done
private theorem cost_8_1 : Band 7 49 8 1 :=
  0x28cc70ca5005d4a5 |+| 0x28c683f31d50cec9 |+| 0x2cb6dff66c1e8749 |+| 0x30a73bf9baef2d75 |+| 0x349797fd09c2c14d |+| 0x3887f400589942d1 |+| 0x3c785003a772b201 |+| 0x4068ac06f64f0edd |+| 0x4459080a452e5965 |+| 0x4849640d94109199 |+| 0x4c39c010e2f5b779 |+| 0x502a1c1431ddcb05 |+| 0x541a781780c8cc3d |+| 0x580ad41acfb6bb21 |+| 0x5bfb301e1ea797b1 |+| 0x5feb8c216d9b61ed |+| 0x63dbe824bc9219d5 |+| 0x67cc44280b8bbf69 |+| 0x6bbca02b5a8852a9 |+| 0x6facfc2ea987d395 |+| 0x739d5831f88a422d |+| 0x778db435478f9e71 |+| 0x7b7e10389697e861 |+| 0x7f6e6c3be5a31ffd |+| 0x835ec83f34b14545 |+| 0x874f244283c25839 |+| 0x8b3f8045d2d658d9 |+| 0x8f2fdc4921ed4725 |+| 0x9320384c7107231d |+| 0x9710944fc023ecc1 |+| 0x9b00f0530f43a411 |+| 0x9ef14c565e66490d |+| 0xa2e1a859ad8bdbb5 |+| 0xa6d2045cfcb45c09 |+| 0xaac260604bdfca09 |+| 0xaeb2bc639b0e25b5 |+| 0xb2a31866ea3f6f0d |+| 0xb693746a3973a611 |+| 0xba83d06d88aacac1 |+| 0xbe742c70d7e4dd1d |+| 0xc26488742721dd25 |+| 0xc654e4777661cad9 |+| done
private theorem cost_8_2 : Band 6 49 8 2 :=
  0x39d1a2b8eeb3b71b |+| 0x39cbb5e1bbfd3a69 |+| 0x39c5c90a8948348d |+| 0x4226240216798e65 |+| 0x4a867ef9a3b98c99 |+| 0x52e6d9f131082f29 |+| 0x5b4734e8be657615 |+| 0x63a78fe04bd1615d |+| 0x6c07ead7d94bf101 |+| 0x746845cf66d52501 |+| 0x7cc8a0c6f46cfd5d |+| 0x8528fbbe82137a15 |+| 0x8d8956b60fc89b29 |+| 0x95e9b1ad9d8c6099 |+| 0x9e4a0ca52b5eca65 |+| 0xa6aa679cb93fd88d |+| 0xaf0ac294472f8b11 |+| 0xb76b1d8bd52de1f1 |+| 0xbfcb7883633add2d |+| 0xc82bd37af1567cc5 |+| 0xd08c2e727f80c0b9 |+| 0xd8ec896a0db9a909 |+| 0xe14ce4619c0135b5 |+| 0xe9ad3f592a5766bd |+| 0xf20d9a50b8bc3c21 |+| 0xfa6df548472fb5e1 |+| 0x102ce503fd5b1d3fd |+| 0x10b2eab3764429675 |+| 0x1138f062ef2e1fd49 |+| 0x11bef612681900879 |+| 0x1244fbc1e104cb805 |+| 0x12cb017159f180bed |+| 0x13510720d2df20431 |+| 0x13d70cd04bcdaa0d1 |+| 0x145d127fc4bd1e1cd |+| 0x14e3182f3dad7c725 |+| 0x15691ddeb69ec50d9 |+| 0x15ef238e2f90f7ee9 |+| 0x1675293da88415155 |+| 0x16fb2eed21781c81d |+| 0x1781349c9a6d0e341 |+| 0x18073a4c1362ea2c1 |+| 0x188d3ffb8c59b069d |+| done
private theorem cost_8_3 : Band 5 49 8 3 :=
  0x438c93443f4e9f52 |+| 0x4386a66d0c96abca |+| 0x4380b995d9e02f18 |+| 0x437accbea72b293c |+| 0x4e644d31a6baf3be |+| 0x594dcda4a670cffc |+| 0x64374e17a64cbdf6 |+| 0x6f20ce8aa64ebdac |+| 0x7a0a4efda676cf1e |+| 0x84f3cf70a6c4f24c |+| 0x8fdd4fe3a7392736 |+| 0x9ac6d056a7d36ddc |+| 0xa5b050c9a893c63e |+| 0xb099d13ca97a305c |+| 0xbb8351afaa86ac36 |+| 0xc66cd222abb939cc |+| 0xd1565295ad11d91e |+| 0xdc3fd308ae908a2c |+| 0xe729537bb0354cf6 |+| 0xf212d3eeb200217c |+| 0xfcfc5461b3f107be |+| 0x107e5d4d4b607ffbc |+| 0x112cf5547b8450976 |+| 0x11db8d5babaa824ec |+| 0x128a2562dbd31521e |+| 0x1338bd6a0bfe0910c |+| 0x13e755713c2b5e1b6 |+| 0x1495ed786c5b1441c |+| 0x1544857f9c8d2b83e |+| 0x15f31d86ccc1a3e1c |+| 0x16a1b58dfcf87d5b6 |+| 0x17504d952d31b7f0c |+| 0x17fee59c5d6d53a1e |+| 0x18ad7da38dab506ec |+| 0x195c15aabdebae576 |+| 0x1a0aadb1ee2e6d5bc |+| 0x1ab945b91e738d7be |+| 0x1b67ddc04ebb0eb7c |+| 0x1c1675c77f04f10f6 |+| 0x1cc50dceaf513482c |+| 0x1d73a5d5df9fd911e |+| 0x1e223ddd0ff0debcc |+| 0x1ed0d5e4404445836 |+| 0x1f7f6deb709a0d65c |+| done
private theorem cost_8_4 : Band 4 49 8 4 :=
  0x46105cf3faf363e5 |+| 0x460a702975ff26fb |+| 0x4604835ef10c60e7 |+| 0x45fe96946c1b11a9 |+| 0x45f8a9c9e72b3941 |+| 0x5189878d4b32355d |+| 0x5d1a6550af826745 |+| 0x68ab4314141bcef9 |+| 0x743c20d778fe6c79 |+| 0x7fccfe9ade2a3fc5 |+| 0x8b5ddc5e439f48dd |+| 0x96eeba21a95d87c1 |+| 0xa27f97e50f64fc71 |+| 0xae1075a875b5a6ed |+| 0xb9a1536bdc4f8735 |+| 0xc532312f43329d49 |+| 0xd0c30ef2aa5ee929 |+| 0xdc53ecb611d46ad5 |+| 0xe7e4ca797993224d |+| 0xf375a83ce19b0f91 |+| 0xff06860049ec32a1 |+| 0x10a9763c3b2868b7d |+| 0x1162841871b6a1a25 |+| 0x121b91f4a8496de99 |+| 0x12d49fd0dee0cd8d9 |+| 0x138dadad157cc08e5 |+| 0x1446bb894c1d46ebd |+| 0x14ffc96582c260a61 |+| 0x15b8d741b96c0dbd1 |+| 0x1671e51df01a4e30d |+| 0x172af2fa26cd22015 |+| 0x17e400d65d84892e9 |+| 0x189d0eb2944083b89 |+| 0x19561c8ecb01119f5 |+| 0x1a0f2a6b01c632e2d |+| 0x1ac83847388fe7831 |+| 0x1b8146236f5e2f801 |+| 0x1c3a53ffa6310ad9d |+| 0x1cf361dbdd0879905 |+| 0x1dac6fb813e47ba39 |+| 0x1e657d944ac511139 |+| 0x1f1e8b7081aa39e05 |+| 0x1fd7994cb893f609d |+| 0x2090a728ef8245901 |+| 0x2149b505267528731 |+| done
private theorem cost_9_0 : Band 9 47 9 0 :=
  0x198c2eefdf35ccf0 |+| 0x198643b0eea53aa9 |+| 0x19805871fe17960e |+| 0x197a6d330d8cdf1f |+| 0x197481f41d0515dc |+| 0x196e96b52c803a45 |+| 0x1968ab763bfe4c5a |+| 0x1962c0374b7f4c1b |+| 0x195cd4f85b033988 |+| 0x1956e9b96a8a14a1 |+| 0x1950fe7a7a13dd66 |+| 0x194b133b89a093d7 |+| 0x194527fc993037f4 |+| 0x193f3cbda8c2c9bd |+| 0x1939517eb8584932 |+| 0x1933663fc7f0b653 |+| 0x192d7b00d78c1120 |+| 0x19278fc1e72a5999 |+| 0x1921a482f6cb8fbe |+| 0x191bb944066fb38f |+| 0x1915ce051616c50c |+| 0x190fe2c625c0c435 |+| 0x1909f787356db10a |+| 0x19040c48451d8b8b |+| 0x18fe210954d053b8 |+| 0x18f835ca64860991 |+| 0x18f24a8b743ead16 |+| 0x18ec5f4c83fa3e47 |+| 0x18e6740d93b8bd24 |+| 0x18e088cea37a29ad |+| 0x18da9d8fb33e83e2 |+| 0x18d4b250c305cbc3 |+| 0x18cec711d2d00150 |+| 0x18c8dbd2e29d2489 |+| 0x18c2f093f26d356e |+| 0x18bd0555024033ff |+| 0x18b71a161216203c |+| 0x18b12ed721eefa25 |+| done
private theorem cost_9_1 : Band 8 47 9 1 :=
  0x2d618506302bd3dd |+| 0x2d5b996e7ef4ec33 |+| 0x31ee3fc04b0c1057 |+| 0x3680e61217262227 |+| 0x3b138c63e34321a3 |+| 0x3fa632b5af630ecb |+| 0x4438d9077b85e99f |+| 0x48cb7f5947abb21f |+| 0x4d5e25ab13d4684b |+| 0x51f0cbfce0000c23 |+| 0x5683724eac2e9da7 |+| 0x5b1618a078601cd7 |+| 0x5fa8bef2449489b3 |+| 0x643b654410cbe43b |+| 0x68ce0b95dd062c6f |+| 0x6d60b1e7a943624f |+| 0x71f35839758385db |+| 0x7685fe8b41c69713 |+| 0x7b18a4dd0e0c95f7 |+| 0x7fab4b2eda558287 |+| 0x843df180a6a15cc3 |+| 0x88d097d272f024ab |+| 0x8d633e243f41da3f |+| 0x91f5e4760b967d7f |+| 0x96888ac7d7ee0e6b |+| 0x9b1b3119a4488d03 |+| 0x9fadd76b70a5f947 |+| 0xa4407dbd3d065337 |+| 0xa8d3240f09699ad3 |+| 0xad65ca60d5cfd01b |+| 0xb1f870b2a238f30f |+| 0xb68b17046ea503af |+| 0xbb1dbd563b1401fb |+| 0xbfb063a80785edf3 |+| 0xc44309f9d3fac797 |+| 0xc8d5b04ba0728ee7 |+| 0xcd68569d6ced43e3 |+| 0xd1fafcef396ae68b |+| 0xd68da34105eb76df |+| done
private theorem cost_9_2 : Band 7 47 9 2 :=
  0x44bd8f9eb5f47f21 |+| 0x44b7a40704bc20a1 |+| 0x44b1b86f538538f7 |+| 0x4ea7cb327c4fcecb |+| 0x589dddf5a52908fb |+| 0x6293f0b8ce10e787 |+| 0x6c8a037bf7076a6f |+| 0x7680163f200c91b3 |+| 0x8076290249205d53 |+| 0x8a6c3bc57242cd4f |+| 0x94624e889b73e1a7 |+| 0x9e58614bc4b39a5b |+| 0xa84e740eee01f76b |+| 0xb24486d2175ef8d7 |+| 0xbc3a999540ca9e9f |+| 0xc630ac586a44e8c3 |+| 0xd026bf1b93cdd743 |+| 0xda1cd1debd656a1f |+| 0xe412e4a1e70ba157 |+| 0xee08f76510c07ceb |+| 0xf7ff0a283a83fcdb |+| 0x101f51ceb64562127 |+| 0x10beb2fae8e36e9cf |+| 0x115e14271b82656d3 |+| 0x11fd75534e2246833 |+| 0x129cd67f80c311def |+| 0x133c37abb364c7807 |+| 0x13db98d7e6076767b |+| 0x147afa0418aaf194b |+| 0x151a5b304b4f66077 |+| 0x15b9bc5c7df4c4bff |+| 0x16591d88b09b0dbe3 |+| 0x16f87eb4e34241023 |+| 0x1797dfe115ea5e8bf |+| 0x1837410d4893665b7 |+| 0x18d6a2397b3d5870b |+| 0x19760365ade834cbb |+| 0x1a156491e093fb6c7 |+| 0x1ab4c5be1340ac52f |+| 0x1b5426ea45ee477f3 |+| done
private theorem cost_9_3 : Band 6 47 9 3 :=
  0x53dbed84aec18d84 |+| 0x53d601ecfd87b82e |+| 0x53d016554c4f59ae |+| 0x53ca2abd9b187204 |+| 0x613cd0ca79b790aa |+| 0x6eaf76d7587cc10c |+| 0x7c221ce43768032a |+| 0x8994c2f116795704 |+| 0x970768fdf5b0bc9a |+| 0xa47a0f0ad50e33ec |+| 0xb1ecb517b491bcfa |+| 0xbf5f5b24943b57c4 |+| 0xccd20131740b044a |+| 0xda44a73e5400c28c |+| 0xe7b74d4b341c928a |+| 0xf529f358145e7444 |+| 0x1029c9964f4c667ba |+| 0x1100f3f71d5546cec |+| 0x11d81e57eb60883da |+| 0x12af48b8b96e2ac84 |+| 0x13867319877e2e6ea |+| 0x145d9d7a55909330c |+| 0x1534c7db23a5590ea |+| 0x160bf23bf1bc80084 |+| 0x16e31c9cbfd6081da |+| 0x17ba46fd8df1f14ec |+| 0x1891715e5c103b9ba |+| 0x19689bbf2a30e7044 |+| 0x1a3fc61ff853f388a |+| 0x1b16f080c6796128c |+| 0x1bee1ae194a12fe4a |+| 0x1cc5454262cb5fbc4 |+| 0x1d9c6fa330f7f0afa |+| 0x1e739a03ff26e2bec |+| 0x1f4ac464cd5835e9a |+| 0x2021eec59b8bea304 |+| 0x20f9192669c1ff92a |+| 0x21d0438737fa7610c |+| 0x22a76de806354daaa |+| 0x237e9848d47286604 |+| 0x2455c2a9a2b22031a |+| done
private theorem cost_9_4 : Band 5 47 9 4 :=
  0x5abb7322177429c3 |+| 0x5ab5879713fe0b0b |+| 0x5aaf9c0c10896329 |+| 0x5aa9b0810d16321d |+| 0x5aa3c4f609a477e7 |+| 0x69ac2429ec55036f |+| 0x78b4835dcf4ec4c3 |+| 0x87bce291b291bbe3 |+| 0x96c541c5961de8cf |+| 0xa5cda0f979f34b87 |+| 0xb4d6002d5e11e40b |+| 0xc3de5f614279b25b |+| 0xd2e6be95272ab677 |+| 0xe1ef1dc90c24f05f |+| 0xf0f77cfcf1686013 |+| 0xffffdc30d6f50593 |+| 0x10f083b64bccae0df |+| 0x11e109a98a2e9f1f7 |+| 0x12d18f9cc895238db |+| 0x13c2159007003b58b |+| 0x14b29b83456fe6807 |+| 0x15a3217683e42504f |+| 0x1693a769c25cf6e63 |+| 0x17842d5d00da5c243 |+| 0x1874b3503f5c54bef |+| 0x196539437de2e0b67 |+| 0x1a55bf36bc6e000ab |+| 0x1b464529fafdb2bbb |+| 0x1c36cb1d3991f8c97 |+| 0x1d275110782ad233f |+| 0x1e17d703b6c83efb3 |+| 0x1f085cf6f56a3f1f3 |+| 0x1ff8e2ea3410d29ff |+| 0x20e968dd72bbf97d7 |+| 0x21d9eed0b16bb3b7b |+| 0x22ca74c3f020014eb |+| 0x23bafab72ed8e2427 |+| 0x24ab80aa6d965692f |+| 0x259c069dac585e403 |+| 0x268c8c90eb1ef94a3 |+| 0x277d128429ea27b0f |+| 0x286d987768b9e9747 |+| done
private theorem cost_10_0 : Band 10 44 10 0 :=
  0x19691740f947ab6f |+| 0x19632d650a645b3c |+| 0x195d43891b83f8b5 |+| 0x195759ad2ca683da |+| 0x19516fd13dcbfcab |+| 0x194b85f54ef46328 |+| 0x19459c19601fb751 |+| 0x193fb23d714df926 |+| 0x1939c861827f28a7 |+| 0x1933de8593b345d4 |+| 0x192df4a9a4ea50ad |+| 0x19280acdb6244932 |+| 0x192220f1c7612f63 |+| 0x191c3715d8a10340 |+| 0x19164d39e9e3c4c9 |+| 0x1910635dfb2973fe |+| 0x190a79820c7210df |+| 0x19048fa61dbd9b6c |+| 0x18fea5ca2f0c13a5 |+| 0x18f8bbee405d798a |+| 0x18f2d21251b1cd1b |+| 0x18ece83663090e58 |+| 0x18e6fe5a74633d41 |+| 0x18e1147e85c059d6 |+| 0x18db2aa297206417 |+| 0x18d540c6a8835c04 |+| 0x18cf56eab9e9419d |+| 0x18c96d0ecb5214e2 |+| 0x18c38332dcbdd5d3 |+| 0x18bd9956ee2c8470 |+| 0x18b7af7aff9e20b9 |+| 0x18b1c59f1112aaae |+| 0x18abdbc3228a224f |+| 0x18a5f1e73404879c |+| done
private theorem cost_10_1 : Band 9 44 10 1 :=
  0x3297b42a493590e1 |+| 0x3291c9eb75072251 |+| 0x37c6baa519f20d01 |+| 0x3cfbab5ebedfe55d |+| 0x42309c1863d0ab65 |+| 0x47658cd208c45f19 |+| 0x4c9a7d8badbb0079 |+| 0x51cf6e4552b48f85 |+| 0x57045efef7b10c3d |+| 0x5c394fb89cb076a1 |+| 0x616e407241b2ceb1 |+| 0x66a3312be6b8146d |+| 0x6bd821e58bc047d5 |+| 0x710d129f30cb68e9 |+| 0x76420358d5d977a9 |+| 0x7b76f4127aea7415 |+| 0x80abe4cc1ffe5e2d |+| 0x85e0d585c51535f1 |+| 0x8b15c63f6a2efb61 |+| 0x904ab6f90f4bae7d |+| 0x957fa7b2b46b4f45 |+| 0x9ab4986c598dddb9 |+| 0x9fe98925feb359d9 |+| 0xa51e79dfa3dbc3a5 |+| 0xaa536a9949071b1d |+| 0xaf885b52ee356041 |+| 0xb4bd4c0c93669311 |+| 0xb9f23cc6389ab38d |+| 0xbf272d7fddd1c1b5 |+| 0xc45c1e39830bbd89 |+| 0xc9910ef32848a709 |+| 0xcec5ffaccd887e35 |+| 0xd3faf06672cb430d |+| 0xd92fe1201810f591 |+| 0xde64d1d9bd5995c1 |+| done
private theorem cost_10_2 : Band 8 44 10 2 :=
  0x513e04d078de7a63 |+| 0x51381a91a4ae94fd |+| 0x51323052d080266d |+| 0x5cbdfafaf06e5325 |+| 0x6849c5a3106b2439 |+| 0x73d5904b307699a9 |+| 0x7f615af35090b375 |+| 0x8aed259b70b9719d |+| 0x9678f04390f0d421 |+| 0xa204baebb136db01 |+| 0xad908593d18b863d |+| 0xb91c503bf1eed5d5 |+| 0xc4a81ae41260c9c9 |+| 0xd033e58c32e16219 |+| 0xdbbfb03453709ec5 |+| 0xe74b7adc740e7fcd |+| 0xf2d7458494bb0531 |+| 0xfe63102cb5762ef1 |+| 0x109eedad4d63ffd0d |+| 0x1157aa57cf7186f85 |+| 0x12106702517ff8659 |+| 0x12c923acd38f54189 |+| 0x1381e057559f9a115 |+| 0x143a9d01d7b0ca4fd |+| 0x14f359ac59c2e4d41 |+| 0x15ac1656dbd5e99e1 |+| 0x1664d3015de9d8add |+| 0x171d8fabdffeb2035 |+| 0x17d64c566214759e9 |+| 0x188f0900e42b237f9 |+| 0x1947c5ab6642bba65 |+| 0x1a008255e85b3e12d |+| 0x1ab93f006a74aac51 |+| 0x1b71fbaaec8f01bd1 |+| 0x1c2ab8556eaa42fad |+| 0x1ce374fff0c66e7e5 |+| done
private theorem cost_10_3 : Band 7 44 10 3 :=
  0x66b33dc601c96c32 |+| 0x66ad53872d980ff6 |+| 0x66a7694859682a90 |+| 0x66a17f098539bc00 |+| 0x769d4ac99e7289b2 |+| 0x86991689b7d16920 |+| 0x9694e249d1565a4a |+| 0xa690ae09eb015d30 |+| 0xb68c79ca04d271d2 |+| 0xc688458a1ec99830 |+| 0xd684114a38e6d04a |+| 0xe67fdd0a532a1a20 |+| 0xf67ba8ca6d9375b2 |+| 0x10677748a8822e300 |+| 0x11673404aa2d8620a |+| 0x1266f0c0abdb3f2d0 |+| 0x1366ad7cad8b59552 |+| 0x14666a38af3dd4990 |+| 0x156626f4b0f2b0f8a |+| 0x1665e3b0b2a9ee740 |+| 0x1765a06cb4638d0b2 |+| 0x18655d28b61f8cbe0 |+| 0x196519e4b7dded8ca |+| 0x1a64d6a0b99eaf770 |+| 0x1b64935cbb61d27d2 |+| 0x1c645018bd27569f0 |+| 0x1d640cd4beef3bdca |+| 0x1e63c990c0b982360 |+| 0x1f63864cc28629ab2 |+| 0x20634308c455323c0 |+| 0x2162ffc4c6269be8a |+| 0x2262bc80c7fa66b10 |+| 0x2362793cc9d092952 |+| 0x246235f8cba91f950 |+| 0x2561f2b4cd840db0a |+| 0x2661af70cf615ce80 |+| 0x27616c2cd1410d3b2 |+| done
private theorem cost_10_4 : Band 6 44 10 4 :=
  0x72f759ebe3eedb29 |+| 0x72f16fad0fbc0817 |+| 0x72eb856e3b8aabdb |+| 0x72e59b2f675ac675 |+| 0x72dfb0f0932c57e5 |+| 0x8564a3ea6b4dc4fd |+| 0x97e996e443b867e1 |+| 0xaa6e89de1c6c4091 |+| 0xbcf37cd7f5694f0d |+| 0xcf786fd1ceaf9355 |+| 0xe1fd62cba83f0d69 |+| 0xf48255c58217bd49 |+| 0x1070748bf5c39a2f5 |+| 0x1198c3bb936a4be6d |+| 0x12c112eb311590fb1 |+| 0x13e9621acec5696c1 |+| 0x1511b14a6c79d539d |+| 0x163a007a0a32d4645 |+| 0x17624fa9a7f066eb9 |+| 0x188a9ed945b28ccf9 |+| 0x19b2ee08e37946105 |+| 0x1adb3d38814492add |+| 0x1c038c681f1472a81 |+| 0x1d2bdb97bce8e5ff1 |+| 0x1e542ac75ac1ecb2d |+| 0x1f7c79f6f89f86c35 |+| 0x20a4c9269681b4309 |+| 0x21cd1856346874fa9 |+| 0x22f56785d253c9215 |+| 0x241db6b57043b0a4d |+| 0x254605e50e382b851 |+| 0x266e5514ac3139c21 |+| 0x2796a4444a2edb5bd |+| 0x28bef373e83110525 |+| 0x29e742a38637d8a59 |+| 0x2b0f91d3244334559 |+| 0x2c37e102c25323625 |+| 0x2d6030326067a5cbd |+| done
private theorem cost_10_5 : Band 5 44 10 5 :=
  0x76228568bbb82e40 |+| 0x761c9b36954911cc |+| 0x7616b1046edb6c2e |+| 0x7610c6d2486f3d66 |+| 0x760adca022048574 |+| 0x7604f26dfb9b4458 |+| 0x893144255fa95bfe |+| 0x9c5d95dcc42f8430 |+| 0xaf89e794292dbcee |+| 0xc2b6394b8ea40638 |+| 0xd5e28b02f492600e |+| 0xe90edcba5af8ca70 |+| 0xfc3b2e71c1d7455e |+| 0x10f678029292dd0d8 |+| 0x12293d1e090fc6cde |+| 0x135c02397f9431970 |+| 0x148ec754f6201d68e |+| 0x15c18c706cb38a438 |+| 0x16f4518be34e7826e |+| 0x182716a759f0e7130 |+| 0x1959dbc2d09ad707e |+| 0x1a8ca0de474c48058 |+| 0x1bbf65f9be053a0be |+| 0x1cf22b1534c5ad1b0 |+| 0x1e24f030ab8da132e |+| 0x1f57b54c225d16538 |+| 0x208a7a6799340c7ce |+| 0x21bd3f83101283af0 |+| 0x22f0049e86f87be9e |+| 0x2422c9b9fde5f52d8 |+| 0x25558ed574daef79e |+| 0x268853f0ebd76acf0 |+| 0x27bb190c62db672ce |+| 0x28edde27d9e6e4938 |+| 0x2a20a34350f9e302e |+| 0x2b53685ec814627b0 |+| 0x2c862d7a3f3662fbe |+| 0x2db8f295b65fe4858 |+| 0x2eebb7b12d90e717e |+| done
private theorem cost_11_0 : Band 11 41 11 0 :=
  0x1947373b2aadfb32 |+| 0x19414ea8e1ed922b |+| 0x193b6616993016d0 |+| 0x19357d8450758921 |+| 0x192f94f207bde91e |+| 0x1929ac5fbf0936c7 |+| 0x1923c3cd7657721c |+| 0x191ddb3b2da89b1d |+| 0x1917f2a8e4fcb1ca |+| 0x19120a169c53b623 |+| 0x190c218453ada828 |+| 0x190638f20b0a87d9 |+| 0x1900505fc26a5536 |+| 0x18fa67cd79cd103f |+| 0x18f47f3b3132b8f4 |+| 0x18ee96a8e89b4f55 |+| 0x18e8ae16a006d362 |+| 0x18e2c5845775451b |+| 0x18dcdcf20ee6a480 |+| 0x18d6f45fc65af191 |+| 0x18d10bcd7dd22c4e |+| 0x18cb233b354c54b7 |+| 0x18c53aa8ecc96acc |+| 0x18bf5216a4496e8d |+| 0x18b969845bcc5ffa |+| 0x18b380f213523f13 |+| 0x18ad985fcadb0bd8 |+| 0x18a7afcd8266c649 |+| 0x18a1c73b39f56e66 |+| 0x189bdea8f187042f |+| done
private theorem cost_11_1 : Band 10 41 11 1 :=
  0x38716415ac449e89 |+| 0x386b7b1659944e2b |+| 0x3e42b61e7bc8a47f |+| 0x4419f1269dffe87f |+| 0x49f12c2ec03a1a2b |+| 0x4fc86736e2773983 |+| 0x559fa23f04b74687 |+| 0x5b76dd4726fa4137 |+| 0x614e184f49402993 |+| 0x672553576b88ff9b |+| 0x6cfc8e5f8dd4c34f |+| 0x72d3c967b02374af |+| 0x78ab046fd27513bb |+| 0x7e823f77f4c9a073 |+| 0x84597a8017211ad7 |+| 0x8a30b588397b82e7 |+| 0x9007f0905bd8d8a3 |+| 0x95df2b987e391c0b |+| 0x9bb666a0a09c4d1f |+| 0xa18da1a8c3026bdf |+| 0xa764dcb0e56b784b |+| 0xad3c17b907d77263 |+| 0xb31352c12a465a27 |+| 0xb8ea8dc94cb82f97 |+| 0xbec1c8d16f2cf2b3 |+| 0xc49903d991a4a37b |+| 0xca703ee1b41f41ef |+| 0xd04779e9d69cce0f |+| 0xd61eb4f1f91d47db |+| 0xdbf5effa1ba0af53 |+| 0xe1cd2b023e270477 |+| done
private theorem cost_11_2 : Band 9 41 11 2 :=
  0x5f55685fffa7f189 |+| 0x5f4f7f60acf62a55 |+| 0x5f4996615a45d9f7 |+| 0x6c6b18d515cd42ab |+| 0x798c9b48d1634fbb |+| 0x86ae1dbc8d080127 |+| 0x93cfa03048bb56ef |+| 0xa0f122a4047d5113 |+| 0xae12a517c04def93 |+| 0xbb34278b7c2d326f |+| 0xc855a9ff381b19a7 |+| 0xd5772c72f417a53b |+| 0xe298aee6b022d52b |+| 0xefba315a6c3ca977 |+| 0xfcdbb3ce2865221f |+| 0x109fd3641e49c3f23 |+| 0x1171eb8b5a0e20083 |+| 0x124403b295d36663f |+| 0x13161bd9d19997057 |+| 0x13e834010d60b1ecb |+| 0x14ba4c284928b719b |+| 0x158c644f84f1a68c7 |+| 0x165e7c76c0bb8044f |+| 0x1730949dfc8644433 |+| 0x1802acc53851f2873 |+| 0x18d4c4ec741e8b10f |+| 0x19a6dd13afec0de07 |+| 0x1a78f53aebba7af5b |+| 0x1b4b0d622789d250b |+| 0x1c1d2589635a13f17 |+| 0x1cef3db09f2b3fd7f |+| 0x1dc155d7dafd56043 |+| done
private theorem cost_11_3 : Band 8 41 11 3 :=
  0x7c14ea4cb7b139d4 |+| 0x7c0f014d64fdfbca |+| 0x7c09184e124c3496 |+| 0x7c032f4ebf9be438 |+| 0x8e8820a8b7e4060e |+| 0xa10d1202b05239a0 |+| 0xb392035ca8e67eee |+| 0xc616f4b6a1a0d5f8 |+| 0xd89be6109a813ebe |+| 0xeb20d76a9387b940 |+| 0xfda5c8c48cb4457e |+| 0x1102aba1e8606e378 |+| 0x122afab787f7f932e |+| 0x135349cd2791e54a0 |+| 0x147b98e2c72e327ce |+| 0x15a3e7f866cce0cb8 |+| 0x16cc370e066df035e |+| 0x17f48623a61160bc0 |+| 0x191cd53945b7325de |+| 0x1a45244ee55f651b8 |+| 0x1b6d73648509f8f4e |+| 0x1c95c27a24b6edea0 |+| 0x1dbe118fc46643fae |+| 0x1ee660a56417fb278 |+| 0x200eafbb03cc136fe |+| 0x2136fed0a3828cd40 |+| 0x225f4de6433b6753e |+| 0x23879cfbe2f6a2ef8 |+| 0x24afec1182b43fa6e |+| 0x25d83b2722743d7a0 |+| 0x27008a3cc2369c68e |+| 0x2828d95261fb5c738 |+| 0x2951286801c27d99e |+| done
private theorem cost_11_4 : Band 7 41 11 4 :=
  0x8eafe438f7fab793 |+| 0x8ea9fb39a54602b3 |+| 0x8ea4123a5292c4a9 |+| 0x8e9e293affe0fd75 |+| 0x8e98403bad30ad17 |+| 0xa499c6eeccfdce4b |+| 0xba9b4da1ed14254b |+| 0xd09cd4550d73b217 |+| 0xe69e5b082e1c74af |+| 0xfc9fe1bb4f0e6d13 |+| 0x112a1686e70499b43 |+| 0x128a2ef2191cdff3f |+| 0x13ea475d4b39b9907 |+| 0x154a5fc87d5b2689b |+| 0x16aa7833af8126dfb |+| 0x180a909ee1abba927 |+| 0x196aa90a13dae1a1f |+| 0x1acac175460e9c0e3 |+| 0x1c2ad9e07846e9d73 |+| 0x1d8af24baa83cafcf |+| 0x1eeb0ab6dcc53f7f7 |+| 0x204b23220f0b475eb |+| 0x21ab3b8d4155e29ab |+| 0x230b53f873a511337 |+| 0x246b6c63a5f8d328f |+| 0x25cb84ced851287b3 |+| 0x272b9d3a0aae112a3 |+| 0x288bb5a53d0f8d35f |+| 0x29ebce106f759c9e7 |+| 0x2b4be67ba1e03f63b |+| 0x2cabfee6d44f7585b |+| 0x2e0c175206c33f047 |+| 0x2f6c2fbd393b9bdff |+| 0x30cc48286bb88c183 |+| done
private theorem cost_11_5 : Band 6 41 11 5 :=
  0x972529eefc54ca2a |+| 0x971f40fc5763cbe8 |+| 0x97195809b274447c |+| 0x97136f170d8633e6 |+| 0x970d862468999a26 |+| 0x97079d31c3ae773c |+| 0xae9edeca3428c616 |+| 0xc6362062a51b257c |+| 0xddcd61fb1685956e |+| 0xf564a393886815ec |+| 0x10cfbe52bfac2a6f6 |+| 0x1249326c46d95488c |+| 0x13c2a685ce0dffaae |+| 0x153c1a9f554a2bd5c |+| 0x16b58eb8dc8dd9096 |+| 0x182f02d263d90745c |+| 0x19a876ebeb2bb68ae |+| 0x1b21eb057285e6d8c |+| 0x1c9b5f1ef9e7982f6 |+| 0x1e14d3388150ca8ec |+| 0x1f8e475208c17df6e |+| 0x2107bb6b9039b267c |+| 0x22812f8517b967e16 |+| 0x23faa39e9f409e63c |+| 0x257417b826cf55eee |+| 0x26ed8bd1ae658e82c |+| 0x2866ffeb3603481f6 |+| 0x29e07404bda882c4c |+| 0x2b59e81e45553e72e |+| 0x2cd35c37cd097b29c |+| 0x2e4cd05154c538e96 |+| 0x2fc6446adc8877b1c |+| 0x313fb88464533782e |+| 0x32b92c9dec25785cc |+| 0x3432a0b773ff3a3f6 |+| done
private theorem cost_12_0 : Band 12 36 12 0 :=
  0x1924294b74e63a19 |+| 0x191e421c2dd31326 |+| 0x19185aece6c2d9df |+| 0x191273bd9fb58e44 |+| 0x190c8c8e58ab3055 |+| 0x1906a55f11a3c012 |+| 0x1900be2fca9f3d7b |+| 0x18fad700839da890 |+| 0x18f4efd13c9f0151 |+| 0x18ef08a1f5a347be |+| 0x18e92172aeaa7bd7 |+| 0x18e33a4367b49d9c |+| 0x18dd531420c1ad0d |+| 0x18d76be4d9d1aa2a |+| 0x18d184b592e494f3 |+| 0x18cb9d864bfa6d68 |+| 0x18c5b65705133389 |+| 0x18bfcf27be2ee756 |+| 0x18b9e7f8774d88cf |+| 0x18b400c9306f17f4 |+| 0x18ae1999e99394c5 |+| 0x18a8326aa2baff42 |+| 0x18a24b3b5be5576b |+| 0x189c640c15129d40 |+| done
private theorem cost_12_1 : Band 11 36 12 1 :=
  0x3eec2f02a3c1c4e5 |+| 0x3ee6475c2e19eda1 |+| 0x455fcccc29220a81 |+| 0x4bd9523c242d150d |+| 0x5252d7ac1f3b0d45 |+| 0x58cc5d1c1a4bf329 |+| 0x5f45e28c155fc6b9 |+| 0x65bf67fc107687f5 |+| 0x6c38ed6c0b9036dd |+| 0x72b272dc06acd371 |+| 0x792bf84c01cc5db1 |+| 0x7fa57dbbfceed59d |+| 0x861f032bf8143b35 |+| 0x8c98889bf33c8e79 |+| 0x93120e0bee67cf69 |+| 0x998b937be995fe05 |+| 0xa00518ebe4c71a4d |+| 0xa67e9e5bdffb2441 |+| 0xacf823cbdb321be1 |+| 0xb371a93bd66c012d |+| 0xb9eb2eabd1a8d425 |+| 0xc064b41bcce894c9 |+| 0xc6de398bc82b4319 |+| 0xcd57befbc370df15 |+| 0xd3d1446bbeb968bd |+| done
private theorem cost_12_2 : Band 10 36 12 2 :=
  0x6f015454dda4f6d3 |+| 0x6efb6cae67fba8b9 |+| 0x6ef58507f253d175 |+| 0x7dacbf60a4fed10d |+| 0x8c63f9b957b87501 |+| 0x9b1b34120a80bd51 |+| 0xa9d26e6abd57a9fd |+| 0xb889a8c3703d3b05 |+| 0xc740e31c23317069 |+| 0xd5f81d74d6344a29 |+| 0xe4af57cd8945c845 |+| 0xf36692263c65eabd |+| 0x1021dcc7eef94b191 |+| 0x110d506d7a2d21cc1 |+| 0x11f8c4130561e2c4d |+| 0x12e437b890978e035 |+| 0x13cfab5e1bce23879 |+| 0x14bb1f03a705a3519 |+| 0x15a692a9323e0d615 |+| 0x1692064ebd7761b6d |+| 0x177d79f448b1a0521 |+| 0x1868ed99d3ecc9331 |+| 0x1954613f5f28dc59d |+| 0x1a3fd4e4ea65d9c65 |+| 0x1b2b488a75a3c1789 |+| 0x1c16bc3000e293709 |+| done
private theorem cost_12_3 : Band 9 36 12 3 :=
  0x93fe8cedacb852da |+| 0x93f8a547370d8dea |+| 0x93f2bda0c1643fd0 |+| 0x93ecd5fa4bbc688c |+| 0xa8faed077e9e396e |+| 0xbe090414b1a61c0c |+| 0xd3171b21e4d41066 |+| 0xe825322f1828167c |+| 0xfd33493c4ba22e4e |+| 0x1124160497f4257dc |+| 0x1274f7756b3089326 |+| 0x13c5d8e63e6f4e02c |+| 0x1516ba5711b073eee |+| 0x16679bc7e4f3faf6c |+| 0x17b87d38b839e31a6 |+| 0x19095ea98b822c59c |+| 0x1a5a401a5eccd6b4e |+| 0x1bab218b3219e22bc |+| 0x1cfc02fc05694ebe6 |+| 0x1e4ce46cd8bb1c6cc |+| 0x1f9dc5ddac0f4b36e |+| 0x20eea74e7f65db1cc |+| 0x223f88bf52becc1e6 |+| 0x23906a30261a1e3bc |+| 0x24e14ba0f977d174e |+| 0x26322d11ccd7e5c9c |+| 0x27830e82a03a5b3a6 |+| done
private theorem cost_12_4 : Band 8 36 12 4 :=
  0xade3d2a65837e471 |+| 0xadddeaffe28ba8ab |+| 0xadd803596ce0e3bb |+| 0xadd21bb2f73795a1 |+| 0xadcc340c818fbe5d |+| 0xc74a4e924492ee95 |+| 0xe0c8691807df5499 |+| 0xfa46839dcb74f069 |+| 0x113c49e238f53c205 |+| 0x12d42b8a9537bc96d |+| 0x146c0d32f17ed06a1 |+| 0x1603eedb4dca779a1 |+| 0x179bd083aa1ab226d |+| 0x1933b22c066f80105 |+| 0x1acb93d462c8e1569 |+| 0x1c63757cbf26d5f99 |+| 0x1dfb57251b895df95 |+| 0x1f9338cd77f07955d |+| 0x212b1a75d45c280f1 |+| 0x22c2fc1e30cc6a251 |+| 0x245addc68d413f97d |+| 0x25f2bf6ee9baa8675 |+| 0x278aa1174638a4939 |+| 0x292282bfa2bb341c9 |+| 0x2aba6467ff4257025 |+| 0x2c5246105bce0d44d |+| 0x2dea27b8b85e56e41 |+| 0x2f82096114f333e01 |+| done
private theorem cost_12_5 : Band 7 36 12 5 :=
  0xbcb11fca43b01e14 |+| 0xbcab3823ce026b78 |+| 0xbca5507d58562fb2 |+| 0xbc9f68d6e2ab6ac2 |+| 0xbc9981306d021ca8 |+| 0xbc939989f75a4564 |+| 0xd89add58eb081d96 |+| 0xf4a22127df2e0654 |+| 0x110a964f6d3cbff9e |+| 0x12cb0a8c5c8e20974 |+| 0x148b7ec94be7023d6 |+| 0x164bf3063b4764ec4 |+| 0x180c67432aaf48a3e |+| 0x19ccdb801a1ead644 |+| 0x1b8d4fbd0995932d6 |+| 0x1d4dc3f9f913f9ff4 |+| 0x1f0e3836e899e1d9e |+| 0x20ceac73d8274abd4 |+| 0x228f20b0c7bc34a96 |+| 0x244f94edb7589f9e4 |+| 0x2610092aa6fc8b9be |+| 0x27d07d6796a7f8a24 |+| 0x2990f1a4865ae6b16 |+| 0x2b5165e1761555c94 |+| 0x2d11da1e65d745e9e |+| 0x2ed24e5b55a0b7134 |+| 0x3092c2984571a9456 |+| 0x325336d5354a1c804 |+| 0x3413ab12252a10c3e |+| done
private theorem cost_12_6 : Band 6 36 12 6 :=
  0xc083b1d5652b4603 |+| 0xc07dca3b9d414a05 |+| 0xc077e2a1d558c4dd |+| 0xc071fb080d71b68b |+| 0xc06c136e458c1f0f |+| 0xc0662bd47da7fe69 |+| 0xc060443ab5c55499 |+| 0xdd0ee885820d2a25 |+| 0xf9bd8cd04f07a1ad |+| 0x1166c311b1cb4bb31 |+| 0x1331ad565eb1476b1 |+| 0x14fc979b0ba26d42d |+| 0x16c781dfb89ebd3a5 |+| 0x18926c2465a637519 |+| 0x1a5d566912b8db889 |+| 0x1c2840adbfd6a9df5 |+| 0x1df32af26cffa255d |+| 0x1fbe15371a33c4ec1 |+| 0x2188ff7bc77311a21 |+| 0x2353e9c074bd8877d |+| 0x251ed4052213296d5 |+| 0x26e9be49cf73f4829 |+| 0x28b4a88e7cdfe9b79 |+| 0x2a7f92d32a57090c5 |+| 0x2c4a7d17d7d95280d |+| 0x2e15675c8566c6151 |+| 0x2fe051a132ff63c91 |+| 0x31ab3be5e0a32b9cd |+| 0x3376262a8e521d905 |+| 0x3541106f3c0c39a39 |+| done
private theorem cost_13_0 : Band 13 31 13 0 :=
  0x190252eb7ae88f5c |+| 0x18fc6d05d9f84f95 |+| 0x18f68720390afd7a |+| 0x18f0a13a9820990b |+| 0x18eabb54f7392248 |+| 0x18e4d56f56549931 |+| 0x18deef89b572fdc6 |+| 0x18d909a414945007 |+| 0x18d323be73b88ff4 |+| 0x18cd3dd8d2dfbd8d |+| 0x18c757f33209d8d2 |+| 0x18c1720d9136e1c3 |+| 0x18bb8c27f066d860 |+| 0x18b5a6424f99bca9 |+| 0x18afc05caecf8e9e |+| 0x18a9da770e084e3f |+| 0x18a3f4916d43fb8c |+| 0x189e0eabcc829685 |+| done
private theorem cost_13_1 : Band 12 31 13 1 :=
  0x460a7a9d89b9e0fd |+| 0x46049436959027eb |+| 0x4d2063f50de1b06f |+| 0x543c33b38636269f |+| 0x5b580371fe8d8a7b |+| 0x6273d33076e7dc03 |+| 0x698fa2eeef451b37 |+| 0x70ab72ad67a54817 |+| 0x77c7426be00862a3 |+| 0x7ee3122a586e6adb |+| 0x85fee1e8d0d760bf |+| 0x8d1ab1a74943444f |+| 0x94368165c1b2158b |+| 0x9b5251243a23d473 |+| 0xa26e20e2b2988107 |+| 0xa989f0a12b101b47 |+| 0xb0a5c05fa38aa333 |+| 0xb7c1901e1c0818cb |+| 0xbedd5fdc94887c0f |+| done
private theorem cost_13_2 : Band 11 31 13 2 :=
  0x80442e8e23f71d19 |+| 0x803e48272fcbed31 |+| 0x803861c03ba2341f |+| 0x908553e489e66fb3 |+| 0xa0d24608d8394fa3 |+| 0xb11f382d269ad3ef |+| 0xc16c2a51750afc97 |+| 0xd1b91c75c389c99b |+| 0xe2060e9a12173afb |+| 0xf25300be60b350b7 |+| 0x1029ff2e2af5e0acf |+| 0x112ece506fe176943 |+| 0x12339d72b4cdf6c13 |+| 0x13386c94f9bb6133f |+| 0x143d3bb73ea9b5ec7 |+| 0x15420ad98398f4eab |+| 0x1646d9fbc8891e2eb |+| 0x174ba91e0d7a31b87 |+| 0x18507840526c2f87f |+| 0x19554762975f179d3 |+| done
private theorem cost_13_3 : Band 10 31 13 3 :=
  0xae728bbaa914ffec |+| 0xae6ca553b4e8592e |+| 0xae66beecc0bd2946 |+| 0xae60d885cc937034 |+| 0xc5f8152cde84953a |+| 0xdd8f51d3f09bcbfc |+| 0xf5268e7b02d9147a |+| 0x10cbdcb22153c6eb4 |+| 0x1245507c927c5daaa |+| 0x13bec44703a75585c |+| 0x1538381174d4ae7ca |+| 0x16b1abdbe604688f4 |+| 0x182b1fa6573683bda |+| 0x19a49370c86b0007c |+| 0x1b1e073b39a1dd6da |+| 0x1c977b05aadb1bef4 |+| 0x1e10eed01c16bb8ca |+| 0x1f8a629a8d54bc45c |+| 0x2103d664fe951e1aa |+| 0x227d4a2f6fd7e10b4 |+| 0x23f6bdf9e11d0517a |+| done
private theorem cost_13_4 : Band 9 31 13 4 :=
  0xd0958b7883f1603b |+| 0xd08fa5118fc342a7 |+| 0xd089beaa9b969be9 |+| 0xd083d843a76b6c01 |+| 0xd07df1dcb341b2ef |+| 0xed78a01bbdf09743 |+| 0x10a734e5ac8e8b163 |+| 0x1276dfc99d42a014f |+| 0x14468aad8dfb48707 |+| 0x161635917eb88428b |+| 0x17e5e0756f7a533db |+| 0x19b58b596040b5af7 |+| 0x1b85363d510bab7df |+| 0x1d54e12141db34a93 |+| 0x1f248c0532af51313 |+| 0x20f436e923880115f |+| 0x22c3e1cd146544577 |+| 0x24938cb105471af5b |+| 0x26633794f62d84f0b |+| 0x2832e278e71882487 |+| 0x2a028d5cd80812fcf |+| 0x2bd23840c8fc370e3 |+| done
private theorem cost_13_5 : Band 8 31 13 5 :=
  0xe6ad2799605f44ca |+| 0xe6a741326c2fb060 |+| 0xe6a15acb780192cc |+| 0xe69b746483d4ec0e |+| 0xe6958dfd8fa9bc26 |+| 0xe68fa7969b800314 |+| 0x10706ed8f649c372a |+| 0x1277e33882e307bcc |+| 0x147f57980f83cd0fa |+| 0x1686cbf79c2c136b4 |+| 0x188e405728dbdacfa |+| 0x1a95b4b6b593233cc |+| 0x1c9d29164251ecb2a |+| 0x1ea49d75cf1837314 |+| 0x20ac11d55be602b8a |+| 0x22b38634e8bb4f48c |+| 0x24bafa9475981ce1a |+| 0x26c26ef4027c6b834 |+| 0x28c9e3538f683b2da |+| 0x2ad157b31c5b8be0c |+| 0x2cd8cc12a9565d9ca |+| 0x2ee040723658b0614 |+| 0x30e7b4d1c362842ea |+| done
private theorem cost_13_6 : Band 7 31 13 6 :=
  0xf0b832f40acdc795 |+| 0xf0b24c99c461e9c9 |+| 0xf0ac663f7df782d3 |+| 0xf0a67fe5378e92b3 |+| 0xf0a0998af1271969 |+| 0xf09ab330aac116f5 |+| 0xf094ccd6645c8b57 |+| 0x112a1cfc3eff987af |+| 0x134aed2b17c492603 |+| 0x156bbd59f094b6653 |+| 0x178c8d88c9700489f |+| 0x19ad5db7a2567cce7 |+| 0x1bce2de67b481f32b |+| 0x1deefe155444ebb6b |+| 0x200fce442d4ce25a7 |+| 0x22309e730660031df |+| 0x24516ea1df7e4e013 |+| 0x26723ed0b8a7c3043 |+| 0x28930eff91dc6226f |+| 0x2ab3df2e6b1c2b697 |+| 0x2cd4af5d44671ecbb |+| 0x2ef57f8c1dbd3c4db |+| 0x31164fbaf71e83ef7 |+| 0x33371fe9d08af5b0f |+| done
private theorem cost_14_0 : Band 14 24 14 0 :=
  0x18df4ebaf5472eab |+| 0x18d96a38560430f8 |+| 0x18d385b5b6c420f1 |+| 0x18cda1331786fe96 |+| 0x18c7bcb0784cc9e7 |+| 0x18c1d82dd91582e4 |+| 0x18bbf3ab39e1298d |+| 0x18b60f289aafbde2 |+| 0x18b02aa5fb813fe3 |+| 0x18aa46235c55af90 |+| done
private theorem cost_14_1 : Band 13 24 14 1 :=
  0x4dc9e1535faa70b1 |+| 0x4dc3fc45488930b9 |+| 0x5582166b99ae7fc9 |+| 0x5d403091ead6bc85 |+| 0x64fe4ab83c01e6ed |+| 0x6cbc64de8d2fff01 |+| 0x747a7f04de6104c1 |+| 0x7c38992b2f94f82d |+| 0x83f6b35180cbd945 |+| 0x8bb4cd77d205a809 |+| 0x9372e79e23426479 |+| done
private theorem cost_14_2 : Band 12 24 14 2 :=
  0x931b91461d072c6b |+| 0x9315ac3805e4759d |+| 0x930fc729eec335a5 |+| 0xa4f27133342b081d |+| 0xb6d51b3c79a17ef1 |+| 0xc8b7c545bf269a21 |+| 0xda9a6f4f04ba59ad |+| 0xec7d19584a5cbd95 |+| 0xfe5fc361900dc5d9 |+| 0x110426d6ad5cd7279 |+| 0x1222517741b9bc375 |+| 0x13407c17d6178b8cd |+| done
private theorem cost_14_3 : Band 11 24 14 3 :=
  0xcb6e80bb401b534a |+| 0xcb689bad28f725a6 |+| 0xcb62b69f11d46ed8 |+| 0xcb5cd190fab32ee0 |+| 0xe57d33eb473e02f2 |+| 0xff9d964593eee8c0 |+| 0x119bdf89fe0c5e04a |+| 0x133de5afa2dc2e990 |+| 0x14dfebd547ae60492 |+| 0x1681f1faec82f3150 |+| 0x1823f8209159e6fca |+| 0x19c5fe4636333c000 |+| 0x1b68046bdb0ef21f2 |+| done
private theorem cost_14_4 : Band 10 24 14 4 :=
  0xf6c2a88457668761 |+| 0xf6bcc3764040e2e7 |+| 0xf6b6de68291cb543 |+| 0xf6b0f95a11f9fe75 |+| 0xf6ab144bfad8be7d |+| 0x11722565da8bdb1d5 |+| 0x13799986f56ebdaf9 |+| 0x15810da81056339e9 |+| 0x178881c92b423cea5 |+| 0x198ff5ea4632d992d |+| 0x1b976a0b612809981 |+| 0x1d9ede2c7c21ccfa1 |+| 0x1fa6524d972023b8d |+| 0x21adc66eb2230dd45 |+| done
private theorem cost_14_5 : Band 9 24 14 5 :=
  0x1151801f9570263bc |+| 0x115121ceb3fdb486c |+| 0x1150c37dd28b5a3f2 |+| 0x1150652cf1191764e |+| 0x115006dc0fa6ebf80 |+| 0x114fa88b2e34d7f88 |+| 0x139e1d0eedd626a6a |+| 0x15ec9192ad7ef65d8 |+| 0x183b06166d2f471d2 |+| 0x1a897a9a2ce718e58 |+| 0x1cd7ef1deca66bb6a |+| 0x1f2663a1ac6d3f908 |+| 0x2174d8256c3b94732 |+| 0x23c34ca92c116a5e8 |+| 0x2611c12cebeec152a |+| done
private theorem cost_14_6 : Band 8 24 14 6 :=
  0x1266e8672331a156f |+| 0x12668a1641bf18349 |+| 0x12662bc5604ca67f9 |+| 0x1265cd747eda4c37f |+| 0x12656f239d68095db |+| 0x126510d2bbf5ddf0d |+| 0x1264b281da83c9f15 |+| 0x14dbb9c0369f6145d |+| 0x1752c0fe92c622ba1 |+| 0x19c9c83ceef80e4e1 |+| 0x1c40cf7b4b352401d |+| 0x1eb7d6b9a77d63d55 |+| 0x212eddf803d0cdc89 |+| 0x23a5e536602f61db9 |+| 0x261cec74bc99200e5 |+| 0x2893f3b3190e0860d |+| done
private theorem cost_14_7 : Band 7 24 14 7 :=
  0x12ae884c03b58c202 |+| 0x12ae29fbed1f3e67a |+| 0x12adcbabd689081c8 |+| 0x12ad6d5bbff2e93ec |+| 0x12ad0f0ba95ce1ce6 |+| 0x12acb0bb92c6f1cb6 |+| 0x12ac526b7c311935c |+| 0x12abf41b659b580d8 |+| 0x152d7182765ee201e |+| 0x17aeeee98731fa980 |+| 0x1a306c509814a1cfe |+| 0x1cb1e9b7a906d7a98 |+| 0x1f33671eba089c24e |+| 0x21b4e485cb19ef420 |+| 0x243661ecdc3ad100e |+| 0x26b7df53ed6b41618 |+| 0x29395cbafeab4063e |+| done
private theorem cost_15_0 : Band 15 16 15 0 :=
  0x18bd8200cfe5896e |+| done
private theorem cost_15_1 : Band 14 16 15 1 :=
  0x562cc89dc88b9b39 |+| 0x5626e4cf32e87973 |+| done
private theorem cost_15_2 : Band 13 16 15 2 :=
  0xa789e22922e201d1 |+| 0xa783fe5a8d3d6935 |+| 0xa77e1a8bf79a476f |+| done
private theorem cost_15_3 : Band 12 16 15 3 :=
  0xeaf4d1ce82ecdfcc |+| 0xeaeeedffed46d05a |+| 0xeae90a3157a237be |+| 0xeae32662c1ff15f8 |+| done
private theorem cost_15_4 : Band 11 16 15 4 :=
  0x1206d8fdb9acda28b |+| 0x12067ac0d05261c43 |+| 0x12061c83e6f800cd1 |+| 0x1205be46fd9db7435 |+| 0x1205600a14438526f |+| done
private theorem cost_15_5 : Band 10 16 15 5 :=
  0x147f4152ea6e47962 |+| 0x147ee3160113b7c44 |+| 0x147e84d917b93f5fc |+| 0x147e269c2e5ede68a |+| 0x147dc85f450494dee |+| 0x147d6a225baa62c28 |+| done
private theorem cost_15_6 : Band 9 16 15 6 :=
  0x161885aa5e3a325ad |+| 0x1618276d74df8b1b9 |+| 0x1617c9308b84fb49b |+| 0x16176af3a22a82e53 |+| 0x16170cb6b8d021ee1 |+| 0x1616ae79cf75d8645 |+| 0x1616503ce61ba647f |+| done
private theorem cost_15_7 : Band 8 16 15 7 :=
  0x16d293224ae177c00 |+| 0x16d234e62c630beaa |+| 0x16d1d6aa0de4b782a |+| 0x16d1786def667a880 |+| 0x16d11a31d0e854fac |+| 0x16d0bbf5b26a46dae |+| 0x16d05db993ec50286 |+| 0x16cfff7d756e70e34 |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 15) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 61397862838899546681 := by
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
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * wideGq a)
    (hc : 2 * a.C ≤ a.J) (ht : a.C ≤ a.B) (hi : a.J ≤ a.B + a.C) :
    commonFee a + offCommonFee a + lowFee small < gap A * (Profile.listCap + 1) := by
  rcases a with ⟨b, j, c⟩
  obtain ⟨hj, hb⟩ := limits capacity ht hi
  rw [total_eq]
  exact (total_le hj hb hc ht hi).trans_lt (by decide)

end Koala7000.ProfileList
end Z7000KListTariff
