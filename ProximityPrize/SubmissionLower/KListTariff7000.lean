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
    (hv : 48078 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

private theorem cutoff_0 : (gap A + 2) * Gq ⟨54, 0, 0⟩ < donorMargin := by
  refine excluded (n := 115) (v := 246355912845) (cofactor_zero 54) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨52, 1, 0⟩ < donorMargin := by
  refine excluded (n := 120) (v := 249236396389) (cofactor_index 52 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨51, 2, 0⟩ < donorMargin := by
  refine excluded (n := 122) (v := 247057908380) (cofactor_index 51 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨49, 3, 0⟩ < donorMargin := by
  refine excluded (n := 127) (v := 249068496745) (cofactor_index 49 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨48, 4, 0⟩ < donorMargin := by
  refine excluded (n := 130) (v := 245913473929) (cofactor_index 48 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨46, 5, 0⟩ < donorMargin := by
  refine excluded (n := 135) (v := 246667022514) (cofactor_index 46 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨44, 6, 0⟩ < donorMargin := by
  refine excluded (n := 142) (v := 246566382084) (cofactor_index 44 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨41, 7, 0⟩ < donorMargin := by
  refine excluded (n := 152) (v := 249672099585) (cofactor_index 41 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨39, 8, 0⟩ < donorMargin := by
  refine excluded (n := 160) (v := 246925839335) (cofactor_index 39 8 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_9 : (gap A + 2) * Gq ⟨35, 9, 0⟩ < donorMargin := by
  refine excluded (n := 178) (v := 249831710059) (cofactor_index 35 9 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_10 : (gap A + 2) * Gq ⟨31, 10, 0⟩ < donorMargin := by
  refine excluded (n := 195) (v := 248705598050) (cofactor_index 31 10 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_11 : (gap A + 2) * Gq ⟨25, 11, 0⟩ < donorMargin := by
  refine excluded (n := 178) (v := 249036080868) (cofactor_index 25 11 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_12 : (gap A + 2) * Gq ⟨17, 12, 0⟩ < donorMargin := by
  refine excluded (n := 163) (v := 250050253668) (cofactor_index 17 12 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_13 : (gap A + 2) * Gq ⟨8, 13, 0⟩ < donorMargin := by
  refine excluded (n := 150) (v := 249610266900) (cofactor_index 8 13 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_14 : (gap A + 2) * Gq ⟨7, 14, 0⟩ < donorMargin := by
  refine excluded (n := 139) (v := 234139703700) (cofactor_index 7 14 (by decide)) ?_ (by decide)
  decide +kernel

private def cutoff : ℕ → ℕ
  | 0 => 54
  | 1 => 52
  | 2 => 51
  | 3 => 49
  | 4 => 48
  | 5 => 46
  | 6 => 44
  | 7 => 41
  | 8 => 39
  | 9 => 35
  | 10 => 31
  | 11 => 25
  | 12 => 17
  | _ => 8

private theorem reject {a : Jn}
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (dNb hp hB hJ (Nat.zero_le a.C))))

private theorem limits {b j c : ℕ}
    (capacity : 0 < b → donorMargin ≤ (gap A + 2) * Gq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 13 ∧ b < cutoff j := by
  have hj : j ≤ 13 := by
    by_contra! h
    exact reject (a := ⟨b, j, c⟩) capacity (by decide : 0 < 7)
      (show 7 ≤ b by omega) (show 14 ≤ j by omega) cutoff_14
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
  have hp : 0 < cutoff j := by interval_cases j <;> decide
  exact ⟨hj, Nat.lt_of_not_ge fun hb => reject (a := ⟨b, j, c⟩) capacity hp hb le_rfl hc⟩

def lowFee (s : Source) : ℕ := errors A * R₁ s + gap A * H s ^ 2
def regularFee (s : Source) : ℕ := errors A * (2 * R₂ s) + gap A * s.B
def commonFee (a : Jn) : ℕ :=
  lowFee (tariffShape a) + if a.C = 0 then 0 else regularFee (tariffShape a)

def offCommonFee (a : Jn) : ℕ :=
  errors A * properDegree a + gap A * componentCap a

private theorem exact_chart :
    chartCaps = ⟨51640990, 16121428, 7470906⟩ := by
  have ha : a₀ small = 51640990 := rfl
  have hd : D small = 16121428 := rfl
  have he : e small = 7470906 := by
    have hx : t * (small.C - 1) + k - 2 = 7470906 := rfl
    have hy : D small / 2 = 8060714 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 788220816065030577 := by decide +kernel

private def fee (r n : ℕ) := 82997 * r + 48076 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨51640990, 16121428, 7470906⟩) (componentCap a) + 788220816065030577

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82997 := rfl
  have hgap : gap A = 48076 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 35642359311725812727

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 35642359311725812727)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 54 0 0 :=
  0x142141e45d85bda5 |+| 0x141c73d760720799 |+| 0x1417a5ca635fc925 |+| 0x1412d7cf212469f5 |+| 0x140e09d3deebf9f5 |+| 0x14093bd89cb67925 |+| 0x14046ddd5a83e785 |+| 0x13ff9fe218544515 |+| 0x13fad1e6d62791d5 |+| 0x13f603eb93fdcdc5 |+| 0x13f135f051d6f8e5 |+| 0x13ec67f50fb31335 |+| 0x13e799f9cd921cb5 |+| 0x13e2cbfe8b741565 |+| 0x13ddfe034958fd45 |+| 0x13d930080740d455 |+| 0x13d4620cc52b9a95 |+| 0x13cf941183195005 |+| 0x13cac6164109f4a5 |+| 0x13c5f81afefd8875 |+| 0x13c12a1fbcf40b75 |+| 0x13bc5c247aed7da5 |+| 0x13b78e2938e9df05 |+| 0x13b2c02df6e92f95 |+| 0x13adf232b4eb6f55 |+| 0x13a9243772f09e45 |+| 0x13a4563c30f8bc65 |+| 0x139f8840ef03c9b5 |+| 0x139aba45ad11c635 |+| 0x1395ec4a6b22b1e5 |+| 0x13911e4f29368cc5 |+| 0x138c5053e74d56d5 |+| 0x13878258a5671015 |+| 0x1382b45d6383b885 |+| 0x137de66221a35025 |+| 0x13791866dfc5d6f5 |+| 0x13744a6b9deb4cf5 |+| 0x136f7c705c13b225 |+| 0x136aae751a3f0685 |+| 0x1365e079d86d4a15 |+| 0x1361127e969e7cd5 |+| 0x135c448354d29ec5 |+| 0x135776881309afe5 |+| 0x1352a88cd143b035 |+| 0x134dda918f809fb5 |+| 0x13490c964dc07e65 |+| 0x13443e9b0c034c45 |+| 0x133f709fca490955 |+| 0x133aa2a48891b595 |+| 0x1335d4a946dd5105 |+| 0x133106ae052bdba5 |+| 0x132c38b2c37d5575 |+| 0x13276ab781d1be75 |+| 0x13229cbc402916a5 |+| done
private theorem cost_1_0 : Band 1 52 1 0 :=
  0x1405ecb70cd38445 |+| 0x14011fcaccffc3d5 |+| 0x13fc52f04802e2a9 |+| 0x13f78615c308f0ad |+| 0x13f2b93b3e11ede1 |+| 0x13edec60b91dda45 |+| 0x13e91f86342cb5d9 |+| 0x13e452abaf3e809d |+| 0x13df85d12a533a91 |+| 0x13dab8f6a56ae3b5 |+| 0x13d5ec1c20857c09 |+| 0x13d11f419ba3038d |+| 0x13cc526716c37a41 |+| 0x13c7858c91e6e025 |+| 0x13c2b8b20d0d3539 |+| 0x13bdebd78836797d |+| 0x13b91efd0362acf1 |+| 0x13b452227e91cf95 |+| 0x13af8547f9c3e169 |+| 0x13aab86d74f8e26d |+| 0x13a5eb92f030d2a1 |+| 0x13a11eb86b6bb205 |+| 0x139c51dde6a98099 |+| 0x1397850361ea3e5d |+| 0x1392b828dd2deb51 |+| 0x138deb4e58748775 |+| 0x13891e73d3be12c9 |+| 0x138451994f0a8d4d |+| 0x137f84beca59f701 |+| 0x137ab7e445ac4fe5 |+| 0x1375eb09c10197f9 |+| 0x13711e2f3c59cf3d |+| 0x136c5154b7b4f5b1 |+| 0x1367847a33130b55 |+| 0x1362b79fae741029 |+| 0x135deac529d8042d |+| 0x13591deaa53ee761 |+| 0x1354511020a8b9c5 |+| 0x134f84359c157b59 |+| 0x134ab75b17852c1d |+| 0x1345ea8092f7cc11 |+| 0x13411da60e6d5b35 |+| 0x133c50cb89e5d989 |+| 0x133783f10561470d |+| 0x1332b71680dfa3c1 |+| 0x132dea3bfc60efa5 |+| 0x13291d6177e52ab9 |+| 0x13245086f36c54fd |+| 0x131f83ac6ef66e71 |+| 0x131ab6d1ea837715 |+| 0x1315e9f766136ee9 |+| done
private theorem cost_2_0 : Band 2 51 2 0 :=
  0x13ea800f6714abe5 |+| 0x13e5b46c6ae7c21d |+| 0x13e0e8c96ebdc785 |+| 0x13dc1d267296bc1d |+| 0x13d7518376729fe5 |+| 0x13d285e07a5172dd |+| 0x13cdba3d7e333505 |+| 0x13c8ee9a8217e65d |+| 0x13c422f785ff86e5 |+| 0x13bf575489ea169d |+| 0x13ba8bb18dd79585 |+| 0x13b5c00e91c8039d |+| 0x13b0f46b95bb60e5 |+| 0x13ac28c899b1ad5d |+| 0x13a75d259daae905 |+| 0x13a29182a1a713dd |+| 0x139dc5dfa5a62de5 |+| 0x1398fa3ca9a8371d |+| 0x13942e99adad2f85 |+| 0x138f62f6b1b5171d |+| 0x138a9753b5bfede5 |+| 0x1385cbb0b9cdb3dd |+| 0x1381000dbdde6905 |+| 0x137c346ac1f20d5d |+| 0x137768c7c608a0e5 |+| 0x13729d24ca22239d |+| 0x136dd181ce3e9585 |+| 0x136905ded25df69d |+| 0x13643a3bd68046e5 |+| 0x135f6e98daa5865d |+| 0x135aa2f5decdb505 |+| 0x1355d752e2f8d2dd |+| 0x13510bafe726dfe5 |+| 0x134c400ceb57dc1d |+| 0x13477469ef8bc785 |+| 0x1342a8c6f3c2a21d |+| 0x133ddd23f7fc6be5 |+| 0x13391180fc3924dd |+| 0x133445de0078cd05 |+| 0x132f7a3b04bb645d |+| 0x132aae980900eae5 |+| 0x1325e2f50d49609d |+| 0x132117521194c585 |+| 0x131c4baf15e3199d |+| 0x1317800c1a345ce5 |+| 0x1312b4691e888f5d |+| 0x130de8c622dfb105 |+| 0x13091d232739c1dd |+| 0x130451802b96c1e5 |+| done
private theorem cost_2_1 : Band 1 51 2 1 :=
  0x1410e89523cc15c3 |+| 0x140c1cf73859c617 |+| 0x1434e87ec8268747 |+| 0x145db40657f637a7 |+| 0x14867f8de7c8d737 |+| 0x14af4b15779e65f7 |+| 0x14d8169d0776e3e7 |+| 0x1500e22497525107 |+| 0x1529adac2730ad57 |+| 0x15527933b711f8d7 |+| 0x157b44bb46f63387 |+| 0x15a41042d6dd5d67 |+| 0x15ccdbca66c77677 |+| 0x15f5a751f6b47eb7 |+| 0x161e72d986a47627 |+| 0x16473e6116975cc7 |+| 0x167009e8a68d3297 |+| 0x1698d5703685f797 |+| 0x16c1a0f7c681abc7 |+| 0x16ea6c7f56804f27 |+| 0x17133806e681e1b7 |+| 0x173c038e76866377 |+| 0x1764cf16068dd467 |+| 0x178d9a9d96983487 |+| 0x17b6662526a583d7 |+| 0x17df31acb6b5c257 |+| 0x1807fd3446c8f007 |+| 0x1830c8bbd6df0ce7 |+| 0x1859944366f818f7 |+| 0x18825fcaf7141437 |+| 0x18ab2b528732fea7 |+| 0x18d3f6da1754d847 |+| 0x18fcc261a779a117 |+| 0x19258de937a15917 |+| 0x194e5970c7cc0047 |+| 0x197724f857f996a7 |+| 0x199ff07fe82a1c37 |+| 0x19c8bc07785d90f7 |+| 0x19f1878f0893f4e7 |+| 0x1a1a531698cd4807 |+| 0x1a431e9e29098a57 |+| 0x1a6bea25b948bbd7 |+| 0x1a94b5ad498adc87 |+| 0x1abd8134d9cfec67 |+| 0x1ae64cbc6a17eb77 |+| 0x1b0f1843fa62d9b7 |+| 0x1b37e3cb8ab0b727 |+| 0x1b60af531b0183c7 |+| 0x1b897adaab553f97 |+| 0x1bb246623babea97 |+| done
private theorem cost_3_0 : Band 3 49 3 0 :=
  0x13cf308d61d1947e |+| 0x13ca661544816dd8 |+| 0x13c59b9d27343662 |+| 0x13c0d12509e9ee1c |+| 0x13bc06aceca29506 |+| 0x13b73c34cf5e2b20 |+| 0x13b271bcb21cb06a |+| 0x13ada74494de24e4 |+| 0x13a8dccc77a2888e |+| 0x13a412545a69db68 |+| 0x139f47dc3d341d72 |+| 0x139a7d6420014eac |+| 0x1395b2ec02d16f16 |+| 0x1390e873e5a47eb0 |+| 0x138c1dfbc87a7d7a |+| 0x13875383ab536b74 |+| 0x1382890b8e2f489e |+| 0x137dbe93710e14f8 |+| 0x1378f41b53efd082 |+| 0x137429a336d47b3c |+| 0x136f5f2b19bc1526 |+| 0x136a94b2fca69e40 |+| 0x1365ca3adf94168a |+| 0x1360ffc2c2847e04 |+| 0x135c354aa577d4ae |+| 0x13576ad2886e1a88 |+| 0x1352a05a6b674f92 |+| 0x134dd5e24e6373cc |+| 0x13490b6a31628736 |+| 0x134440f2146489d0 |+| 0x133f7679f7697b9a |+| 0x133aac01da715c94 |+| 0x1335e189bd7c2cbe |+| 0x13311711a089ec18 |+| 0x132c4c99839a9aa2 |+| 0x1327822166ae385c |+| 0x1322b7a949c4c546 |+| 0x131ded312cde4160 |+| 0x131922b90ffaacaa |+| 0x13145840f31a0724 |+| 0x130f8dc8d63c50ce |+| 0x130ac350b96189a8 |+| 0x1305f8d89c89b1b2 |+| 0x13012e607fb4c8ec |+| 0x12fc63e862e2cf56 |+| 0x12f799704613c4f0 |+| done
private theorem cost_3_1 : Band 2 49 3 1 :=
  0x14d98dd5ef909d22 |+| 0x14d4c358c15e4312 |+| 0x159a97cbd12fb580 |+| 0x16606c3ee104171e |+| 0x172640b1f0db67ec |+| 0x17ec152500b5a7ea |+| 0x18b1e9981092d718 |+| 0x1977be0b2072f576 |+| 0x1a3d927e30560304 |+| 0x1b0366f1403bffc2 |+| 0x1bc93b645024ebb0 |+| 0x1c8f0fd76010c6ce |+| 0x1d54e44a6fff911c |+| 0x1e1ab8bd7ff14a9a |+| 0x1ee08d308fe5f348 |+| 0x1fa661a39fdd8b26 |+| 0x206c3616afd81234 |+| 0x21320a89bfd58872 |+| 0x21f7defccfd5ede0 |+| 0x22bdb36fdfd9427e |+| 0x238387e2efdf864c |+| 0x24495c55ffe8b94a |+| 0x250f30c90ff4db78 |+| 0x25d5053c2003ecd6 |+| 0x269ad9af3015ed64 |+| 0x2760ae22402add22 |+| 0x282682955042bc10 |+| 0x28ec5708605d8a2e |+| 0x29b22b7b707b477c |+| 0x2a77ffee809bf3fa |+| 0x2b3dd46190bf8fa8 |+| 0x2c03a8d4a0e61a86 |+| 0x2cc97d47b10f9494 |+| 0x2d8f51bac13bfdd2 |+| 0x2e55262dd16b5640 |+| 0x2f1afaa0e19d9dde |+| 0x2fe0cf13f1d2d4ac |+| 0x30a6a387020afaaa |+| 0x316c77fa12460fd8 |+| 0x32324c6d22841436 |+| 0x32f820e032c507c4 |+| 0x33bdf5534308ea82 |+| 0x3483c9c6534fbc70 |+| 0x35499e3963997d8e |+| 0x360f72ac73e62ddc |+| 0x36d5471f8435cd5a |+| 0x379b1b9294885c08 |+| done
private theorem cost_4_0 : Band 4 48 4 0 :=
  0x13b3d0464485e305 |+| 0x13af070fd1a3f8e1 |+| 0x13aa3dd95ec4fded |+| 0x13a574a2ebe8f229 |+| 0x13a0ab6c790fd595 |+| 0x139be2360639a831 |+| 0x139718ff936669fd |+| 0x13924fc920961af9 |+| 0x138d8692adc8bb25 |+| 0x1388bd5c3afe4a81 |+| 0x1383f425c836c90d |+| 0x137f2aef557236c9 |+| 0x137a61b8e2b093b5 |+| 0x137598826ff1dfd1 |+| 0x1370cf4bfd361b1d |+| 0x136c06158a7d4599 |+| 0x13673cdf17c75f45 |+| 0x136273a8a5146821 |+| 0x135daa723264602d |+| 0x1358e13bbfb74769 |+| 0x135418054d0d1dd5 |+| 0x134f4eceda65e371 |+| 0x134a859867c1983d |+| 0x1345bc61f5203c39 |+| 0x1340f32b8281cf65 |+| 0x133c29f50fe651c1 |+| 0x133760be9d4dc34d |+| 0x133297882ab82409 |+| 0x132dce51b82573f5 |+| 0x1329051b4595b311 |+| 0x13243be4d308e15d |+| 0x131f72ae607efed9 |+| 0x131aa977edf80b85 |+| 0x1315e0417b740761 |+| 0x1311170b08f2f26d |+| 0x130c4dd49674cca9 |+| 0x1307849e23f99615 |+| 0x1302bb67b1814eb1 |+| 0x12fdf2313f0bf67d |+| 0x12f928facc998d79 |+| 0x12f45fc45a2a13a5 |+| 0x12ef968de7bd8901 |+| 0x12eacd577553ed8d |+| 0x12e6042102ed4149 |+| done
private theorem cost_4_1 : Band 3 48 4 1 :=
  0x164944f0c4298473 |+| 0x16447bab1ec8995f |+| 0x17ac69e547be5813 |+| 0x1914581f70b705f7 |+| 0x1a7c465999b2a30b |+| 0x1be43493c2b12f4f |+| 0x1d4c22cdebb2aac3 |+| 0x1eb4110814b71567 |+| 0x201bff423dbe6f3b |+| 0x2183ed7c66c8b83f |+| 0x22ebdbb68fd5f073 |+| 0x2453c9f0b8e617d7 |+| 0x25bbb82ae1f92e6b |+| 0x2723a6650b0f342f |+| 0x288b949f34282923 |+| 0x29f382d95d440d47 |+| 0x2b5b71138662e09b |+| 0x2cc35f4daf84a31f |+| 0x2e2b4d87d8a954d3 |+| 0x2f933bc201d0f5b7 |+| 0x30fb29fc2afb85cb |+| 0x326318365429050f |+| 0x33cb06707d597383 |+| 0x3532f4aaa68cd127 |+| 0x369ae2e4cfc31dfb |+| 0x3802d11ef8fc59ff |+| 0x396abf5922388533 |+| 0x3ad2ad934b779f97 |+| 0x3c3a9bcd74b9a92b |+| 0x3da28a079dfea1ef |+| 0x3f0a7841c74689e3 |+| 0x4072667bf0916107 |+| 0x41da54b619df275b |+| 0x434242f0432fdcdf |+| 0x44aa312a6c838193 |+| 0x46121f6495da1577 |+| 0x477a0d9ebf33988b |+| 0x48e1fbd8e8900acf |+| 0x4a49ea1311ef6c43 |+| 0x4bb1d84d3b51bce7 |+| 0x4d19c68764b6fcbb |+| 0x4e81b4c18e1f2bbf |+| 0x4fe9a2fbb78a49f3 |+| 0x51519135e0f85757 |+| 0x52b97f700a6953eb |+| done
private theorem cost_4_2 : Band 2 48 4 2 :=
  0x177c237f133387c9 |+| 0x17775a5039629e7d |+| 0x177291215f932cc9 |+| 0x1981a8b77fe074d1 |+| 0x1b90c04da03c68c9 |+| 0x1d9fd7e3c0a708b1 |+| 0x1faeef79e1205489 |+| 0x21be071001a84c51 |+| 0x23cd1ea6223ef009 |+| 0x25dc363c42e43fb1 |+| 0x27eb4dd263983b49 |+| 0x29fa6568845ae2d1 |+| 0x2c097cfea52c3649 |+| 0x2e189494c60c35b1 |+| 0x3027ac2ae6fae109 |+| 0x3236c3c107f83851 |+| 0x3445db5729043b89 |+| 0x3654f2ed4a1eeab1 |+| 0x38640a836b4845c9 |+| 0x3a7322198c804cd1 |+| 0x3c8239afadc6ffc9 |+| 0x3e915145cf1c5eb1 |+| 0x40a068dbf0806989 |+| 0x42af807211f32051 |+| 0x44be980833748309 |+| 0x46cdaf9e550491b1 |+| 0x48dcc73476a34c49 |+| 0x4aebdeca9850b2d1 |+| 0x4cfaf660ba0cc549 |+| 0x4f0a0df6dbd783b1 |+| 0x5119258cfdb0ee09 |+| 0x53283d231f990451 |+| 0x553754b9418fc689 |+| 0x57466c4f639534b1 |+| 0x595583e585a94ec9 |+| 0x5b649b7ba7cc14d1 |+| 0x5d73b311c9fd86c9 |+| 0x5f82caa7ec3da4b1 |+| 0x6191e23e0e8c6e89 |+| 0x63a0f9d430e9e451 |+| 0x65b0116a53560609 |+| 0x67bf290075d0d3b1 |+| 0x69ce4096985a4d49 |+| 0x6bdd582cbaf272d1 |+| 0x6dec6fc2dd994449 |+| 0x6ffb8759004ec1b1 |+| done
private theorem cost_5_0 : Band 5 46 5 0 :=
  0x1398866f8aafed96 |+| 0x1393be63f6aac694 |+| 0x138ef65862a88ec2 |+| 0x138a2e4ccea94620 |+| 0x138566413aacecae |+| 0x13809e35a6b3826c |+| 0x137bd62a12bd075a |+| 0x13770e1e7ec97b78 |+| 0x13724612ead8dec6 |+| 0x136d7e0756eb3144 |+| 0x1368b5fbc30072f2 |+| 0x1363edf02f18a3d0 |+| 0x135f25e49b33c3de |+| 0x135a5dd90751d31c |+| 0x135595cd7372d18a |+| 0x1350cdc1df96bf28 |+| 0x134c05b64bbd9bf6 |+| 0x13473daab7e767f4 |+| 0x1342759f24142322 |+| 0x133dad939043cd80 |+| 0x1338e587fc76670e |+| 0x13341d7c68abefcc |+| 0x132f5570d4e467ba |+| 0x132a8d65411fced8 |+| 0x1325c559ad5e2526 |+| 0x1320fd4e199f6aa4 |+| 0x131c354285e39f52 |+| 0x13176d36f22ac330 |+| 0x1312a52b5e74d63e |+| 0x130ddd1fcac1d87c |+| 0x130915143711c9ea |+| 0x13044d08a364aa88 |+| 0x12ff84fd0fba7a56 |+| 0x12fabcf17c133954 |+| 0x12f5f4e5e86ee782 |+| 0x12f12cda54cd84e0 |+| 0x12ec64cec12f116e |+| 0x12e79cc32d938d2c |+| 0x12e2d4b799faf81a |+| 0x12de0cac06655238 |+| 0x12d944a072d29b86 |+| done
private theorem cost_5_1 : Band 4 46 5 1 :=
  0x185b31ac86556efa |+| 0x185669879e347982 |+| 0x1a60717214bd0b1c |+| 0x1c6a795c8b488be6 |+| 0x1e74814701d6fbe0 |+| 0x207e893178685b0a |+| 0x2288911beefca964 |+| 0x249299066593e6ee |+| 0x269ca0f0dc2e13a8 |+| 0x28a6a8db52cb2f92 |+| 0x2ab0b0c5c96b3aac |+| 0x2cbab8b0400e34f6 |+| 0x2ec4c09ab6b41e70 |+| 0x30cec8852d5cf71a |+| 0x32d8d06fa408bef4 |+| 0x34e2d85a1ab775fe |+| 0x36ece04491691c38 |+| 0x38f6e82f081db1a2 |+| 0x3b00f0197ed5363c |+| 0x3d0af803f58faa06 |+| 0x3f14ffee6c4d0d00 |+| 0x411f07d8e30d5f2a |+| 0x43290fc359d0a084 |+| 0x453317add096d10e |+| 0x473d1f98475ff0c8 |+| 0x49472782be2bffb2 |+| 0x4b512f6d34fafdcc |+| 0x4d5b3757abcceb16 |+| 0x4f653f4222a1c790 |+| 0x516f472c9979933a |+| 0x53794f1710544e14 |+| 0x558357018731f81e |+| 0x578d5eebfe129158 |+| 0x599766d674f619c2 |+| 0x5ba16ec0ebdc915c |+| 0x5dab76ab62c5f826 |+| 0x5fb57e95d9b24e20 |+| 0x61bf868050a1934a |+| 0x63c98e6ac793c7a4 |+| 0x65d396553e88eb2e |+| 0x67dd9e3fb580fde8 |+| 0x69e7a62a2c7bffd2 |+| done
private theorem cost_5_2 : Band 3 46 5 2 :=
  0x1c0c52dd61668690 |+| 0x1c078acf44d592e0 |+| 0x1c02c2c1284616c8 |+| 0x1fa20800cd4725fa |+| 0x23414d407256e11c |+| 0x26e092801775482e |+| 0x2a7fd7bfbca25b30 |+| 0x2e1f1cff61de1a22 |+| 0x31be623f07288504 |+| 0x355da77eac819bd6 |+| 0x38fcecbe51e95e98 |+| 0x3c9c31fdf75fcd4a |+| 0x403b773d9ce4e7ec |+| 0x43dabc7d4278ae7e |+| 0x477a01bce81b2100 |+| 0x4b1946fc8dcc3f72 |+| 0x4eb88c3c338c09d4 |+| 0x5257d17bd95a8026 |+| 0x55f716bb7f37a268 |+| 0x59965bfb2523709a |+| 0x5d35a13acb1deabc |+| 0x60d4e67a712710ce |+| 0x64742bba173ee2d0 |+| 0x681370f9bd6560c2 |+| 0x6bb2b639639a8aa4 |+| 0x6f51fb7909de6076 |+| 0x72f140b8b030e238 |+| 0x769085f856920fea |+| 0x7a2fcb37fd01e98c |+| 0x7dcf1077a3806f1e |+| 0x816e55b74a0da0a0 |+| 0x850d9af6f0a97e12 |+| 0x88ace03697540774 |+| 0x8c4c25763e0d3cc6 |+| 0x8feb6ab5e4d51e08 |+| 0x938aaff58babab3a |+| 0x9729f5353290e45c |+| 0x9ac93a74d984c96e |+| 0x9e687fb480875a70 |+| 0xa207c4f427989762 |+| 0xa5a70a33ceb88044 |+| 0xa9464f7375e71516 |+| 0xace594b31d2455d8 |+| done
private theorem cost_6_0 : Band 6 44 6 0 :=
  0x137b5a1438ef4e49 |+| 0x137693611ae9dd29 |+| 0x1371ccadfce75b39 |+| 0x136d05fadee7c879 |+| 0x13683f47c0eb24e9 |+| 0x13637894a2f17089 |+| 0x135eb1e184faab59 |+| 0x1359eb2e6706d559 |+| 0x1355247b4915ee89 |+| 0x13505dc82b27f6e9 |+| 0x134b97150d3cee79 |+| 0x1346d061ef54d539 |+| 0x134209aed16fab29 |+| 0x133d42fbb38d7049 |+| 0x13387c4895ae2499 |+| 0x1333b59577d1c819 |+| 0x132eeee259f85ac9 |+| 0x132a282f3c21dca9 |+| 0x1325617c1e4e4db9 |+| 0x13209ac9007dadf9 |+| 0x131bd415e2affd69 |+| 0x13170d62c4e53c09 |+| 0x131246afa71d69d9 |+| 0x130d7ffc895886d9 |+| 0x1308b9496b969309 |+| 0x1303f2964dd78e69 |+| 0x12ff2be3301b78f9 |+| 0x12fa6530126252b9 |+| 0x12f59e7cf4ac1ba9 |+| 0x12f0d7c9d6f8d3c9 |+| 0x12ec1116b9487b19 |+| 0x12e74a639b9b1199 |+| 0x12e283b07df09749 |+| 0x12ddbcfd60490c29 |+| 0x12d8f64a42a47039 |+| 0x12d42f972502c379 |+| 0x12cf68e4076405e9 |+| 0x12caa230e9c83789 |+| done
private theorem cost_6_1 : Band 5 44 6 1 :=
  0x1b0f26289f2ecf33 |+| 0x1b0a5f3b3fdf48b7 |+| 0x1db680eccf8c2697 |+| 0x2062a29e5f3bf3a7 |+| 0x230ec44feeeeafe7 |+| 0x25bae6017ea45b57 |+| 0x286707b30e5cf5f7 |+| 0x2b1329649e187fc7 |+| 0x2dbf4b162dd6f8c7 |+| 0x306b6cc7bd9860f7 |+| 0x33178e794d5cb857 |+| 0x35c3b02add23fee7 |+| 0x386fd1dc6cee34a7 |+| 0x3b1bf38dfcbb5997 |+| 0x3dc8153f8c8b6db7 |+| 0x407436f11c5e7107 |+| 0x432058a2ac346387 |+| 0x45cc7a543c0d4537 |+| 0x48789c05cbe91617 |+| 0x4b24bdb75bc7d627 |+| 0x4dd0df68eba98567 |+| 0x507d011a7b8e23d7 |+| 0x532922cc0b75b177 |+| 0x55d5447d9b602e47 |+| 0x5881662f2b4d9a47 |+| 0x5b2d87e0bb3df577 |+| 0x5dd9a9924b313fd7 |+| 0x6085cb43db277967 |+| 0x6331ecf56b20a227 |+| 0x65de0ea6fb1cba17 |+| 0x688a30588b1bc137 |+| 0x6b36520a1b1db787 |+| 0x6de273bbab229d07 |+| 0x708e956d3b2a71b7 |+| 0x733ab71ecb353597 |+| 0x75e6d8d05b42e8a7 |+| 0x7892fa81eb538ae7 |+| 0x7b3f1c337b671c57 |+| 0x7deb3de50b7d9cf7 |+| done
private theorem cost_6_2 : Band 4 44 6 2 :=
  0x223bc9988aab1cdd |+| 0x223702c1f6eb9829 |+| 0x22323beb632d8b0d |+| 0x2766bfb02601fc71 |+| 0x2c9b4374e8e519c5 |+| 0x31cfc739abd6e309 |+| 0x37044afe6ed7583d |+| 0x3c38cec331e67961 |+| 0x416d5287f5044675 |+| 0x46a1d64cb830bf79 |+| 0x4bd65a117b6be46d |+| 0x510addd63eb5b551 |+| 0x563f619b020e3225 |+| 0x5b73e55fc5755ae9 |+| 0x60a8692488eb2f9d |+| 0x65dcece94c6fb041 |+| 0x6b1170ae1002dcd5 |+| 0x7045f472d3a4b559 |+| 0x757a7837975539cd |+| 0x7aaefbfc5b146a31 |+| 0x7fe37fc11ee24685 |+| 0x85180385e2becec9 |+| 0x8a4c874aa6aa02fd |+| 0x8f810b0f6aa3e321 |+| 0x94b58ed42eac6f35 |+| 0x99ea1298f2c3a739 |+| 0x9f1e965db6e98b2d |+| 0xa4531a227b1e1b11 |+| 0xa9879de73f6156e5 |+| 0xaebc21ac03b33ea9 |+| 0xb3f0a570c813d25d |+| 0xb92529358c831201 |+| 0xbe59acfa5100fd95 |+| 0xc38e30bf158d9519 |+| 0xc8c2b483da28d88d |+| 0xcdf738489ed2c7f1 |+| 0xd32bbc0d638b6345 |+| 0xd8603fd22852aa89 |+| 0xdd94c396ed289dbd |+| 0xe2c9475bb20d3ce1 |+| done
private theorem cost_6_3 : Band 3 44 6 3 :=
  0x2415d192051f6087 |+| 0x24110ad23cefdd9b |+| 0x240c441274c1d247 |+| 0x24077d52ac953e8b |+| 0x29e32b524a5f909f |+| 0x2fbed951e8500823 |+| 0x359a87518666a517 |+| 0x3b76355124a3677b |+| 0x4151e350c3064f4f |+| 0x472d9150618f5c93 |+| 0x4d093f50003e8f47 |+| 0x52e4ed4f9f13e76b |+| 0x58c09b4f3e0f64ff |+| 0x5e9c494edd310803 |+| 0x6477f74e7c78d077 |+| 0x6a53a54e1be6be5b |+| 0x702f534dbb7ad1af |+| 0x760b014d5b350a73 |+| 0x7be6af4cfb1568a7 |+| 0x81c25d4c9b1bec4b |+| 0x879e0b4c3b48955f |+| 0x8d79b94bdb9b63e3 |+| 0x9355674b7c1457d7 |+| 0x9931154b1cb3713b |+| 0x9f0cc34abd78b00f |+| 0xa4e8714a5e641453 |+| 0xaac41f49ff759e07 |+| 0xb09fcd49a0ad4d2b |+| 0xb67b7b49420b21bf |+| 0xbc572948e38f1bc3 |+| 0xc232d74885393b37 |+| 0xc80e85482709801b |+| 0xcdea3347c8ffea6f |+| 0xd3c5e1476b1c7a33 |+| 0xd9a18f470d5f2f67 |+| 0xdf7d3d46afc80a0b |+| 0xe558eb4652570a1f |+| 0xeb349945f50c2fa3 |+| 0xf110474597e77a97 |+| 0xf6ebf5453ae8eafb |+| 0xfcc7a344de1080cf |+| done
private theorem cost_7_0 : Band 7 41 7 0 :=
  0x1360193e583a1686 |+| 0x135b53b619116888 |+| 0x13568e2dd9eba9ba |+| 0x1351c8a59ac8da1c |+| 0x134d031d5ba8f9ae |+| 0x13483d951c8c0870 |+| 0x1343780cdd720662 |+| 0x133eb2849e5af384 |+| 0x1339ecfc5f46cfd6 |+| 0x1335277420359b58 |+| 0x133061ebe127560a |+| 0x132b9c63a21bffec |+| 0x1326d6db631398fe |+| 0x13221153240e2140 |+| 0x131d4bcae50b98b2 |+| 0x13188642a60bff54 |+| 0x1313c0ba670f5526 |+| 0x130efb3228159a28 |+| 0x130a35a9e91ece5a |+| 0x13057021aa2af1bc |+| 0x1300aa996b3a044e |+| 0x12fbe5112c4c0610 |+| 0x12f71f88ed60f702 |+| 0x12f25a00ae78d724 |+| 0x12ed94786f93a676 |+| 0x12e8cef030b164f8 |+| 0x12e40967f1d212aa |+| 0x12df43dfb2f5af8c |+| 0x12da7e57741c3b9e |+| 0x12d5b8cf3545b6e0 |+| 0x12d0f346f6722152 |+| 0x12cc2dbeb7a17af4 |+| 0x12c7683678d3c3c6 |+| 0x12c2a2ae3a08fbc8 |+| done
private theorem cost_7_1 : Band 6 41 7 1 :=
  0x1e65499a8a33fb3a |+| 0x1e6083cde8246a5a |+| 0x21aebf2fc5641b20 |+| 0x24fcfa91a2a6bb16 |+| 0x284b35f37fec4a3c |+| 0x2b9971555d34c892 |+| 0x2ee7acb73a803618 |+| 0x3235e81917ce92ce |+| 0x3584237af51fdeb4 |+| 0x38d25edcd27419ca |+| 0x3c209a3eafcb4410 |+| 0x3f6ed5a08d255d86 |+| 0x42bd11026a82662c |+| 0x460b4c6447e25e02 |+| 0x495987c625454508 |+| 0x4ca7c32802ab1b3e |+| 0x4ff5fe89e013e0a4 |+| 0x534439ebbd7f953a |+| 0x5692754d9aee3900 |+| 0x59e0b0af785fcbf6 |+| 0x5d2eec1155d44e1c |+| 0x607d2773334bbf72 |+| 0x63cb62d510c61ff8 |+| 0x67199e36ee436fae |+| 0x6a67d998cbc3ae94 |+| 0x6db614faa946dcaa |+| 0x7104505c86ccf9f0 |+| 0x74528bbe64560666 |+| 0x77a0c72041e2020c |+| 0x7aef02821f70ece2 |+| 0x7e3d3de3fd02c6e8 |+| 0x818b7945da97901e |+| 0x84d9b4a7b82f4884 |+| 0x8827f00995c9f01a |+| 0x8b762b6b736786e0 |+| done
private theorem cost_7_2 : Band 5 41 7 2 :=
  0x2a009ab2a631cc4c |+| 0x29fbd4fccfb23d34 |+| 0x29f70f46f93425b4 |+| 0x30c0d17a0e4a7fea |+| 0x378a93ad236f8610 |+| 0x3e5455e038a33826 |+| 0x451e18134de5962c |+| 0x4be7da466336a022 |+| 0x52b19c7978965608 |+| 0x597b5eac8e04b7de |+| 0x604520dfa381c5a4 |+| 0x670ee312b90d7f5a |+| 0x6dd8a545cea7e500 |+| 0x74a26778e450f696 |+| 0x7b6c29abfa08b41c |+| 0x8235ebdf0fcf1d92 |+| 0x88ffae1225a432f8 |+| 0x8fc970453b87f44e |+| 0x96933278517a6194 |+| 0x9d5cf4ab677b7aca |+| 0xa426b6de7d8b3ff0 |+| 0xaaf0791193a9b106 |+| 0xb1ba3b44a9d6ce0c |+| 0xb883fd77c0129702 |+| 0xbf4dbfaad65d0be8 |+| 0xc61781ddecb62cbe |+| 0xcce14411031df984 |+| 0xd3ab06441994723a |+| 0xda74c877301996e0 |+| 0xe13e8aaa46ad6776 |+| 0xe8084cdd5d4fe3fc |+| 0xeed20f1074010c72 |+| 0xf59bd1438ac0e0d8 |+| 0xfc659376a18f612e |+| 0x1032f55a9b86c8d74 |+| 0x109f917dccf5865aa |+| done
private theorem cost_7_3 : Band 4 41 7 3 :=
  0x2f46fad302b167e4 |+| 0x2f423533f7c1da94 |+| 0x2f3d6f94ecd3c4dc |+| 0x2f38a9f5e1e726bc |+| 0x3797aaae15fac216 |+| 0x3ff6ab664a3482e0 |+| 0x4855ac1e7e94691a |+| 0x50b4acd6b31a74c4 |+| 0x5913ad8ee7c6a5de |+| 0x6172ae471c98fc68 |+| 0x69d1aeff51917862 |+| 0x7230afb786b019cc |+| 0x7a8fb06fbbf4e0a6 |+| 0x82eeb127f15fccf0 |+| 0x8b4db1e026f0deaa |+| 0x93acb2985ca815d4 |+| 0x9c0bb3509285726e |+| 0xa46ab408c888f478 |+| 0xacc9b4c0feb29bf2 |+| 0xb528b579350268dc |+| 0xbd87b6316b785b36 |+| 0xc5e6b6e9a2147300 |+| 0xce45b7a1d8d6b03a |+| 0xd6a4b85a0fbf12e4 |+| 0xdf03b91246cd9afe |+| 0xe762b9ca7e024888 |+| 0xefc1ba82b55d1b82 |+| 0xf820bb3aecde13ec |+| 0x1007fbbf3248531c6 |+| 0x108debcab5c527510 |+| 0x1113dbd639445ddca |+| 0x1199cbe1bcc5f6bf4 |+| 0x121fbbed4049f1f8e |+| 0x12a5abf8c3d04f898 |+| 0x132b9c0447590f712 |+| 0x13b18c0fcae431afc |+| 0x14377c1b4e71b6456 |+| done
private theorem cost_8_0 : Band 8 39 8 0 :=
  0x1342f61176bd27a5 |+| 0x133e31e1ad942f89 |+| 0x13396db1e46e269d |+| 0x1334a9821b4b0ce1 |+| 0x132fe552522ae255 |+| 0x132b2122890da6f9 |+| 0x13265cf2bff35acd |+| 0x132198c2f6dbfdd1 |+| 0x131cd4932dc79005 |+| 0x1318106364b61169 |+| 0x13134c339ba781fd |+| 0x130e8803d29be1c1 |+| 0x1309c3d4099330b5 |+| 0x1304ffa4408d6ed9 |+| 0x13003b74778a9c2d |+| 0x12fb7744ae8ab8b1 |+| 0x12f6b314e58dc465 |+| 0x12f1eee51c93bf49 |+| 0x12ed2ab5539ca95d |+| 0x12e866858aa882a1 |+| 0x12e3a255c1b74b15 |+| 0x12dede25f8c902b9 |+| 0x12da19f62fdda98d |+| 0x12d555c666f53f91 |+| 0x12d091969e0fc4c5 |+| 0x12cbcd66d52d3929 |+| 0x12c709370c4d9cbd |+| 0x12c245074370ef81 |+| 0x12bd80d77a973175 |+| 0x12b8bca7b1c06299 |+| 0x12b3f877e8ec82ed |+| done
private theorem cost_8_1 : Band 7 39 8 1 :=
  0x225ba30d4c048d27 |+| 0x2256de8efe57e4a3 |+| 0x264733cec04d5b0f |+| 0x2a37890e8245c0ab |+| 0x2e27de4e44411577 |+| 0x3218338e063f5973 |+| 0x360888cdc8408c9f |+| 0x39f8de0d8a44aefb |+| 0x3de9334d4c4bc087 |+| 0x41d9888d0e55c143 |+| 0x45c9ddccd062b12f |+| 0x49ba330c9272904b |+| 0x4daa884c54855e97 |+| 0x519add8c169b1c13 |+| 0x558b32cbd8b3c8bf |+| 0x597b880b9acf649b |+| 0x5d6bdd4b5cedefa7 |+| 0x615c328b1f0f69e3 |+| 0x654c87cae133d34f |+| 0x693cdd0aa35b2beb |+| 0x6d2d324a658573b7 |+| 0x711d878a27b2aab3 |+| 0x750ddcc9e9e2d0df |+| 0x78fe3209ac15e63b |+| 0x7cee87496e4beac7 |+| 0x80dedc893084de83 |+| 0x84cf31c8f2c0c16f |+| 0x88bf8708b4ff938b |+| 0x8cafdc48774154d7 |+| 0x90a0318839860553 |+| 0x949086c7fbcda4ff |+| 0x9880dc07be1833db |+| done
private theorem cost_8_2 : Band 6 39 8 2 :=
  0x335a984b1d150759 |+| 0x3355d3cccf66e73d |+| 0x33510f4e81ba3eb9 |+| 0x3bb01006b4a3fb21 |+| 0x440f10bee79c6379 |+| 0x4c6e11771aa377c1 |+| 0x54cd122f4db937f9 |+| 0x5d2c12e780dda421 |+| 0x658b139fb410bc39 |+| 0x6dea1457e7528041 |+| 0x764915101aa2f039 |+| 0x7ea815c84e020c21 |+| 0x87071680816fd3f9 |+| 0x8f661738b4ec47c1 |+| 0x97c517f0e8776779 |+| 0xa02418a91c113321 |+| 0xa88319614fb9aab9 |+| 0xb0e21a198370ce41 |+| 0xb9411ad1b7369db9 |+| 0xc1a01b89eb0b1921 |+| 0xc9ff1c421eee4079 |+| 0xd25e1cfa52e013c1 |+| 0xdabd1db286e092f9 |+| 0xe31c1e6abaefbe21 |+| 0xeb7b1f22ef0d9539 |+| 0xf3da1fdb233a1841 |+| 0xfc39209357754739 |+| 0x10498214b8bbf2221 |+| 0x10cf72203c017a8f9 |+| 0x1155622bbf47edbc1 |+| 0x11db5237428f4ba79 |+| 0x12614242c5d794521 |+| 0x12e7324e4920c7bb9 |+| done
private theorem cost_8_3 : Band 5 39 8 3 :=
  0x3d0fa144ba78aa8b |+| 0x3d0adcdd385a8c37 |+| 0x3d061875b63de57b |+| 0x3d01540e3422b657 |+| 0x47e8b85a979f35ff |+| 0x52d01ca6fb41db17 |+| 0x5db780f35f0aa59f |+| 0x689ee53fc2f99597 |+| 0x7386498c270eaaff |+| 0x7e6dadd88b49e5d7 |+| 0x89551224efab461f |+| 0x943c76715432cbd7 |+| 0x9f23dabdb8e076ff |+| 0xaa0b3f0a1db44797 |+| 0xb4f2a35682ae3d9f |+| 0xbfda07a2e7ce5917 |+| 0xcac16bef4d1499ff |+| 0xd5a8d03bb2810057 |+| 0xe090348818138c1f |+| 0xeb7798d47dcc3d57 |+| 0xf65efd20e3ab13ff |+| 0x10146616d49b01017 |+| 0x10c2dc5b9afdb319f |+| 0x117152a06162c7897 |+| 0x121fc8e527ca3e4ff |+| 0x12ce3f29ee34176d7 |+| 0x137cb56eb4a052e1f |+| 0x142b2bb37b0ef0ad7 |+| 0x14d9a1f8417ff0cff |+| 0x1588183d07f353497 |+| 0x16368e81ce691819f |+| 0x16e504c694e13f417 |+| 0x17937b0b5b5bc8bff |+| 0x1841f15021d8b4957 |+| done
private theorem cost_8_4 : Band 4 39 8 4 :=
  0x3f90d561e75e6415 |+| 0x3f8c111130d04789 |+| 0x3f874cc07a43a295 |+| 0x3f82886fc3b87539 |+| 0x3f7dc41f0d2ebf75 |+| 0x4b0c53c1f8ff5b05 |+| 0x569ae364e5195245 |+| 0x62297307d17ca535 |+| 0x6db802aabe2953d5 |+| 0x7946924dab1f5e25 |+| 0x84d521f0985ec425 |+| 0x9063b19385e785d5 |+| 0x9bf2413673b9a335 |+| 0xa780d0d961d51c45 |+| 0xb30f607c5039f105 |+| 0xbe9df01f3ee82175 |+| 0xca2c7fc22ddfad95 |+| 0xd5bb0f651d209565 |+| 0xe1499f080caad8e5 |+| 0xecd82eaafc7e7815 |+| 0xf866be4dec9b72f5 |+| 0x103f54df0dd01c985 |+| 0x10f83dd93cdb17bc5 |+| 0x11b126d36beaa89b5 |+| 0x126a0fcd9afecf355 |+| 0x1322f8c7ca178b8a5 |+| 0x13dbe1c1f934dd9a5 |+| 0x1494cabc2856c5655 |+| 0x154db3b6577d42eb5 |+| 0x16069cb086a8562c5 |+| 0x16bf85aab5d7ff285 |+| 0x17786ea4e50c3ddf5 |+| 0x1831579f144512515 |+| 0x18ea409943827c7e5 |+| 0x19a3299372c47c665 |+| done
private theorem cost_9_0 : Band 9 35 9 0 :=
  0x1327be3c6f28ad8e |+| 0x1322fb3784dc7894 |+| 0x131e38329a9332ca |+| 0x1319752db04cdc30 |+| 0x1314b228c60974c6 |+| 0x130fef23dbc8fc8c |+| 0x130b2c1ef18b7382 |+| 0x1306691a0750d9a8 |+| 0x1301a6151d192efe |+| 0x12fce31032e47384 |+| 0x12f8200b48b2a73a |+| 0x12f35d065e83ca20 |+| 0x12ee9a017457dc36 |+| 0x12e9d6fc8a2edd7c |+| 0x12e513f7a008cdf2 |+| 0x12e050f2b5e5ad98 |+| 0x12db8dedcbc57c6e |+| 0x12d6cae8e1a83a74 |+| 0x12d207e3f78de7aa |+| 0x12cd44df0d768410 |+| 0x12c881da23620fa6 |+| 0x12c3bed539508a6c |+| 0x12befbd04f41f462 |+| 0x12ba38cb65364d88 |+| 0x12b575c67b2d95de |+| 0x12b0b2c19127cd64 |+| done
private theorem cost_9_1 : Band 8 35 9 1 :=
  0x26f6008aed969662 |+| 0x26f13d2d5d29e37a |+| 0x2b83ac1d6cb22ccc |+| 0x30161b0d7c3d654e |+| 0x34a889fd8bcb8d00 |+| 0x393af8ed9b5ca3e2 |+| 0x3dcd67ddaaf0a9f4 |+| 0x425fd6cdba879f36 |+| 0x46f245bdca2183a8 |+| 0x4b84b4add9be574a |+| 0x5017239de95e1a1c |+| 0x54a9928df900cc1e |+| 0x593c017e08a66d50 |+| 0x5dce706e184efdb2 |+| 0x6260df5e27fa7d44 |+| 0x66f34e4e37a8ec06 |+| 0x6b85bd3e475a49f8 |+| 0x70182c2e570e971a |+| 0x74aa9b1e66c5d36c |+| 0x793d0a0e767ffeee |+| 0x7dcf78fe863d19a0 |+| 0x8261e7ee95fd2382 |+| 0x86f456dea5c01c94 |+| 0x8b86c5ceb58604d6 |+| 0x901934bec54edc48 |+| 0x94aba3aed51aa2ea |+| 0x993e129ee4e958bc |+| done
private theorem cost_9_2 : Band 7 35 9 2 :=
  0x3e49e9976ad32420 |+| 0x3e452639da64f9a0 |+| 0x3e4062dc49f846b8 |+| 0x4834a202cf23ebf2 |+| 0x5228e129545e3d1c |+| 0x5c1d204fd9a73a36 |+| 0x66115f765efee340 |+| 0x70059e9ce465383a |+| 0x79f9ddc369da3924 |+| 0x83ee1ce9ef5de5fe |+| 0x8de25c1074f03ec8 |+| 0x97d69b36fa914382 |+| 0xa1cada5d8040f42c |+| 0xabbf198405ff50c6 |+| 0xb5b358aa8bcc5950 |+| 0xbfa797d111a80dca |+| 0xc99bd6f797926e34 |+| 0xd390161e1d8b7a8e |+| 0xdd845544a39332d8 |+| 0xe778946b29a99712 |+| 0xf16cd391afcea73c |+| 0xfb6112b836026356 |+| 0x1055551debc44cb60 |+| 0x10f4991054295df5a |+| 0x1193dd02bc8f59f44 |+| 0x123320f524f640b1e |+| 0x12d264e78d5e122e8 |+| 0x1371a8d9f5c6ce6a2 |+| done
private theorem cost_9_3 : Band 6 35 9 3 :=
  0x4d60c72476178870 |+| 0x4d5c03ddb1395fb8 |+| 0x4d574096ec5cae98 |+| 0x4d527d5027817510 |+| 0x5ac24519eed55fa6 |+| 0x68320ce3b64f6fac |+| 0x75a1d4ad7defa522 |+| 0x83119c7745b60008 |+| 0x908164410da2805e |+| 0x9df12c0ad5b52624 |+| 0xab60f3d49dedf15a |+| 0xb8d0bb9e664ce200 |+| 0xc64083682ed1f816 |+| 0xd3b04b31f77d339c |+| 0xe12012fbc04e9492 |+| 0xee8fdac589461af8 |+| 0xfbffa28f5263c6ce |+| 0x1096f6a591ba79814 |+| 0x116df3222e5118eca |+| 0x1244ef9ecaea1aaf0 |+| 0x131bec1b67857ec86 |+| 0x13f2e89804234538c |+| 0x14c9e514a0c36e002 |+| 0x15a0e1913d65f91e8 |+| 0x1677de0dda0ae693e |+| 0x174eda8a76b236604 |+| 0x1825d707135be883a |+| 0x18fcd383b007fcfe0 |+| 0x19d3d0004cb673cf6 |+| done
private theorem cost_9_4 : Band 5 35 9 4 :=
  0x543c69ad59b01e88 |+| 0x5437a67d6061f798 |+| 0x5432e34d67154840 |+| 0x542e201d6dca1080 |+| 0x54295ced74805058 |+| 0x632e64a91516237a |+| 0x72336c64b5f5524c |+| 0x81387420571ddcce |+| 0x903d7bdbf88fc300 |+| 0x9f4283979a4b04e2 |+| 0xae478b533c4fa274 |+| 0xbd4c930ede9d9bb6 |+| 0xcc519aca8134f0a8 |+| 0xdb56a2862415a14a |+| 0xea5baa41c73fad9c |+| 0xf960b1fd6ab3159e |+| 0x10865b9b90e6fd950 |+| 0x1176ac174b275f8b2 |+| 0x1266fc93056c573c4 |+| 0x13574d0ebfb5e4a86 |+| 0x14479d8a7a0407cf8 |+| 0x1537ee063456c0b1a |+| 0x16283e81eeae0f4ec |+| 0x17188efda909f3a6e |+| 0x1808df79636a6dba0 |+| 0x18f92ff51dcf7d882 |+| 0x19e98070d83923114 |+| 0x1ad9d0ec92a75e556 |+| 0x1bca21684d1a2f548 |+| 0x1cba71e40791960ea |+| done
private theorem cost_10_0 : Band 10 31 10 0 :=
  0x130aa43dfdef6f19 |+| 0x1305e29189a2f001 |+| 0x130120e515596019 |+| 0x12fc5f38a112bf61 |+| 0x12f79d8c2ccf0dd9 |+| 0x12f2dbdfb88e4b81 |+| 0x12ee1a3344507859 |+| 0x12e95886d0159461 |+| 0x12e496da5bdd9f99 |+| 0x12dfd52de7a89a01 |+| 0x12db138173768399 |+| 0x12d651d4ff475c61 |+| 0x12d190288b1b2459 |+| 0x12ccce7c16f1db81 |+| 0x12c80ccfa2cb81d9 |+| 0x12c34b232ea81761 |+| 0x12be8976ba879c19 |+| 0x12b9c7ca466a1001 |+| 0x12b5061dd24f7319 |+| 0x12b044715e37c561 |+| 0x12ab82c4ea2306d9 |+| done
private theorem cost_10_1 : Band 9 31 10 1 :=
  0x2c309436fd16f843 |+| 0x2c2bd227c10d2db7 |+| 0x31605af5b54b3caf |+| 0x3694e3c3a98c3ad7 |+| 0x3bc96c919dd0282f |+| 0x40fdf55f921704b7 |+| 0x46327e2d8660d06f |+| 0x4b6706fb7aad8b57 |+| 0x509b8fc96efd356f |+| 0x55d01897634fceb7 |+| 0x5b04a16557a5572f |+| 0x60392a334bfdced7 |+| 0x656db301405935af |+| 0x6aa23bcf34b78bb7 |+| 0x6fd6c49d2918d0ef |+| 0x750b4d6b1d7d0557 |+| 0x7a3fd63911e428ef |+| 0x7f745f07064e3bb7 |+| 0x84a8e7d4fabb3daf |+| 0x89dd70a2ef2b2ed7 |+| 0x8f11f970e39e0f2f |+| 0x9446823ed813deb7 |+| done
private theorem cost_10_2 : Band 8 31 10 2 :=
  0x4acc95a2940bbcb9 |+| 0x4ac7d39358007a95 |+| 0x4ac311841bf6b009 |+| 0x564c8f468a8730d5 |+| 0x61d60d08f9265d91 |+| 0x6d5f8acb67d4363d |+| 0x78e9088dd690bad9 |+| 0x84728650455beb65 |+| 0x8ffc0412b435c7e1 |+| 0x9b8581d5231e504d |+| 0xa70eff97921584a9 |+| 0xb2987d5a011b64f5 |+| 0xbe21fb1c702ff131 |+| 0xc9ab78dedf53295d |+| 0xd534f6a14e850d79 |+| 0xe0be7463bdc59d85 |+| 0xec47f2262d14d981 |+| 0xf7d16fe89c72c16d |+| 0x1035aedab0bdf5549 |+| 0x10ee46b6d7b5a9515 |+| 0x11a6de92feae480d1 |+| 0x125f766f25a7d187d |+| 0x13180e4b4ca245c19 |+| done
private theorem cost_10_3 : Band 7 31 10 3 :=
  0x603a3e919ea8740f |+| 0x60357c82629bba53 |+| 0x6030ba732690782f |+| 0x602bf863ea86ada3 |+| 0x702423c1e1437c87 |+| 0x801c4f1fd82670db |+| 0x90147a7dcf2f8a9f |+| 0xa00ca5dbc65ec9d3 |+| 0xb004d139bdb42e77 |+| 0xbffcfc97b52fb88b |+| 0xcff527f5acd1680f |+| 0xdfed5353a4993d03 |+| 0xefe57eb19c873767 |+| 0xffddaa0f949b573b |+| 0x10fd5d56d8cd59c7f |+| 0x11fce00cb85360733 |+| 0x12fc62c297dbc9757 |+| 0x13fbe578776694ceb |+| 0x14fb682e56f3c27ef |+| 0x15faeae4368352863 |+| 0x16fa6d9a161544e47 |+| 0x17f9f04ff5a99999b |+| 0x18f97305d54050a5f |+| 0x19f8f5bbb4d96a093 |+| done
private theorem cost_10_4 : Band 6 31 10 4 :=
  0x6c77b14e72412439 |+| 0x6c72ef5601c46c45 |+| 0x6c6e2d5d91492be9 |+| 0x6c696b6520cf6325 |+| 0x6c64a96cb05711f9 |+| 0x7ee53a1c9ed1b7b5 |+| 0x9165cacc8d95b921 |+| 0xa3e65b7c7ca3163d |+| 0xb666ec2c6bf9cf09 |+| 0xc8e77cdc5b99e385 |+| 0xdb680d8c4b8353b1 |+| 0xede89e3c3bb61f8d |+| 0x100692eec2c324719 |+| 0x112e9bf9c1cf7ca55 |+| 0x1256a504c0e06a941 |+| 0x137eae0fbff5ee3dd |+| 0x14a6b71abf1007a29 |+| 0x15cec025be2eb6c25 |+| 0x16f6c930bd51fb9d1 |+| 0x181ed23bbc79d632d |+| 0x1946db46bba646839 |+| 0x1a6ee451bad74c8f5 |+| 0x1b96ed5cba0ce8561 |+| 0x1cbef667b94719d7d |+| 0x1de6ff72b885e1149 |+| done
private theorem cost_10_5 : Band 5 31 10 5 :=
  0x6fa0155beca304d3 |+| 0x6f9b537a47b64ea7 |+| 0x6f969198a2cb1013 |+| 0x6f91cfb6fde14917 |+| 0x6f8d0dd558f8f9b3 |+| 0x6f884bf3b41221e7 |+| 0x82b00966e5372613 |+| 0x95d7c6da16d478ef |+| 0xa8ff844d48ea1a7b |+| 0xbc2741c07b780ab7 |+| 0xcf4eff33ae7e49a3 |+| 0xe276bca6e1fcd73f |+| 0xf59e7a1a15f3b38b |+| 0x108c6378d4a62de87 |+| 0x11bedf5007f4a5833 |+| 0x12f15b273b4aa208f |+| 0x1423d6fe6ea82379b |+| 0x155652d5a20d29d57 |+| 0x1688ceacd579b51c3 |+| 0x17bb4a8408edc54df |+| 0x18edc65b3c695a6ab |+| 0x1a2042326fec74727 |+| 0x1b52be09a37713653 |+| 0x1c8539e0d7093742f |+| 0x1db7b5b80aa2e00bb |+| 0x1eea318f3e440dbf7 |+| done
private theorem cost_11_0 : Band 11 25 11 0 :=
  0x12ef7569cf7bb2ae |+| 0x12eab4e83a0bf6b8 |+| 0x12e5f466a49f29f2 |+| 0x12e133e50f354c5c |+| 0x12dc736379ce5df6 |+| 0x12d7b2e1e46a5ec0 |+| 0x12d2f2604f094eba |+| 0x12ce31deb9ab2de4 |+| 0x12c9715d244ffc3e |+| 0x12c4b0db8ef7b9c8 |+| 0x12bff059f9a26682 |+| 0x12bb2fd86450026c |+| 0x12b66f56cf008d86 |+| 0x12b1aed539b407d0 |+| done
private theorem cost_11_1 : Band 10 25 11 1 :=
  0x320f2bc05535deb2 |+| 0x320a6ad1d66c09c2 |+| 0x37e10d50183ceba0 |+| 0x3db7afce5a10bcae |+| 0x438e524c9be77cec |+| 0x4964f4caddc12c5a |+| 0x4f3b97491f9dcaf8 |+| 0x551239c7617d58c6 |+| 0x5ae8dc45a35fd5c4 |+| 0x60bf7ec3e54541f2 |+| 0x66962142272d9d50 |+| 0x6c6cc3c06918e7de |+| 0x7243663eab07219c |+| 0x781a08bcecf84a8a |+| 0x7df0ab3b2eec62a8 |+| done
private theorem cost_11_2 : Band 9 25 11 2 :=
  0x58e66a76a1b4e28c |+| 0x58e1a98822e99604 |+| 0x58dce899a41fc114 |+| 0x65fba4ca64f22ab2 |+| 0x731a60fb25d34040 |+| 0x80391d2be6c301be |+| 0x8d57d95ca7c16f2c |+| 0x9a76958d68ce888a |+| 0xa79551be29ea4dd8 |+| 0xb4b40deeeb14bf16 |+| 0xc1d2ca1fac4ddc44 |+| 0xcef186506d95a562 |+| 0xdc1042812eec1a70 |+| 0xe92efeb1f0513b6e |+| 0xf64dbae2b1c5085c |+| 0x1036c77137347813a |+| done
private theorem cost_11_3 : Band 8 25 11 3 :=
  0x759c2ec1afa9c384 |+| 0x75976dd330dcff64 |+| 0x7592ace4b211b2dc |+| 0x758debf63347ddec |+| 0x880e7ad18ddc17be |+| 0x9a8f09ace8967700 |+| 0xad0f98884376fbb2 |+| 0xbf9027639e7da5d4 |+| 0xd210b63ef9aa7566 |+| 0xe491451a54fd6a68 |+| 0xf711d3f5b07684da |+| 0x1099262d10c15c4bc |+| 0x11c12f1ac67db2a0e |+| 0x12e938087c3c6b4d0 |+| 0x141140f631fd86502 |+| 0x153949e3e7c103aa4 |+| 0x166152d19d86e35b6 |+| done
private theorem cost_11_4 : Band 7 25 11 4 :=
  0x882e9dbdad25b374 |+| 0x8829dce5f9e8f11c |+| 0x88251c0e46ada65c |+| 0x88205b369373d334 |+| 0x881b9a5ee03b77a4 |+| 0x9e17b3ec5109769a |+| 0xb413cd79c220d140 |+| 0xca0fe70733818796 |+| 0xe00c0094a52b999c |+| 0xf6081a22171f0752 |+| 0x10c0433af895bd0b8 |+| 0x122004d3cfbe1f5ce |+| 0x137fc66ca6eb17694 |+| 0x14df88057e1ca530a |+| 0x163f499e5552c8b30 |+| 0x179f0b372c8d81f06 |+| 0x18feccd003ccd0e8c |+| 0x1a5e8e68db10b59c2 |+| done
private theorem cost_11_5 : Band 6 25 11 5 :=
  0x909f8746532203b4 |+| 0x909ac6856b754324 |+| 0x909605c483c9fa2c |+| 0x909145039c2028cc |+| 0x908c8442b477cf04 |+| 0x9087c381ccd0ecd4 |+| 0xa8191ebede1d830e |+| 0xbfaa79fbefe267f8 |+| 0xd73bd539021f9b92 |+| 0xeecd307614d51ddc |+| 0x1065e8bb32802eed6 |+| 0x11defe6f03ba90e80 |+| 0x13581422d4fc77cda |+| 0x14d129d6a645e39e4 |+| 0x164a3f8a7796d459e |+| 0x17c3553e48ef4a008 |+| 0x193c6af21a4f44922 |+| 0x1ab580a5ebb6c40ec |+| 0x1c2e9659bd25c8766 |+| done
private theorem cost_12_0 : Band 12 17 12 0 :=
  0x12d26499ce8624a5 |+| 0x12cda570af161e91 |+| 0x12c8e6478fa907ad |+| 0x12c4271e703edff9 |+| 0x12bf67f550d7a775 |+| done
private theorem cost_12_1 : Band 11 17 12 1 :=
  0x388df9a5b2661087 |+| 0x38893a0587ff23f3 |+| 0x3f01f661ae85cb77 |+| 0x457ab2bdd50f622b |+| 0x4bf36f19fb9be80f |+| 0x526c2b76222b5d23 |+| done
private theorem cost_12_2 : Band 10 17 12 2 :=
  0x68939a3721fb76f1 |+| 0x688eda96f79312c5 |+| 0x688a1af6cd2c2631 |+| 0x773e15c377636b61 |+| 0x85f2109021a95c81 |+| 0x94a60b5ccbfdf991 |+| 0xa35a062976614291 |+| done
private theorem cost_12_3 : Band 9 17 12 3 :=
  0x8d849ebfadbb10e7 |+| 0x8d7fdf1f83513523 |+| 0x8d7b1f7f58e8d0f7 |+| 0x8d765fdf2e81e463 |+| 0xa27f526584107be3 |+| 0xb78844ebd9c538d3 |+| 0xcc9137722fa01b33 |+| 0xe19a29f885a12303 |+| done
private theorem cost_12_4 : Band 8 17 12 4 :=
  0xa761011a73783eb5 |+| 0xa75c417a490ceb59 |+| 0xa75781da1ea30f95 |+| 0xa752c239f43aab69 |+| 0xa74e0299c9d3bed5 |+| 0xc0c5a51b88869065 |+| 0xda3d479d4782bda5 |+| 0xf3b4ea1f06c84695 |+| 0x10d2c8ca0c6572b35 |+| done
private theorem cost_12_5 : Band 7 17 12 5 :=
  0xb626e2fc58d0c9f7 |+| 0xb6222372f9f57863 |+| 0xb61d63e99b1b9e67 |+| 0xb618a4603c433c03 |+| 0xb613e4d6dd6c5137 |+| 0xb60f254d7e96de03 |+| 0xd20f2f30092aa153 |+| 0xee0f39129436b353 |+| 0x10a0f42f51fbb1403 |+| 0x1260f4cd7abb7c363 |+| done
private theorem cost_12_6 : Band 6 17 12 6 :=
  0xb9f67bb9e27e6281 |+| 0xb9f1bc474f3312b5 |+| 0xb9ecfcd4bbe93a81 |+| 0xb9e83d6228a0d9e5 |+| 0xb9e37def9559f0e1 |+| 0xb9debe7d02147f75 |+| 0xb9d9ff0a6ed085a1 |+| 0xd681376e035cf139 |+| 0xf3286fd1989c5b41 |+| 0x10fcfa8352e8ec3b9 |+| 0x12c76e098c5342aa1 |+| done
private theorem cost_13_6 : Band 7 8 13 6 :=
  0xea233f4476a51e00 |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 13) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 35642359311725812727 := by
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
  · norm_num [cutoff] at hb
    omega
  · norm_num [cutoff] at hb
    omega
  · norm_num [cutoff] at hb
    omega
  · norm_num [cutoff] at hb
    omega
  · norm_num [cutoff] at hb
    omega
  · norm_num [cutoff] at hb
    omega
  · exact cost_13_6 b (by omega) hb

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
