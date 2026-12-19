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
    (hv : 48175 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

private theorem cutoff_0 : (gap A + 2) * Gq ⟨45, 0, 0⟩ < donorMargin := by
  refine excluded (n := 138) (v := 296132396532) (cofactor_zero 45) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨44, 1, 0⟩ < donorMargin := by
  refine excluded (n := 142) (v := 293570368199) (cofactor_index 44 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨43, 2, 0⟩ < donorMargin := by
  refine excluded (n := 145) (v := 290405511854) (cofactor_index 43 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨41, 3, 0⟩ < donorMargin := by
  refine excluded (n := 152) (v := 292849079334) (cofactor_index 41 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨39, 4, 0⟩ < donorMargin := by
  refine excluded (n := 160) (v := 294257149848) (cofactor_index 39 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨37, 5, 0⟩ < donorMargin := by
  refine excluded (n := 168) (v := 294293524368) (cofactor_index 37 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨35, 6, 0⟩ < donorMargin := by
  refine excluded (n := 178) (v := 292548598686) (cofactor_index 35 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨32, 7, 0⟩ < donorMargin := by
  refine excluded (n := 195) (v := 294036178925) (cofactor_index 32 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨28, 8, 0⟩ < donorMargin := by
  refine excluded (n := 223) (v := 296122590850) (cofactor_index 28 8 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_9 : (gap A + 2) * Gq ⟨23, 9, 0⟩ < donorMargin := by
  refine excluded (n := 217) (v := 295256655940) (cofactor_index 23 9 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_10 : (gap A + 2) * Gq ⟨16, 10, 0⟩ < donorMargin := by
  refine excluded (n := 195) (v := 294916922300) (cofactor_index 16 10 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_11 : (gap A + 2) * Gq ⟨7, 11, 0⟩ < donorMargin := by
  refine excluded (n := 178) (v := 294865278246) (cofactor_index 7 11 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_12 : (gap A + 2) * Gq ⟨6, 12, 0⟩ < donorMargin := by
  refine excluded (n := 163) (v := 273583529280) (cofactor_index 6 12 (by decide)) ?_ (by decide)
  decide +kernel

private def cutoff : ℕ → ℕ
  | 0 => 45
  | 1 => 44
  | 2 => 43
  | 3 => 41
  | 4 => 39
  | 5 => 37
  | 6 => 35
  | 7 => 32
  | 8 => 28
  | 9 => 23
  | 10 => 16
  | _ => 7

private theorem reject {a : Jn}
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (dNb hp hB hJ (Nat.zero_le a.C))))

private theorem limits {b j c : ℕ}
    (capacity : 0 < b → donorMargin ≤ (gap A + 2) * Gq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 11 ∧ b < cutoff j := by
  have hj : j ≤ 11 := by
    by_contra! h
    exact reject (a := ⟨b, j, c⟩) capacity (by decide : 0 < 6)
      (show 6 ≤ b by omega) (show 12 ≤ j by omega) cutoff_12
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
  have hp : 0 < cutoff j := by interval_cases j <;> decide
  exact ⟨hj, Nat.lt_of_not_ge fun hb => reject (a := ⟨b, j, c⟩) capacity hp hb le_rfl hc⟩

def lowFee (s : Source) : ℕ := errors A * R₁ s + gap A * H s ^ 2
def regularFee (s : Source) : ℕ := errors A * (2 * R₂ s) + gap A * s.B
def commonFee (a : Jn) : ℕ :=
  lowFee (tariffShape a) + if a.C = 0 then 0 else regularFee (tariffShape a)

def offCommonFee (a : Jn) : ℕ :=
  errors A * properDegree a + gap A * componentCap a

private theorem exact_chart :
    chartCaps = ⟨47971072, 14810743, 6684495⟩ := by
  have ha : a₀ small = 47971072 := rfl
  have hd : D small = 14810743 := rfl
  have he : e small = 6684495 := by
    have hx : t * (small.C - 1) + k - 2 = 6684495 := rfl
    have hy : D small / 2 = 7405371 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 551668567953045072 := by decide +kernel

private def fee (r n : ℕ) := 82900 * r + 48173 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨47971072, 14810743, 6684495⟩) (componentCap a) + 551668567953045072

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82900 := rfl
  have hgap : gap A = 48173 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 20046827264062691924

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 20046827264062691924)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 45 0 0 :=
  0xf78fbaf96c0d44c |+| 0xf7495e312b31fc2 |+| 0xf7030168ea6e392 |+| 0xf6bca5bc0238f5d |+| 0xf6764a0f1a32bdc |+| 0xf62fee62325b90f |+| 0xf5e992b54ab36f6 |+| 0xf5a33708633a591 |+| 0xf55cdb5b7bf04e0 |+| 0xf5167fae94d54e3 |+| 0xf4d02401ade959a |+| 0xf489c854c72c705 |+| 0xf4436ca7e09e924 |+| 0xf3fd10fafa3fbf7 |+| 0xf3b6b54e140ff7e |+| 0xf37059a12e0f3b9 |+| 0xf329fdf4483d8a8 |+| 0xf2e3a247629ae4b |+| 0xf29d469a7d274a2 |+| 0xf256eaed97e2bad |+| 0xf2108f40b2cd36c |+| 0xf1ca3393cde6bdf |+| 0xf183d7e6e92f506 |+| 0xf13d7c3a04a6ee1 |+| 0xf0f7208d204d970 |+| 0xf0b0c4e03c234b3 |+| 0xf06a693358280aa |+| 0xf0240d86745bd55 |+| 0xefddb1d990beab4 |+| 0xef97562cad508c7 |+| 0xef50fa7fca1178e |+| 0xef0a9ed2e701709 |+| 0xeec443260420738 |+| 0xee7de779216e81b |+| 0xee378bcc3eeb9b2 |+| 0xedf1301f5c97bfd |+| 0xedaad4727a72efc |+| 0xed6478c5987d2af |+| 0xed1e1d18b6b6716 |+| 0xecd7c16bd51ec31 |+| 0xec9165bef3b6200 |+| 0xec4b0a12127c883 |+| 0xec04ae653171fba |+| 0xebbe52b850967a5 |+| 0xeb77f70b6fea044 |+| done
private theorem cost_1_0 : Band 1 44 1 0 :=
  0xf60188cef9370f6 |+| 0xf5bb3c276b7699e |+| 0xf574f09b3644a41 |+| 0xf52ea50f0141b98 |+| 0xf4e85982cc6dda3 |+| 0xf4a20df697c9062 |+| 0xf45bc26a63533d5 |+| 0xf41576de2f0c7fc |+| 0xf3cf2b51faf4cd7 |+| 0xf388dfc5c70c266 |+| 0xf342943993528a9 |+| 0xf2fc48ad5fc7fa0 |+| 0xf2b5fd212c6c74b |+| 0xf26fb194f93ffaa |+| 0xf2296608c6428bd |+| 0xf1e31a7c9374284 |+| 0xf19ccef060d4cff |+| 0xf15683642e6482e |+| 0xf11037d7fc23411 |+| 0xf0c9ec4bca110a8 |+| 0xf083a0bf982ddf3 |+| 0xf03d55336679bf2 |+| 0xeff709a734f4aa5 |+| 0xefb0be1b039ea0c |+| 0xef6a728ed277a27 |+| 0xef242702a17faf6 |+| 0xeedddb7670b6c79 |+| 0xee978fea401ceb0 |+| 0xee51445e0fb219b |+| 0xee0af8d1df7653a |+| 0xedc4ad45af6998d |+| 0xed7e61b97f8be94 |+| 0xed38162d4fdd44f |+| 0xecf1caa1205dabe |+| 0xecab7f14f10d1e1 |+| 0xec653388c1eb9b8 |+| 0xec1ee7fc92f9243 |+| 0xebd89c706435b82 |+| 0xeb9250e435a1575 |+| 0xeb4c0558073c01c |+| 0xeb05b9cbd905b77 |+| 0xeabf6e3faafe786 |+| 0xea7922b37d26449 |+| done
private theorem cost_2_0 : Band 2 43 2 0 :=
  0xf471972d68f59a2 |+| 0xf42b5d7f27319d1 |+| 0xf3e523d0e59cab4 |+| 0xf39eea22a436c4b |+| 0xf358b07462ffe96 |+| 0xf31276c621f8195 |+| 0xf2cc3d17e11f548 |+| 0xf2860369a0759af |+| 0xf23fc9bb5ffaeca |+| 0xf1f9900d1faf499 |+| 0xf1b3565edf92b1c |+| 0xf16d1cb09fa5253 |+| 0xf126e3025fe6a3e |+| 0xf0e0a95420572dd |+| 0xf09a6fa5e0f6c30 |+| 0xf05435f7a1c5637 |+| 0xf00dfc4962c30f2 |+| 0xefc7c29b23efc61 |+| 0xef8188ece54b884 |+| 0xef3b4f3ea6d655b |+| 0xeef5159068902e6 |+| 0xeeaedbe22a79125 |+| 0xee68a233ec91018 |+| 0xee226885aed7fbf |+| 0xeddc2ed7714e01a |+| 0xed95f52933f3129 |+| 0xed4fbb7af6c72ec |+| 0xed0981ccb9ca563 |+| 0xecc3481e7cfc88e |+| 0xec7d0e70405dc6d |+| 0xec36d4c203ee100 |+| 0xebf09b13c7ad647 |+| 0xebaa61658b9bc42 |+| 0xeb6427b74fb92f1 |+| 0xeb1dee091405a54 |+| 0xead7b45ad88126b |+| 0xea917aac9d2bb36 |+| 0xea4b40fe62054b5 |+| 0xea050750270dee8 |+| 0xe9becda1ec459cf |+| 0xe97893f3b1ac56a |+| done
private theorem cost_2_1 : Band 1 43 2 1 :=
  0xf6ca7ec0f184c40 |+| 0xf68445b4979cf28 |+| 0xf916a4c16986168 |+| 0xfba903ce3b9e45c |+| 0xfe3b62db0de5804 |+| 0x100cdc1e7e05bc60 |+| 0x1036020f4b301170 |+| 0x105f2800185d5734 |+| 0x10884df0e58d8dac |+| 0x10b173e1b2c0b4d8 |+| 0x10da99d27ff6ccb8 |+| 0x1103bfc34d2fd54c |+| 0x112ce5b41a6bce94 |+| 0x11560ba4e7aab890 |+| 0x117f3195b4ec9340 |+| 0x11a8578682315ea4 |+| 0x11d17d774f791abc |+| 0x11faa3681cc3c788 |+| 0x1223c958ea116508 |+| 0x124cef49b761f33c |+| 0x1276153a84b57224 |+| 0x129f3b2b520be1c0 |+| 0x12c8611c1f654210 |+| 0x12f1870cecc19314 |+| 0x131aacfdba20d4cc |+| 0x1343d2ee87830738 |+| 0x136cf8df54e82a58 |+| 0x13961ed022503e2c |+| 0x13bf44c0efbb42b4 |+| 0x13e86ab1bd2937f0 |+| 0x141190a28a9a1de0 |+| 0x143ab693580df484 |+| 0x1463dc842584bbdc |+| 0x148d0274f2fe73e8 |+| 0x14b62865c07b1ca8 |+| 0x14df4e568dfab61c |+| 0x150874475b7d4044 |+| 0x15319a382902bb20 |+| 0x155ac028f68b26b0 |+| 0x1583e619c41682f4 |+| 0x15ad0c0a91a4cfec |+| 0x15d631fb5f360d98 |+| done
private theorem cost_3_0 : Band 3 41 3 0 :=
  0xf2e3b856935b669 |+| 0xf29d8f6aedff5dc |+| 0xf257667f48d2603 |+| 0xf2113d93a3d46de |+| 0xf1cb14a7ff0586d |+| 0xf184ebbc5a65ab0 |+| 0xf13ec2d0b5f4da7 |+| 0xf0f899e511b3152 |+| 0xf0b270f96da05b1 |+| 0xf06c480dc9bcac4 |+| 0xf0261f22260808b |+| 0xefdff6368282706 |+| 0xef99cd4adf2be35 |+| 0xef53a45f3c04618 |+| 0xef0d7b73990beaf |+| 0xeec75287f6427fa |+| 0xee81299c53a81f9 |+| 0xee3b00b0b13ccac |+| 0xedf4d7c50f00813 |+| 0xedaeaed96cf342e |+| 0xed6885edcb150fd |+| 0xed225d022965e80 |+| 0xecdc341687e5cb7 |+| 0xec960b2ae694ba2 |+| 0xec4fe23f4572b41 |+| 0xec09b953a47fb94 |+| 0xebc3906803bbc9b |+| 0xeb7d677c6326e56 |+| 0xeb373e90c2c10c5 |+| 0xeaf115a5228a3e8 |+| 0xeaaaecb982827bf |+| 0xea64c3cde2a9c4a |+| 0xea1e9ae24300189 |+| 0xe9d871f6a38577c |+| 0xe992490b0439e23 |+| 0xe94c201f651d57e |+| 0xe905f733c62fd8d |+| 0xe8bfce482771650 |+| done
private theorem cost_3_1 : Band 2 41 3 1 :=
  0x10377a744d091b1e |+| 0x103317e5929c4b38 |+| 0x10f917a7bdacd92c |+| 0x11bf1769e8c057d4 |+| 0x1285172c13d6c730 |+| 0x134b16ee3ef02740 |+| 0x141116b06a0c7804 |+| 0x14d71672952bb97c |+| 0x159d1634c04deba8 |+| 0x166315f6eb730e88 |+| 0x172915b9169b221c |+| 0x17ef157b41c62664 |+| 0x18b5153d6cf41b60 |+| 0x197b14ff98250110 |+| 0x1a4114c1c358d774 |+| 0x1b071483ee8f9e8c |+| 0x1bcd144619c95658 |+| 0x1c9314084505fed8 |+| 0x1d5913ca7045980c |+| 0x1e1f138c9b8821f4 |+| 0x1ee5134ec6cd9c90 |+| 0x1fab1310f21607e0 |+| 0x207112d31d6163e4 |+| 0x2137129548afb09c |+| 0x21fd12577400ee08 |+| 0x22c312199f551c28 |+| 0x238911dbcaac3afc |+| 0x244f119df6064a84 |+| 0x2515116021634ac0 |+| 0x25db11224cc33bb0 |+| 0x26a110e478261d54 |+| 0x276710a6a38befac |+| 0x282d1068cef4b2b8 |+| 0x28f3102afa606678 |+| 0x29b90fed25cf0aec |+| 0x2a7f0faf5140a014 |+| 0x2b450f717cb525f0 |+| 0x2c0b0f33a82c9c80 |+| 0x2cd10ef5d3a703c4 |+| done
private theorem cost_4_0 : Band 4 39 4 0 :=
  0xf1547e47523b46c |+| 0xf10e67db89b1dd7 |+| 0xf0c8516fc1577f6 |+| 0xf0823b03f92c2c9 |+| 0xf03c2498312fe50 |+| 0xeff60e2c6962a8b |+| 0xefaff7c0a1c477a |+| 0xef69e154da5551d |+| 0xef23cae91315374 |+| 0xeeddb47d4c0427f |+| 0xee979e11852223e |+| 0xee5187a5be6f2b1 |+| 0xee0b7139f7eb3d8 |+| 0xedc55ace31965b3 |+| 0xed7f44626b70842 |+| 0xed392df6a579b85 |+| 0xecf3178adfb1f7c |+| 0xecad011f1a19427 |+| 0xec66eab354af986 |+| 0xec20d4478f74f99 |+| 0xebdabddbca69660 |+| 0xeb94a770058cddb |+| 0xeb4e910440df60a |+| 0xeb087a987c60eed |+| 0xeac2642cb811884 |+| 0xea7c4dc0f3f12cf |+| 0xea3637552fffdce |+| 0xe9f020e96c3d981 |+| 0xe9aa0a7da8aa5e8 |+| 0xe963f411e546303 |+| 0xe91ddda622110d2 |+| 0xe8d7c73a5f0af55 |+| 0xe891b0ce9c33e8c |+| 0xe84b9a62d98be77 |+| 0xe80583f71712f16 |+| done
private theorem cost_4_1 : Band 3 39 4 1 :=
  0x11a928561017c1c0 |+| 0x11a4c6e534e349c0 |+| 0x130cafd564069cbc |+| 0x147498c5932ce06c |+| 0x15dc81b5c25614d0 |+| 0x17446aa5f18239e8 |+| 0x18ac539620b14fb4 |+| 0x1a143c864fe35634 |+| 0x1b7c25767f184d68 |+| 0x1ce40e66ae503550 |+| 0x1e4bf756dd8b0dec |+| 0x1fb3e0470cc8d73c |+| 0x211bc9373c099140 |+| 0x2283b2276b4d3bf8 |+| 0x23eb9b179a93d764 |+| 0x25538407c9dd6384 |+| 0x26bb6cf7f929e058 |+| 0x282355e828794de0 |+| 0x298b3ed857cbac1c |+| 0x2af327c88720fb0c |+| 0x2c5b10b8b6793ab0 |+| 0x2dc2f9a8e5d46b08 |+| 0x2f2ae29915328c14 |+| 0x3092cb8944939dd4 |+| 0x31fab47973f7a048 |+| 0x33629d69a35e9370 |+| 0x34ca8659d2c8774c |+| 0x36326f4a02354bdc |+| 0x379a583a31a51120 |+| 0x3902412a6117c718 |+| 0x3a6a2a1a908d6dc4 |+| 0x3bd2130ac0060524 |+| 0x3d39fbfaef818d38 |+| 0x3ea1e4eb1f000600 |+| 0x4009cddb4e816f7c |+| 0x4171b6cb7e05c9ac |+| done
private theorem cost_4_2 : Band 2 39 4 2 :=
  0x12dadcb83458a1c2 |+| 0x12d67b632d295c1c |+| 0x12d21a0e25fb8ed0 |+| 0x14e0fa5bf28b27c0 |+| 0x16efdaa9bf297434 |+| 0x18febaf78bd6742c |+| 0x1b0d9b45589227a8 |+| 0x1d1c7b93255c8ea8 |+| 0x1f2b5be0f235a92c |+| 0x213a3c2ebf1d7734 |+| 0x23491c7c8c13f8c0 |+| 0x2557fcca59192dd0 |+| 0x2766dd18262d1664 |+| 0x2975bd65f34fb27c |+| 0x2b849db3c0810218 |+| 0x2d937e018dc10538 |+| 0x2fa25e4f5b0fbbdc |+| 0x31b13e9d286d2604 |+| 0x33c01eeaf5d943b0 |+| 0x35ceff38c35414e0 |+| 0x37dddf8690dd9994 |+| 0x39ecbfd45e75d1cc |+| 0x3bfba0222c1cbd88 |+| 0x3e0a806ff9d25cc8 |+| 0x401960bdc796af8c |+| 0x4228410b9569b5d4 |+| 0x44372159634b6fa0 |+| 0x464601a7313bdcf0 |+| 0x4854e1f4ff3afdc4 |+| 0x4a63c242cd48d21c |+| 0x4c72a2909b6559f8 |+| 0x4e8182de69909558 |+| 0x5090632c37ca843c |+| 0x529f437a061326a4 |+| 0x54ae23c7d46a7c90 |+| 0x56bd0415a2d08600 |+| 0x58cbe463714542f4 |+| done
private theorem cost_5_0 : Band 5 37 5 0 :=
  0xefc6f2c419bd14f |+| 0xef80ed1aed9b9fe |+| 0xef3ae771c1a9361 |+| 0xeef4e1c895e5d78 |+| 0xeeaedc1f6a51843 |+| 0xee68d6763eec3c2 |+| 0xee22d0cd13b5ff5 |+| 0xeddccb23e8aecdc |+| 0xed96c57abdd6a77 |+| 0xed50bfd1932d8c6 |+| 0xed0aba2868b37c9 |+| 0xecc4b47f3e68780 |+| 0xec7eaed6144c7eb |+| 0xec38a92cea5f90a |+| 0xebf2a383c0a1add |+| 0xebac9dda9712d64 |+| 0xeb6698316db309f |+| 0xeb209288448248e |+| 0xeada8cdf1b80931 |+| 0xea948735f2ade88 |+| 0xea4e818cca0a493 |+| 0xea087be3a195b52 |+| 0xe9c2763a79502c5 |+| 0xe97c70915139aec |+| 0xe9366ae829523c7 |+| 0xe8f0653f0199d56 |+| 0xe8aa5f95da10799 |+| 0xe86459ecb2b6290 |+| 0xe81e54438b8ae3b |+| 0xe7d84e9a648ea9a |+| 0xe79248f13dc17ad |+| 0xe74c43481723574 |+| done
private theorem cost_5_1 : Band 4 37 5 1 :=
  0x13bcdf60667fa57a |+| 0x13b87ef1967cdaac |+| 0x15c250f3f5ac47fc |+| 0x17cc22f654dea600 |+| 0x19d5f4f8b413f4b8 |+| 0x1bdfc6fb134c3424 |+| 0x1de998fd72876444 |+| 0x1ff36affd1c58518 |+| 0x21fd3d02310696a0 |+| 0x24070f04904a98dc |+| 0x2610e106ef918bcc |+| 0x281ab3094edb6f70 |+| 0x2a24850bae2843c8 |+| 0x2c2e570e0d7808d4 |+| 0x2e3829106ccabe94 |+| 0x3041fb12cc206508 |+| 0x324bcd152b78fc30 |+| 0x34559f178ad4840c |+| 0x365f7119ea32fc9c |+| 0x3869431c499465e0 |+| 0x3a73151ea8f8bfd8 |+| 0x3c7ce72108600a84 |+| 0x3e86b92367ca45e4 |+| 0x40908b25c73771f8 |+| 0x429a5d2826a78ec0 |+| 0x44a42f2a861a9c3c |+| 0x46ae012ce5909a6c |+| 0x48b7d32f45098950 |+| 0x4ac1a531a48568e8 |+| 0x4ccb773404043934 |+| 0x4ed549366385fa34 |+| 0x50df1b38c30aabe8 |+| 0x52e8ed3b22924e50 |+| done
private theorem cost_5_2 : Band 3 37 5 2 :=
  0x176c17557fa519ee |+| 0x1767b70283a7817a |+| 0x176356af87ab6160 |+| 0x1b01eccd9d3b5184 |+| 0x1ea082ebb2d9f52c |+| 0x223f1909c8874c58 |+| 0x25ddaf27de435708 |+| 0x297c4545f40e153c |+| 0x2d1adb6409e786f4 |+| 0x30b971821fcfac30 |+| 0x345807a035c684f0 |+| 0x37f69dbe4bcc1134 |+| 0x3b9533dc61e050fc |+| 0x3f33c9fa78034448 |+| 0x42d260188e34eb18 |+| 0x4670f636a475456c |+| 0x4a0f8c54bac45344 |+| 0x4dae2272d12214a0 |+| 0x514cb890e78e8980 |+| 0x54eb4eaefe09b1e4 |+| 0x5889e4cd14938dcc |+| 0x5c287aeb2b2c1d38 |+| 0x5fc7110941d36028 |+| 0x6365a7275889569c |+| 0x67043d456f4e0094 |+| 0x6aa2d36386215e10 |+| 0x6e4169819d036f10 |+| 0x71dfff9fb3f43394 |+| 0x757e95bdcaf3ab9c |+| 0x791d2bdbe201d728 |+| 0x7cbbc1f9f91eb638 |+| 0x805a5818104a48cc |+| 0x83f8ee3627848ee4 |+| 0x879784543ecd8880 |+| done
private theorem cost_6_0 : Band 6 35 6 0 :=
  0xee386fa53e51296 |+| 0xedf27c7bef0253d |+| 0xedac89529fe2898 |+| 0xed66962950f1ca7 |+| 0xed20a300023016a |+| 0xecdaafd6b39d6e1 |+| 0xec94bcad6539d0c |+| 0xec4ec98417053eb |+| 0xec08d65ac8ffb7e |+| 0xebc2e3317b293c5 |+| 0xeb7cf0082d81cc0 |+| 0xeb36fcdee00966f |+| 0xeaf109b592c00d2 |+| 0xeaab168c45a5be9 |+| 0xea652362f8ba7b4 |+| 0xea1f3039abfe433 |+| 0xe9d93d105f71166 |+| 0xe99349e71312f4d |+| 0xe94d56bdc6e3de8 |+| 0xe90763947ae3d37 |+| 0xe8c1706b2f12d3a |+| 0xe87b7d41e370df1 |+| 0xe8358a1897fdf5c |+| 0xe7ef96ef4cba17b |+| 0xe7a9a3c601a544e |+| 0xe763b09cb6bf7d5 |+| 0xe71dbd736c08c10 |+| 0xe6d7ca4a21810ff |+| 0xe691d720d7286a2 |+| done
private theorem cost_6_1 : Band 5 35 6 1 :=
  0x167268bd3c74c580 |+| 0x166e096c4baa5298 |+| 0x1919c49caeec84f0 |+| 0x1bc57fcd1231a7fc |+| 0x1e713afd7579bbbc |+| 0x211cf62dd8c4c030 |+| 0x23c8b15e3c12b558 |+| 0x26746c8e9f639b34 |+| 0x292027bf02b771c4 |+| 0x2bcbe2ef660e3908 |+| 0x2e779e1fc967f100 |+| 0x312359502cc499ac |+| 0x33cf14809024330c |+| 0x367acfb0f386bd20 |+| 0x39268ae156ec37e8 |+| 0x3bd24611ba54a364 |+| 0x3e7e01421dbfff94 |+| 0x4129bc72812e4c78 |+| 0x43d577a2e49f8a10 |+| 0x468132d34813b85c |+| 0x492cee03ab8ad75c |+| 0x4bd8a9340f04e710 |+| 0x4e8464647281e778 |+| 0x51301f94d601d894 |+| 0x53dbdac53984ba64 |+| 0x568795f59d0a8ce8 |+| 0x5933512600935020 |+| 0x5bdf0c56641f040c |+| 0x5e8ac786c7ada8ac |+| 0x613682b72b3f3e00 |+| done
private theorem cost_6_2 : Band 4 35 6 2 :=
  0x1d9c188c0d37e3fe |+| 0x1d97b956f072a370 |+| 0x1d935a21d3aedb3c |+| 0x22c6b56cd85febe8 |+| 0x27fa10b7dd1fb018 |+| 0x2d2d6c02e1ee27cc |+| 0x3260c74de6cb5304 |+| 0x37942298ebb731c0 |+| 0x3cc77de3f0b1c400 |+| 0x41fad92ef5bb09c4 |+| 0x472e3479fad3030c |+| 0x4c618fc4fff9afd8 |+| 0x5194eb10052f1028 |+| 0x56c8465b0a7323fc |+| 0x5bfba1a60fc5eb54 |+| 0x612efcf115276630 |+| 0x6662583c1a979490 |+| 0x6b95b38720167674 |+| 0x70c90ed225a40bdc |+| 0x75fc6a1d2b4054c8 |+| 0x7b2fc56830eb5138 |+| 0x806320b336a5012c |+| 0x85967bfe3c6d64a4 |+| 0x8ac9d74942447ba0 |+| 0x8ffd3294482a4620 |+| 0x95308ddf4e1ec424 |+| 0x9a63e92a5421f5ac |+| 0x9f9744755a33dab8 |+| 0xa4ca9fc060547348 |+| 0xa9fdfb0b6683bf5c |+| 0xaf3156566cc1bef4 |+| done
private theorem cost_6_3 : Band 3 35 6 3 :=
  0x1f74c48887ebee0f |+| 0x1f70656f3f2bdfdb |+| 0x1f6c0655f66d4a01 |+| 0x1f67a73cadb02c81 |+| 0x2541fac3f0bc5177 |+| 0x2b1c4e4b33eeaf91 |+| 0x30f6a1d2774746cf |+| 0x36d0f559bac61731 |+| 0x3cab48e0fe6b20b7 |+| 0x42859c6842366361 |+| 0x485fefef8627df2f |+| 0x4e3a4376ca3f9421 |+| 0x541496fe0e7d8237 |+| 0x59eeea8552e1a971 |+| 0x5fc93e0c976c09cf |+| 0x65a39193dc1ca351 |+| 0x6b7de51b20f375f7 |+| 0x715838a265f081c1 |+| 0x77328c29ab13c6af |+| 0x7d0cdfb0f05d44c1 |+| 0x82e7333835ccfbf7 |+| 0x88c186bf7b62ec51 |+| 0x8e9bda46c11f15cf |+| 0x94762dce07017871 |+| 0x9a5081554d0a1437 |+| 0xa02ad4dc9338e921 |+| 0xa6052863d98df72f |+| 0xabdf7beb20093e61 |+| 0xb1b9cf7266aabeb7 |+| 0xb79422f9ad727831 |+| 0xbd6e7680f4606acf |+| 0xc348ca083b749691 |+| done
private theorem cost_7_0 : Band 7 32 7 0 :=
  0xec876d040fe2f85 |+| 0xec418c5a9d66c24 |+| 0xebfbabb12b19977 |+| 0xebb5cb07b8fb77e |+| 0xeb6fea5e470c639 |+| 0xeb2a09b4d54c5a8 |+| 0xeae4290b63bb5cb |+| 0xea9e4861f2596a2 |+| 0xea5867b8812682d |+| 0xea12870f1022a6c |+| 0xe9cca6659f4dd5f |+| 0xe986c5bc2ea8106 |+| 0xe940e512be31561 |+| 0xe8fb04694de9a70 |+| 0xe8b523bfddd1033 |+| 0xe86f43166de76aa |+| 0xe829626cfe2cdd5 |+| 0xe7e381c38ea15b4 |+| 0xe79da11a1f44e47 |+| 0xe757c070b01778e |+| 0xe711dfc74119189 |+| 0xe6cbff1dd249c38 |+| 0xe6861e7463a979b |+| 0xe6403dcaf5383b2 |+| 0xe5fa5d2186f607d |+| done
private theorem cost_7_1 : Band 6 32 7 1 :=
  0x19c9f508d9399f76 |+| 0x19c596b9f3a0d9c0 |+| 0x1d133afc86ef266c |+| 0x2060df3f1a4063cc |+| 0x23ae8381ad9491e0 |+| 0x26fc27c440ebb0a8 |+| 0x2a49cc06d445c024 |+| 0x2d97704967a2c054 |+| 0x30e5148bfb02b138 |+| 0x3432b8ce8e6592d0 |+| 0x37805d1121cb651c |+| 0x3ace0153b534281c |+| 0x3e1ba596489fdbd0 |+| 0x416949d8dc0e8038 |+| 0x44b6ee1b6f801554 |+| 0x4804925e02f49b24 |+| 0x4b5236a0966c11a8 |+| 0x4e9fdae329e678e0 |+| 0x51ed7f25bd63d0cc |+| 0x553b236850e4196c |+| 0x5888c7aae46752c0 |+| 0x5bd66bed77ed7cc8 |+| 0x5f2410300b769784 |+| 0x6271b4729f02a2f4 |+| 0x65bf58b532919f18 |+| 0x690cfcf7c6238bf0 |+| done
private theorem cost_7_2 : Band 5 32 7 2 :=
  0x2560feea193246a6 |+| 0x255ca0b7079eb34a |+| 0x25584283f60c9848 |+| 0x2c2062e015d81ec8 |+| 0x32e8833c35b258cc |+| 0x39b0a398559b4654 |+| 0x4078c3f47592e760 |+| 0x4740e45095993bf0 |+| 0x4e0904acb5ae4404 |+| 0x54d12508d5d1ff9c |+| 0x5b994564f6046eb8 |+| 0x626165c116459158 |+| 0x6929861d3695677c |+| 0x6ff1a67956f3f124 |+| 0x76b9c6d577612e50 |+| 0x7d81e73197dd1f00 |+| 0x844a078db867c334 |+| 0x8b1227e9d9011aec |+| 0x91da4845f9a92628 |+| 0x98a268a21a5fe4e8 |+| 0x9f6a88fe3b25572c |+| 0xa632a95a5bf97cf4 |+| 0xacfac9b67cdc5640 |+| 0xb3c2ea129dcde310 |+| 0xba8b0a6ebece2364 |+| 0xc1532acadfdd173c |+| 0xc81b4b2700fabe98 |+| done
private theorem cost_7_3 : Band 4 32 7 3 :=
  0x2aa4fcc24a6b22c7 |+| 0x2aa09eab0cdcc1c5 |+| 0x2a9c4093cf4fd91d |+| 0x2a97e27c91c468cf |+| 0x32f4c823fd85d109 |+| 0x3b51adcb696d7267 |+| 0x43ae9372d57b4ce9 |+| 0x4c0b791a41af608f |+| 0x54685ec1ae09ad59 |+| 0x5cc544691a8a3347 |+| 0x65222a108730f259 |+| 0x6d7f0fb7f3fdea8f |+| 0x75dbf55f60f11be9 |+| 0x7e38db06ce0a8667 |+| 0x8695c0ae3b4a2a09 |+| 0x8ef2a655a8b006cf |+| 0x974f8bfd163c1cb9 |+| 0x9fac71a483ee6bc7 |+| 0xa809574bf1c6f3f9 |+| 0xb0663cf35fc5b54f |+| 0xb8c3229acdeaafc9 |+| 0xc12008423c35e367 |+| 0xc97cede9aaa75029 |+| 0xd1d9d391193ef60f |+| 0xda36b93887fcd519 |+| 0xe2939edff6e0ed47 |+| 0xeaf0848765eb3e99 |+| 0xf34d6a2ed51bc90f |+| done
private theorem cost_8_0 : Band 8 28 8 0 :=
  0xeaf970c47649d30 |+| 0xeab3a29ae0a03c7 |+| 0xea6dd4714b25b12 |+| 0xea280647b5da311 |+| 0xe9e2381e20bdbc4 |+| 0xe99c69f48bd052b |+| 0xe9569bcaf711f46 |+| 0xe910cda16282a15 |+| 0xe8caff77ce22598 |+| 0xe885314e39f11cf |+| 0xe83f6324a5eeeba |+| 0xe7f994fb121bc59 |+| 0xe7b3c6d17e77aac |+| 0xe76df8a7eb029b3 |+| 0xe7282a7e57bc96e |+| 0xe6e25c54c4a59dd |+| 0xe69c8e2b31bdb00 |+| 0xe656c0019f04cd7 |+| 0xe610f1d80c7af62 |+| 0xe5cb23ae7a202a1 |+| done
private theorem cost_8_1 : Band 7 28 8 1 :=
  0x1dc359e0c21538e0 |+| 0x1dbefcafbbb4cb10 |+| 0x21ae8a205315dcc4 |+| 0x259e1790ea79df2c |+| 0x298da50181e0d248 |+| 0x2d7d3272194ab618 |+| 0x316cbfe2b0b78a9c |+| 0x355c4d5348274fd4 |+| 0x394bdac3df9a05c0 |+| 0x3d3b6834770fac60 |+| 0x412af5a50e8843b4 |+| 0x451a8315a603cbbc |+| 0x490a10863d824478 |+| 0x4cf99df6d503ade8 |+| 0x50e92b676c88080c |+| 0x54d8b8d8040f52e4 |+| 0x58c846489b998e70 |+| 0x5cb7d3b93326bab0 |+| 0x60a76129cab6d7a4 |+| 0x6496ee9a6249e54c |+| 0x68867c0af9dfe3a8 |+| done
private theorem cost_8_2 : Band 6 28 8 2 :=
  0x2eba93998fc8411a |+| 0x2eb636845d6d05a4 |+| 0x2eb1d96f2b134288 |+| 0x370ebef839ffe990 |+| 0x3f6ba48148fb441c |+| 0x47c88a0a5805522c |+| 0x50256f93671e13c0 |+| 0x5882551c764588d8 |+| 0x60df3aa5857bb174 |+| 0x693c202e94c08d94 |+| 0x719905b7a4141d38 |+| 0x79f5eb40b3766060 |+| 0x8252d0c9c2e7570c |+| 0x8aafb652d267013c |+| 0x930c9bdbe1f55ef0 |+| 0x9b698164f1927028 |+| 0xa3c666ee013e34e4 |+| 0xac234c7710f8ad24 |+| 0xb480320020c1d8e8 |+| 0xbcdd17893099b830 |+| 0xc539fd1240804afc |+| 0xcd96e29b5075914c |+| done
private theorem cost_8_3 : Band 5 28 8 3 :=
  0x386be72600ffb413 |+| 0x38678a2ca2a9aaf7 |+| 0x38632d3344551a35 |+| 0x385ed039e60201cd |+| 0x4343575e2099769f |+| 0x4e27de825b572495 |+| 0x590c65a6963b0baf |+| 0x63f0eccad1452bed |+| 0x6ed573ef0c75854f |+| 0x79b9fb1347cc17d5 |+| 0x849e82378348e37f |+| 0x8f83095bbeebe84d |+| 0x9a67907ffab5263f |+| 0xa54c17a436a49d55 |+| 0xb0309ec872ba4d8f |+| 0xbb1525ecaef636ed |+| 0xc5f9ad10eb58596f |+| 0xd0de343527e0b515 |+| 0xdbc2bb59648f49df |+| 0xe6a7427da16417cd |+| 0xf18bc9a1de5f1edf |+| 0xfc7050c61b805f15 |+| 0x10754d7ea58c7d86f |+| done
private theorem cost_8_4 : Band 4 28 8 4 :=
  0x3aeb8d7488c96d14 |+| 0x3ae73096fe789652 |+| 0x3ae2d3b9742937ea |+| 0x3ade76dbe9db51dc |+| 0x3ada19fe5f8ee428 |+| 0x46659a7a31004498 |+| 0x51f11af602bb269c |+| 0x5d7c9b71d4bf8a34 |+| 0x69081beda70d6f60 |+| 0x74939c6979a4d620 |+| 0x801f1ce54c85be74 |+| 0x8baa9d611fb0285c |+| 0x97361ddcf32413d8 |+| 0xa2c19e58c6e180e8 |+| 0xae4d1ed49ae86f8c |+| 0xb9d89f506f38dfc4 |+| 0xc5641fcc43d2d190 |+| 0xd0efa04818b644f0 |+| 0xdc7b20c3ede339e4 |+| 0xe806a13fc359b06c |+| 0xf39221bb9919a888 |+| 0xff1da2376f232238 |+| 0x10aa922b345761d7c |+| 0x11634a32f1c129a54 |+| done
private theorem cost_9_0 : Band 9 23 9 0 :=
  0xe948f50289ae683 |+| 0xe9033958d0d7712 |+| 0xe8bd7daf182f855 |+| 0xe877c2055fb6a4c |+| 0xe832065ba76ccf7 |+| 0xe7ec4ab1ef52056 |+| 0xe7a68f083766469 |+| 0xe760d35e7fa9930 |+| 0xe71b17b4c81beab |+| 0xe6d55c0b10bd4da |+| 0xe68fa061598dbbd |+| 0xe649e4b7a28d354 |+| 0xe604290debbbb9f |+| 0xe5be6d64351949e |+| done
private theorem cost_9_1 : Band 8 23 9 1 :=
  0x225c7ec68c064902 |+| 0x225822b364de3318 |+| 0x26e99952005209d4 |+| 0x2b7b0ff09bc8d144 |+| 0x300c868f37428968 |+| 0x349dfd2dd2bf3240 |+| 0x392f73cc6e3ecbcc |+| 0x3dc0ea6b09c1560c |+| 0x42526109a546d100 |+| 0x46e3d7a840cf3ca8 |+| 0x4b754e46dc5a9904 |+| 0x5006c4e577e8e614 |+| 0x54983b84137a23d8 |+| 0x5929b222af0e5250 |+| 0x5dbb28c14aa5717c |+| done
private theorem cost_9_2 : Band 7 23 9 2 :=
  0x39a90736b83c50fe |+| 0x39a4ab239112c2ba |+| 0x39a04f1069eaacd0 |+| 0x4391f9aa93f1c9ac |+| 0x4d83a444be079a0c |+| 0x57754edee82c1df0 |+| 0x6166f979125f5558 |+| 0x6b58a4133ca14044 |+| 0x754a4ead66f1deb4 |+| 0x7f3bf947915130a8 |+| 0x892da3e1bbbf3620 |+| 0x931f4e7be63bef1c |+| 0x9d10f91610c75b9c |+| 0xa702a3b03b617ba0 |+| 0xb0f44e4a660a4f28 |+| 0xbae5f8e490c1d634 |+| done
private theorem cost_9_3 : Band 6 23 9 3 :=
  0x48ba930115b0ca07 |+| 0x48b63709c28c6e1d |+| 0x48b1db126f698a8d |+| 0x48ad7f1b1c481f57 |+| 0x5619a7a051aef60d |+| 0x6385d025873c05e7 |+| 0x70f1f8aabcef4ee5 |+| 0x7e5e212ff2c8d107 |+| 0x8bca49b528c88c4d |+| 0x9936723a5eee80b7 |+| 0xa6a29abf953aae45 |+| 0xb40ec344cbad14f7 |+| 0xc17aebca0245b4cd |+| 0xcee7144f39048dc7 |+| 0xdc533cd46fe99fe5 |+| 0xe9bf6559a6f4eb27 |+| 0xf72b8ddede266f8d |+| done
private theorem cost_9_4 : Band 5 23 9 4 :=
  0x4f935a345aab2a0c |+| 0x4f8efe58db8c007c |+| 0x4f8aa27d5c6e4f46 |+| 0x4f8646a1dd52166a |+| 0x4f81eac65e3755e8 |+| 0x5e82da032cb9763c |+| 0x6d83c93ffb851824 |+| 0x7c84b87cca9a3ba0 |+| 0x8b85a7b999f8e0b0 |+| 0x9a8696f669a10754 |+| 0xa98786333992af8c |+| 0xb888757009cdd958 |+| 0xc78964acda5284b8 |+| 0xd68a53e9ab20b1ac |+| 0xe58b43267c386034 |+| 0xf48c32634d999050 |+| 0x1038d21a01f444200 |+| 0x1128e10dcf1387544 |+| done
private theorem cost_10_0 : Band 10 16 10 0 :=
  0xe7bb7fa231e8092 |+| 0xe775d67855e3b19 |+| 0xe7302d4e7a0e654 |+| 0xe6ea84249e68243 |+| 0xe6a4dafac2f0ee6 |+| 0xe65f31d0e7a8c3d |+| done
private theorem cost_10_1 : Band 9 16 10 1 :=
  0x2799bc18758a44f0 |+| 0x279561232d9a86ec |+| 0x2cc8c0efcd2122b0 |+| 0x31fc20bc6caaaf28 |+| 0x372f80890c372c54 |+| 0x3c62e055abc69a34 |+| 0x419640224b58f8c8 |+| done
private theorem cost_10_2 : Band 8 16 10 2 :=
  0x462c2f5f17d57bd6 |+| 0x4627d469cfe44578 |+| 0x4623797487f48774 |+| 0x51a9e93ba11cc4d8 |+| 0x5d305902ba53b5c0 |+| 0x68b6c8c9d3995a2c |+| 0x743d3890ecedb21c |+| 0x7fc3a8580650bd90 |+| done
private theorem cost_10_3 : Band 7 16 10 3 :=
  0x5b90c97d74b263d7 |+| 0x5b8c6ea400c65fd3 |+| 0x5b8813ca8cdbd429 |+| 0x5b83b8f118f2c0d9 |+| 0x6b7782f31d2fa427 |+| 0x7b6b4cf52192c099 |+| 0x8b5f16f7261c162f |+| 0x9b52e0f92acba4e9 |+| 0xab46aafb2fa16cc7 |+| done
private theorem cost_10_4 : Band 6 16 10 4 :=
  0x67c9c4ffc717ded8 |+| 0x67c56a4227310d2e |+| 0x67c10f84874bb3de |+| 0x67bcb4c6e767d2e8 |+| 0x67b85a0947856a4c |+| 0x7a33c763b93913d8 |+| 0x8caf34be2b363ef8 |+| 0x9f2aa2189d7cebac |+| 0xb1a60f73100d19f4 |+| 0xc4217ccd82e6c9d0 |+| done
private theorem cost_10_5 : Band 5 16 10 5 :=
  0x6af0696bd403cc4d |+| 0x6aec0eca08222cfd |+| 0x6ae7b4283c420607 |+| 0x6ae359867063576b |+| 0x6adefee4a4862129 |+| 0x6adaa442d8aa6341 |+| 0x7dfd0c612e6f0487 |+| 0x911f747f84ac32a1 |+| 0xa441dc9ddb61ed8f |+| 0xb76444bc32903551 |+| 0xca86acda8a3709e7 |+| done
private theorem cost_11_5 : Band 6 7 11 5 :=
  0x8be863079a6567c1 |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 11) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 20046827264062691924 := by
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
  · simp only [cutoff] at hb; omega
  · simp only [cutoff] at hb; omega
  · simp only [cutoff] at hb; omega
  · simp only [cutoff] at hb; omega
  · simp only [cutoff] at hb; omega
  · exact cost_11_5 b (by omega) hb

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
