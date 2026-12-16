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
    (hv : 48496 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

local notation:65 s:65 " +[" len "," val "]" => extendSum (n := len) (y := val) s rfl

private theorem cutoff_0 : (gap A + 2) * Gq ⟨30, 0, 0⟩ < donorMargin := by
  refine excluded (n := 208) (v := 445462809610) (cofactor_zero 30) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨29, 1, 0⟩ < donorMargin := by
  refine excluded (n := 215) (v := 439364797608) (cofactor_index 29 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨27, 2, 0⟩ < donorMargin := by
  refine excluded (n := 231) (v := 445397014980) (cofactor_index 27 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨25, 3, 0⟩ < donorMargin := by
  refine excluded (n := 250) (v := 447760776084) (cofactor_index 25 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨23, 4, 0⟩ < donorMargin := by
  refine excluded (n := 271) (v := 444565280874) (cofactor_index 23 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨20, 5, 0⟩ < donorMargin := by
  refine excluded (n := 312) (v := 445117109434) (cofactor_index 20 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨15, 6, 0⟩ < donorMargin := by
  refine excluded (n := 326) (v := 447000201738) (cofactor_index 15 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨7, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 448799285830) (cofactor_index 7 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨4, 8, 0⟩ < donorMargin := by
  refine excluded (n := 244) (v := 411638205300) (cofactor_index 4 8 (by decide)) ?_ (by decide)
  decide +kernel
private def cutoff : ℕ → ℕ
  | 0 => 30
  | 1 => 29
  | 2 => 27
  | 3 => 25
  | 4 => 23
  | 5 => 20
  | 6 => 15
  | _ => 7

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

private theorem low_eq : lowFee small = 49071813691314498 := by decide +kernel

private def fee (r n : ℕ) := 82579 * r + 48494 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨27262249, 7995181, 3538851⟩) (componentCap a) + 49071813691314498

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82579 := rfl
  have hgap : gap A = 48494 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 4750551695750881621

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 4750551695750881621)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail


private theorem cost_0_0 : Band 0 30 0 0 :=
  0x313babcd1871a90 |+| 0x3116521e16533f2 |+| 0x30f0f86f144c830 |+| 0x30cb9fda51f6140 |+| 0x30a647458fcf008 |+| 0x3080eeb0cdd7488 |+| 0x305b961c0c0eec0 |+| 0x30363d874a75eb0 |+| 0x3010e4f2890c458 |+| 0x2feb8c5dc7d1fb8 |+| 0x2fc633c906c70d0 |+| 0x2fa0db3445eb7a0 |+| 0x2f7b829f853f428 |+| 0x2f562a0ac4c2668 |+| 0x2f30d1760474e60 |+| 0x2f0b78e14456c10 |+| 0x2ee6204c8467f78 |+| 0x2ec0c7b7c4a8898 |+| 0x2e9b6f230518770 |+| 0x2e76168e45b7c00 |+| 0x2e50bdf98686648 |+| 0x2e2b6564c784648 |+| 0x2e060cd008b1c00 |+| 0x2de0b43b4a0e770 |+| 0x2dbb5ba68b9a898 |+| 0x2d960311cd55f78 |+| 0x2d70aa7d0f40c10 |+| 0x2d4b51e8515ae60 |+| 0x2d25f95393a4668 |+| 0x2d00a0bed61d428 |+| done
private theorem cost_1_0 : Band 1 29 1 0 :=
  0x3063863d42f7919 |+| 0x303e350f928ae89 |+| 0x3018e4fc21ce8cb |+| 0x2ff394e8b1418c5 |+| 0x2fce44d540e3e77 |+| 0x2fa8f4c1d0b59e1 |+| 0x2f83a4ae60b6b03 |+| 0x2f5e549af0e71dd |+| 0x2f3904878146e6f |+| 0x2f13b47411d60b9 |+| 0x2eee6460a2948bb |+| 0x2ec9144d3382675 |+| 0x2ea3c439c49f9e7 |+| 0x2e7e742655ec311 |+| 0x2e592412e7681f3 |+| 0x2e33d3ff791368d |+| 0x2e0e83ec0aee0df |+| 0x2de933d89cf80e9 |+| 0x2dc3e3c52f316ab |+| 0x2d9e93b1c19a225 |+| 0x2d79439e5432357 |+| 0x2d53f38ae6f9a41 |+| 0x2d2ea37779f06e3 |+| 0x2d0953640d1693d |+| 0x2ce40350a06c14f |+| 0x2cbeb33d33f0f19 |+| 0x2c996329c7a529b |+| 0x2c7413165b88bd5 |+| done
private theorem cost_2_0 : Band 2 27 2 0 :=
  0x2f8ad03f5c352b9 |+| 0x2f6589c77bbadd2 |+| 0x2f40434f9b6fea3 |+| 0x2f1afcd7bb5452c |+| 0x2ef5b65fdb6816d |+| 0x2ed06fe7fbab366 |+| 0x2eab29701c1db17 |+| 0x2e85e2f83cbf880 |+| 0x2e609c805d90ba1 |+| 0x2e3b56087e9147a |+| 0x2e160f909fc130b |+| 0x2df0c918c120754 |+| 0x2dcb82a0e2af155 |+| 0x2da63c29046d10e |+| 0x2d80f5b1265a67f |+| 0x2d5baf3948771a8 |+| 0x2d3668c16ac3289 |+| 0x2d1122498d3e922 |+| 0x2cebdbd1afe9573 |+| 0x2cc69559d2c377c |+| 0x2ca14ee1f5ccf3d |+| 0x2c7c086a1905cb6 |+| 0x2c56c1f23c6dfe7 |+| 0x2c317b7a60058d0 |+| 0x2c0c350283cc771 |+| done
private theorem cost_2_1 : Band 1 27 2 1 :=
  0x31cdc475b65e1ab |+| 0x31a87dfdd4db797 |+| 0x3458fd63fb097d7 |+| 0x37097cca2166dcf |+| 0x39b9fc3047f397f |+| 0x3c6a7b966eafae7 |+| 0x3f1afafc959b207 |+| 0x41cb7a62bcb5edf |+| 0x447bf9c8e40016f |+| 0x472c792f0b799b7 |+| 0x49dcf89533227b7 |+| 0x4c8d77fb5afab6f |+| 0x4f3df76183024df |+| 0x51ee76c7ab39407 |+| 0x549ef62dd39f8e7 |+| 0x574f7593fc3537f |+| 0x59fff4fa24fa3cf |+| 0x5cb074604dee9d7 |+| 0x5f60f3c67712597 |+| 0x6211732ca06570f |+| 0x64c1f292c9e7e3f |+| 0x677271f8f399b27 |+| 0x6a22f15f1d7adc7 |+| 0x6cd370c5478b61f |+| 0x6f83f02b71cb42f |+| 0x72346f919c3a7f7 |+| done
private theorem cost_3_0 : Band 3 25 3 0 :=
  0x2eb2d976c7ccb8d |+| 0x2e8d9c2181d23d2 |+| 0x2e685ecc3c071cf |+| 0x2e432176f66b584 |+| 0x2e1de421b0feef1 |+| 0x2df8a6cc6bc1e16 |+| 0x2dd3697726b42f3 |+| 0x2dae2c21e1d5d88 |+| 0x2d88eecc9d26dd5 |+| 0x2d63b17758a73da |+| 0x2d3e74221456f97 |+| 0x2d1936ccd03610c |+| 0x2cf3f9778c44839 |+| 0x2ccebc22488251e |+| 0x2ca97ecd04ef7bb |+| 0x2c844177c18c010 |+| 0x2c5f04227e57e1d |+| 0x2c39c6cd3b531e2 |+| 0x2c148977f87db5f |+| 0x2bef4c22b5d7a94 |+| 0x2bca0ecd7360f81 |+| 0x2ba4d1783119a26 |+| done
private theorem cost_3_1 : Band 2 25 3 1 :=
  0x3f22ac45d1cbb3f |+| 0x3efd6e4f41fad39 |+| 0x4b71cb89ad88ee9 |+| 0x57e628c41946651 |+| 0x645a85fe8533371 |+| 0x70cee338f14f649 |+| 0x7d4340735d9aed9 |+| 0x89b79dadca15d21 |+| 0x962bfae836c0121 |+| 0xa2a05822a399ad9 |+| 0xaf14b55d10a2a49 |+| 0xbb8912977ddaf71 |+| 0xc7fd6fd1eb42a51 |+| 0xd471cd0c58d9ae9 |+| 0xe0e62a46c6a0139 |+| 0xed5a87813495d41 |+| 0xf9cee4bba2baf01 |+| 0x1064341f6110f679 |+| 0x112b79f307f933a9 |+| 0x11f2bfc6aee46691 |+| 0x12ba059a55d28f31 |+| 0x13814b6dfcc3ad89 |+| 0x14489141a3b7c199 |+| done
private theorem cost_4_0 : Band 4 23 4 0 :=
  0x2dda8be582ce07a |+| 0x2db558cd15fb590 |+| 0x2d9025b4a95805e |+| 0x2d6af29c3ce40e4 |+| 0x2d45bf83d09f722 |+| 0x2d208c6b648a318 |+| 0x2cfb5952f8a44c6 |+| 0x2cd6263a8cedc2c |+| 0x2cb0f322216694a |+| 0x2c8bc009b60ec20 |+| 0x2c668cf14ae64ae |+| 0x2c4159d8dfed2f4 |+| 0x2c1c26c075236f2 |+| 0x2bf6f3a80a890a8 |+| 0x2bd1c08fa01e016 |+| 0x2bac8d7735e253c |+| 0x2b875a5ecbd601a |+| 0x2b62274661f90b0 |+| 0x2b3cf42df84b6fe |+| done
private theorem cost_4_1 : Band 3 23 4 1 :=
  0x56dc2096f461e7c |+| 0x56b6ec3bf4eac29 |+| 0x6d3fcc32f6e2386 |+| 0x83c8ac29f90909b |+| 0x9a518c20fb5f368 |+| 0xb0da6c17fde4bed |+| 0xc7634c0f0099a2a |+| 0xddec2c06037de1f |+| 0xf4750bfd06917cc |+| 0x10afdebf409d4731 |+| 0x12186cbeb0d46c4e |+| 0x1380fabe210e8723 |+| 0x14e988bd914b97b0 |+| 0x165216bd018b9df5 |+| 0x17baa4bc71ce99f2 |+| 0x192332bbe2148ba7 |+| 0x1a8bc0bb525d7314 |+| 0x1bf44ebac2a95039 |+| 0x1d5cdcba32f82316 |+| 0x1ec56ab9a349ebab |+| done
private theorem cost_4_2 : Band 2 23 4 2 :=
  0x69d0e6d70b740f8 |+| 0x69abb3964a8d36e |+| 0x6986805589be0c0 |+| 0x8a747d63fa9f0ce |+| 0xab627a726c6cd74 |+| 0xcc507780df276b2 |+| 0xed3e748f52cec88 |+| 0x10e2c719dc762ef6 |+| 0x12f1a6eac3ce3dfc |+| 0x150086bbab35199a |+| 0x170f668c92aac1d0 |+| 0x191e465d7a2f369e |+| 0x1b2d262e61c27804 |+| 0x1d3c05ff49648602 |+| 0x1f4ae5d031156098 |+| 0x2159c5a118d507c6 |+| 0x2368a57200a37b8c |+| 0x25778542e880bbea |+| 0x27866513d06cc8e0 |+| 0x299544e4b867a26e |+| 0x2ba424b5a0714894 |+| done
private theorem cost_5_0 : Band 5 20 5 0 :=
  0x2cec12b8980448f |+| 0x2cc6e9dd0459676 |+| 0x2ca1c10170dde15 |+| 0x2c7c9825dd91b6c |+| 0x2c576f4a4a74e7b |+| 0x2c32466eb787742 |+| 0x2c0d1d9324c95c1 |+| 0x2be7f4b7923a9f8 |+| 0x2bc2cbdbffdb3e7 |+| 0x2b9da3006dab38e |+| 0x2b787a24dbaa8ed |+| 0x2b53514949d9404 |+| 0x2b2e286db8374d3 |+| 0x2b08ff9226c4b5a |+| 0x2ae3d6b69581799 |+| done
private theorem cost_5_1 : Band 4 20 5 1 :=
  0x78aacbfbdda58aa |+| 0x7885a0222fe0265 |+| 0x992301bb8998fca |+| 0xb9c06354e3812e7 |+| 0xda5dc4ee3d98bbc |+| 0xfafb268797dfa49 |+| 0x11b988820f255e8e |+| 0x13c35e9ba4cfb88b |+| 0x15cd34b53a7d0840 |+| 0x17d70aced02d4dad |+| 0x19e0e0e865e088d2 |+| 0x1beab701fb96b9af |+| 0x1df48d1b914fe044 |+| 0x1ffe6335270bfc91 |+| 0x2208394ebccb0e96 |+| 0x24120f68528d1653 |+| done
private theorem cost_5_2 : Band 3 20 5 2 :=
  0xb3503ebbafa9c02 |+| 0xb32b13fc4074a86 |+| 0xb305e93cd1573e6 |+| 0xecd6783dde577f8 |+| 0x126a7073eec448a2 |+| 0x16077963ffb1e5e4 |+| 0x19a4825410ae4fbe |+| 0x1d418b4421b98630 |+| 0x20de943432d3893a |+| 0x247b9d2443fc58dc |+| 0x2818a6145533f516 |+| 0x2bb5af04667a5de8 |+| 0x2f52b7f477cf9352 |+| 0x32efc0e489339554 |+| 0x368cc9d49aa663ee |+| 0x3a29d2c4ac27ff20 |+| 0x3dc6dbb4bdb866ea |+| done
private theorem cost_6_0 : Band 6 15 6 0 :=
  0x2c14118ade9135d |+| 0x2beef2ec240e215 |+| 0x2bc9d44d69ba685 |+| 0x2ba4b5aeaf960ad |+| 0x2b7f970ff5a108d |+| 0x2b5a78713bdb625 |+| 0x2b3559d28245175 |+| 0x2b103b33c8de27d |+| 0x2aeb1c950fa693d |+| done
private theorem cost_6_1 : Band 5 15 6 1 :=
  0xa48d9917d3947cd |+| 0xa46876d9b628d3b |+| 0xcf1a5b2fa64b04d |+| 0xf9cc3f85969c917 |+| 0x1247e23db871d799 |+| 0x14f30083177cdbd3 |+| 0x179e1ec8768ad5c5 |+| 0x1a493d0dd59bc56f |+| 0x1cf45b5334afaad1 |+| 0x1f9f799893c685eb |+| done
private theorem cost_6_2 : Band 4 15 6 2 :=
  0x116a37b0dc4287e1 |+| 0x1167e59e9e54d218 |+| 0x1165938c6068972b |+| 0x1695cfea200b237e |+| 0x1bc60c47dfbc7c69 |+| 0x20f648a59f7ca1ec |+| 0x262685035f4b9407 |+| 0x2b56c1611f2952ba |+| 0x3086fdbedf15de05 |+| 0x35b73a1c9f1135e8 |+| 0x3ae7767a5f1b5a63 |+| done
private theorem cost_6_3 : Band 3 15 6 3 :=
  0x133fd732fba4b981 |+| 0x133d853261a00881 |+| 0x133b3331c79cd25d |+| 0x1338e1312d9b1715 |+| 0x190f703e286c9429 |+| 0x1ee5ff4b23648b95 |+| 0x24bc8e581e82fd59 |+| 0x2a931d6519c7e975 |+| 0x3069ac7215334fe9 |+| 0x36403b7f10c530b5 |+| 0x3c16ca8c0c7d8bd9 |+| 0x41ed5999085c6155 |+| done
private theorem cost_7_0 : Band 7 7 7 0 :=
  done
private theorem cost_7_1 : Band 6 7 7 1 :=
  0xda6eb317e0f9ef4 |+| done
private theorem cost_7_2 : Band 5 7 7 2 :=
  0x1932aa291f613d45 |+| 0x1930589ef68ea38a |+| done
private theorem cost_7_3 : Band 4 7 7 3 :=
  0x1e703701602eb94f |+| 0x1e6de588db45245d |+| 0x1e6b9410565d0a47 |+| done
private theorem total_le {b j c : ℕ} (hj : j ≤ 7) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 4750551695750881621 := by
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
