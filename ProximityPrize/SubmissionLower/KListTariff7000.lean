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
    (hv : 48224 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

private theorem cutoff_0 : (gap A + 2) * Gq ⟨42, 0, 0⟩ < donorMargin := by
  refine excluded (n := 148) (v := 317465244350) (cofactor_zero 42) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨41, 1, 0⟩ < donorMargin := by
  refine excluded (n := 152) (v := 314500188008) (cofactor_index 41 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨39, 2, 0⟩ < donorMargin := by
  refine excluded (n := 160) (v := 318223246410) (cofactor_index 39 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨38, 3, 0⟩ < donorMargin := by
  refine excluded (n := 164) (v := 313396502469) (cofactor_index 38 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨36, 4, 0⟩ < donorMargin := by
  refine excluded (n := 173) (v := 314665226330) (cofactor_index 36 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨34, 5, 0⟩ < donorMargin := by
  refine excluded (n := 183) (v := 314133578939) (cofactor_index 34 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨31, 6, 0⟩ < donorMargin := by
  refine excluded (n := 201) (v := 317898997312) (cofactor_index 31 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨28, 7, 0⟩ < donorMargin := by
  refine excluded (n := 223) (v := 317219105703) (cofactor_index 28 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨24, 8, 0⟩ < donorMargin := by
  refine excluded (n := 244) (v := 315363710900) (cofactor_index 24 8 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_9 : (gap A + 2) * Gq ⟨17, 9, 0⟩ < donorMargin := by
  refine excluded (n := 217) (v := 318077194600) (cofactor_index 17 9 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_10 : (gap A + 2) * Gq ⟨8, 10, 0⟩ < donorMargin := by
  refine excluded (n := 195) (v := 319562961900) (cofactor_index 8 10 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_11 : (gap A + 2) * Gq ⟨6, 11, 0⟩ < donorMargin := by
  refine excluded (n := 178) (v := 297411344767) (cofactor_index 6 11 (by decide)) ?_ (by decide)
  decide +kernel

private def cutoff : ℕ → ℕ
  | 0 => 42
  | 1 => 41
  | 2 => 39
  | 3 => 38
  | 4 => 36
  | 5 => 34
  | 6 => 31
  | 7 => 28
  | 8 => 24
  | 9 => 17
  | _ => 8

private theorem reject {a : Jn}
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (dNb hp hB hJ (Nat.zero_le a.C))))

private theorem limits {b j c : ℕ}
    (capacity : 0 < b → donorMargin ≤ (gap A + 2) * Gq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 10 ∧ b < cutoff j := by
  have hj : j ≤ 10 := by
    by_contra! h
    exact reject (a := ⟨b, j, c⟩) capacity (by decide : 0 < 6)
      (show 6 ≤ b by omega) (show 11 ≤ j by omega) cutoff_11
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
  have hp : 0 < cutoff j := by interval_cases j <;> decide
  exact ⟨hj, Nat.lt_of_not_ge fun hb => reject (a := ⟨b, j, c⟩) capacity hp hb le_rfl hc⟩

def lowFee (s : Source) : ℕ := errors A * R₁ s + gap A * H s ^ 2
def regularFee (s : Source) : ℕ := errors A * (2 * R₂ s) + gap A * s.B
def commonFee (a : Jn) : ℕ :=
  lowFee (tariffShape a) + if a.C = 0 then 0 else regularFee (tariffShape a)

def offCommonFee (a : Jn) : ℕ :=
  errors A * properDegree a + gap A * componentCap a

private theorem exact_chart :
    chartCaps = ⟨43776880, 13500058, 6160221⟩ := by
  have ha : a₀ small = 43776880 := rfl
  have hd : D small = 13500058 := rfl
  have he : e small = 6160221 := by
    have hx : t * (small.C - 1) + k - 2 = 6160221 := rfl
    have hy : D small / 2 = 6750029 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 386715499900719081 := by decide +kernel

private def fee (r n : ℕ) := 82851 * r + 48222 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨43776880, 13500058, 6160221⟩) (componentCap a) + 386715499900719081

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82851 := rfl
  have hgap : gap A = 48222 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 16457975671636526988

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 16457975671636526988)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 42 0 0 :=
  0xbe0e7a9495e2a5c |+| 0xbdce88f724d9d9c |+| 0xbd8e9759b3e8998 |+| 0xbd4ea6d770a61f6 |+| 0xbd0eb6552d92bcc |+| 0xbccec5d2eaae71a |+| 0xbc8ed550a7f93e0 |+| 0xbc4ee4ce657321e |+| 0xbc0ef44c231c1d4 |+| 0xbbcf03c9e0f4302 |+| 0xbb8f13479efb5a8 |+| 0xbb4f22c55d319c6 |+| 0xbb0f32431b96f5c |+| 0xbacf41c0da2b66a |+| 0xba8f513e98eeef0 |+| 0xba4f60bc57e18ee |+| 0xba0f703a1703464 |+| 0xb9cf7fb7d654152 |+| 0xb98f8f3595d3fb8 |+| 0xb94f9eb35582f96 |+| 0xb90fae3115610ec |+| 0xb8cfbdaed56e3ba |+| 0xb88fcd2c95aa800 |+| 0xb84fdcaa5615dbe |+| 0xb80fec2816b04f4 |+| 0xb7cffba5d779da2 |+| 0xb7900b2398727c8 |+| 0xb7501aa1599a366 |+| 0xb7102a1f1af107c |+| 0xb6d0399cdc76f0a |+| 0xb690491a9e2bf10 |+| 0xb6505898601008e |+| 0xb61068162223384 |+| 0xb5d07793e4657f2 |+| 0xb5908711a6d6dd8 |+| 0xb550968f6977536 |+| 0xb510a60d2c46e0c |+| 0xb4d0b58aef4585a |+| 0xb490c508b273420 |+| 0xb450d48675d015e |+| 0xb410e404395c014 |+| 0xb3d0f381fd17042 |+| done
private theorem cost_1_0 : Band 1 41 1 0 :=
  0xbca297c589d17ef |+| 0xbc62b502ba5e259 |+| 0xbc22d35b1899925 |+| 0xbbe2f1b37704169 |+| 0xbba3100bd59db25 |+| 0xbb632e643466659 |+| 0xbb234cbc935e305 |+| 0xbae36b14f285129 |+| 0xbaa3896d51db0c5 |+| 0xba63a7c5b1601d9 |+| 0xba23c61e1114465 |+| 0xb9e3e47670f7869 |+| 0xb9a402ced109de5 |+| 0xb9642127314b4d9 |+| 0xb9243f7f91bbd45 |+| 0xb8e45dd7f25b729 |+| 0xb8a47c30532a285 |+| 0xb8649a88b427f59 |+| 0xb824b8e11554da5 |+| 0xb7e4d73976b0d69 |+| 0xb7a4f591d83bea5 |+| 0xb76513ea39f6159 |+| 0xb72532429bdf585 |+| 0xb6e5509afdf7b29 |+| 0xb6a56ef3603f245 |+| 0xb6658d4bc2b5ad9 |+| 0xb625aba4255b4e5 |+| 0xb5e5c9fc8830069 |+| 0xb5a5e854eb33d65 |+| 0xb56606ad4e66bd9 |+| 0xb5262505b1c8bc5 |+| 0xb4e6435e1559d29 |+| 0xb4a661b6791a005 |+| 0xb466800edd09459 |+| 0xb4269e674127a25 |+| 0xb3e6bcbfa575169 |+| 0xb3a6db1809f1a25 |+| 0xb366f9706e9d459 |+| 0xb32717c8d378005 |+| 0xb2e736213881d29 |+| done
private theorem cost_2_0 : Band 2 39 2 0 :=
  0xbb3576135502181 |+| 0xbaf5a4b2699425b |+| 0xbab5d3517e554ad |+| 0xba7601f09345877 |+| 0xba36308fa864db9 |+| 0xb9f65f2ebdb3473 |+| 0xb9b68dcdd330ca5 |+| 0xb976bc6ce8dd64f |+| 0xb936eb0bfeb9171 |+| 0xb8f719ab14c3e0b |+| 0xb8b7484a2afdc1d |+| 0xb87776e94166ba7 |+| 0xb837a58857feca9 |+| 0xb7f7d4276ec5f23 |+| 0xb7b802c685bc315 |+| 0xb77831659ce187f |+| 0xb7386004b435f61 |+| 0xb6f88ea3cbb97bb |+| 0xb6b8bd42e36c18d |+| 0xb678ebe1fb4dcd7 |+| 0xb6391a81135e999 |+| 0xb5f949202b9e7d3 |+| 0xb5b977bf440d785 |+| 0xb579a65e5cab8af |+| 0xb539d4fd7578b51 |+| 0xb4fa039c8e74f6b |+| 0xb4ba323ba7a04fd |+| 0xb47a60dac0fac07 |+| 0xb43a8f79da84489 |+| 0xb3fabe18f43ce83 |+| 0xb3baecb80e249f5 |+| 0xb37b1b57283b6df |+| 0xb33b49f64281541 |+| 0xb2fb78955cf651b |+| 0xb2bba734779a66d |+| 0xb27bd5d3926d937 |+| 0xb23c0472ad6fd79 |+| done
private theorem cost_2_1 : Band 1 39 2 1 :=
  0xbd8e2b566a1e14e |+| 0xbd4e5a4665da166 |+| 0xbfe6b3104b47012 |+| 0xc27f0bda30e3036 |+| 0xc51764a416ae1d2 |+| 0xc7afbd6dfca84e6 |+| 0xca481637e2d1972 |+| 0xcce06f01c929f76 |+| 0xcf78c7cbafb16f2 |+| 0xd21120959667fe6 |+| 0xd4a9795f7d4da52 |+| 0xd741d2296462636 |+| 0xd9da2af34ba6392 |+| 0xdc7283bd3319266 |+| 0xdf0adc871abb2b2 |+| 0xe1a33551028c476 |+| 0xe43b8e1aea8c7b2 |+| 0xe6d3e6e4d2bbc66 |+| 0xe96c3faebb1a292 |+| 0xec049878a3a7a36 |+| 0xee9cf1428c64352 |+| 0xf1354a0c754fde6 |+| 0xf3cda2d65e6a9f2 |+| 0xf665fba047b4776 |+| 0xf8fe546a312d672 |+| 0xfb96ad341ad56e6 |+| 0xfe2f05fe04ac8d2 |+| 0x100c75ec7eeb2c36 |+| 0x1035fb791d8e8112 |+| 0x105f8105bc34c766 |+| 0x108906925addff32 |+| 0x10b28c1ef98a2876 |+| 0x10dc11ab98394332 |+| 0x1105973836eb4f66 |+| 0x112f1cc4d5a04d12 |+| 0x1158a25174583c36 |+| 0x118227de13131cd2 |+| 0x11abad6ab1d0eee6 |+| done
private theorem cost_3_0 : Band 3 38 3 0 :=
  0xb9c9df97560df3e |+| 0xb98a1db2dd02ba0 |+| 0xb94a5bce642697a |+| 0xb90a99e9eb798cc |+| 0xb8cad80572fb996 |+| 0xb88b1620faacbd8 |+| 0xb84b543c828cf92 |+| 0xb80b92580a9c4c4 |+| 0xb7cbd07392dab6e |+| 0xb78c0e8f1b48390 |+| 0xb74c4caaa3e4d2a |+| 0xb70c8ac62cb083c |+| 0xb6ccc8e1b5ab4c6 |+| 0xb68d06fd3ed52c8 |+| 0xb64d4518c82e242 |+| 0xb60d833451b6334 |+| 0xb5cdc14fdb6d59e |+| 0xb58dff6b6553980 |+| 0xb54e3d86ef68eda |+| 0xb50e7ba279ad5ac |+| 0xb4ceb9be0420df6 |+| 0xb48ef7d98ec37b8 |+| 0xb44f35f519952f2 |+| 0xb40f7410a495fa4 |+| 0xb3cfb22c2fc5dce |+| 0xb38ff047bb24d70 |+| 0xb3502e6346b2e8a |+| 0xb3106c7ed27011c |+| 0xb2d0aa9a5e5c526 |+| 0xb290e8b5ea77aa8 |+| 0xb25126d176c21a2 |+| 0xb21164ed033ba14 |+| 0xb1d1a3088fe43fe |+| 0xb191e1241cbbf60 |+| 0xb1521f3fa9c2c3a |+| done
private theorem cost_3_1 : Band 2 38 3 1 :=
  0xca5b71cd837d066 |+| 0xca1baf9820ce7a8 |+| 0xd68028765f924e0 |+| 0xe2e4a1549e85390 |+| 0xef491a32dda73b8 |+| 0xfbad93111cf8558 |+| 0x108120bef5c78870 |+| 0x1147684cd9c27d00 |+| 0x120dafdabdc06308 |+| 0x12d3f768a1c13a88 |+| 0x139a3ef685c50380 |+| 0x1460868469cbbdf0 |+| 0x1526ce124dd569d8 |+| 0x15ed15a031e20738 |+| 0x16b35d2e15f19610 |+| 0x1779a4bbfa041660 |+| 0x183fec49de198828 |+| 0x190633d7c231eb68 |+| 0x19cc7b65a64d4020 |+| 0x1a92c2f38a6b8650 |+| 0x1b590a816e8cbdf8 |+| 0x1c1f520f52b0e718 |+| 0x1ce5999d36d801b0 |+| 0x1dabe12b1b020dc0 |+| 0x1e7228b8ff2f0b48 |+| 0x1f387046e35efa48 |+| 0x1ffeb7d4c791dac0 |+| 0x20c4ff62abc7acb0 |+| 0x218b46f090007018 |+| 0x22518e7e743c24f8 |+| 0x2317d60c587acb50 |+| 0x23de1d9a3cbc6320 |+| 0x24a465282100ec68 |+| 0x256aacb605486728 |+| 0x2630f443e992d360 |+| 0x26f73bd1cde03110 |+| done
private theorem cost_4_0 : Band 4 36 4 0 :=
  0xb85d658e4f97f8a |+| 0xb81db4925dc8314 |+| 0xb7de03966c27816 |+| 0xb79e529a7ab5e90 |+| 0xb75ea19e8973682 |+| 0xb71ef0a2985ffec |+| 0xb6df3fa6a77bace |+| 0xb69f8eaab6c6728 |+| 0xb65fddaec6404fa |+| 0xb6202cb2d5e9444 |+| 0xb5e07bb6e5c1506 |+| 0xb5a0cabaf5c8740 |+| 0xb56119bf05feaf2 |+| 0xb52168c3166401c |+| 0xb4e1b7c726f86be |+| 0xb4a206cb37bbed8 |+| 0xb46255cf48ae86a |+| 0xb422a4d359d0374 |+| 0xb3e2f3d76b20ff6 |+| 0xb3a342db7ca0df0 |+| 0xb36391df8e4fd62 |+| 0xb323e0e3a02de4c |+| 0xb2e42fe7b23b0ae |+| 0xb2a47eebc477488 |+| 0xb264cdefd6e29da |+| 0xb2251cf3e97d0a4 |+| 0xb1e56bf7fc468e6 |+| 0xb1a5bafc0f3f2a0 |+| 0xb1660a002266dd2 |+| 0xb126590435bda7c |+| 0xb0e6a808494389e |+| 0xb0a6f70c5cf8838 |+| done
private theorem cost_4_1 : Band 3 36 4 1 :=
  0xe1955a35b8a2d0f |+| 0xe155a8470c6271b |+| 0xf7d72a72ffb7b97 |+| 0x10e58ac9ef33c18b |+| 0x124da2ecae6ef8f7 |+| 0x13b5bb0f6dad21db |+| 0x151dd3322cee3c37 |+| 0x1685eb54ec32480b |+| 0x17ee0377ab794557 |+| 0x19561b9a6ac3341b |+| 0x1abe33bd2a101457 |+| 0x1c264bdfe95fe60b |+| 0x1d8e6402a8b2a937 |+| 0x1ef67c2568085ddb |+| 0x205e9448276103f7 |+| 0x21c6ac6ae6bc9b8b |+| 0x232ec48da61b2497 |+| 0x2496dcb0657c9f1b |+| 0x25fef4d324e10b17 |+| 0x27670cf5e448688b |+| 0x28cf2518a3b2b777 |+| 0x2a373d3b631ff7db |+| 0x2b9f555e229029b7 |+| 0x2d076d80e2034d0b |+| 0x2e6f85a3a17961d7 |+| 0x2fd79dc660f2681b |+| 0x313fb5e9206e5fd7 |+| 0x32a7ce0bdfed490b |+| 0x340fe62e9f6f23b7 |+| 0x3577fe515ef3efdb |+| 0x36e016741e7bad77 |+| 0x38482e96de065c8b |+| 0x39b046b99d93fd17 |+| done
private theorem cost_4_2 : Band 2 36 4 2 :=
  0xf4ade7fe4aa5638 |+| 0xf46e377bb326328 |+| 0xf42e86f91bbe8d4 |+| 0x1151dea72b44293c |+| 0x1360d4dec4db20fc |+| 0x156fcb165e80d014 |+| 0x177ec14df8353684 |+| 0x198db78591f8544c |+| 0x1b9cadbd2bca296c |+| 0x1daba3f4c5aab5e4 |+| 0x1fba9a2c5f99f9b4 |+| 0x21c99063f997f4dc |+| 0x23d8869b93a4a75c |+| 0x25e77cd32dc01134 |+| 0x27f6730ac7ea3264 |+| 0x2a05694262230aec |+| 0x2c145f79fc6a9acc |+| 0x2e2355b196c0e204 |+| 0x30324be93125e094 |+| 0x32414220cb99967c |+| 0x34503858661c03bc |+| 0x365f2e9000ad2854 |+| 0x386e24c79b4d0444 |+| 0x3a7d1aff35fb978c |+| 0x3c8c1136d0b8e22c |+| 0x3e9b076e6b84e424 |+| 0x40a9fda6065f9d74 |+| 0x42b8f3dda1490e1c |+| 0x44c7ea153c41361c |+| 0x46d6e04cd7481574 |+| 0x48e5d684725dac24 |+| 0x4af4ccbc0d81fa2c |+| 0x4d03c2f3a8b4ff8c |+| 0x4f12b92b43f6bc44 |+| done
private theorem cost_5_0 : Band 5 34 5 0 :=
  0xb6f21b655da0d70 |+| 0xb6b279e5de33c82 |+| 0xb672d8665ef5d0c |+| 0xb63336e6dfe6f0e |+| 0xb5f395676107288 |+| 0xb5b3f3e7e25677a |+| 0xb574526863d4de4 |+| 0xb534b0e8e5825c6 |+| 0xb4f50f69675ef20 |+| 0xb4b56de9e96a9f2 |+| 0xb475cc6a6ba563c |+| 0xb4362aeaee0f3fe |+| 0xb3f6896b70a8338 |+| 0xb3b6e7ebf3703ea |+| 0xb377466c7667614 |+| 0xb337a4ecf98d9b6 |+| 0xb2f8036d7ce2ed0 |+| 0xb2b861ee0067562 |+| 0xb278c06e841ad6c |+| 0xb2391eef07fd6ee |+| 0xb1f97d6f8c0f1e8 |+| 0xb1b9dbf0104fe5a |+| 0xb17a3a7094bfc44 |+| 0xb13a98f1195eba6 |+| 0xb0faf7719e2cc80 |+| 0xb0bb55f22329ed2 |+| 0xb07bb472a85629c |+| 0xb03c12f32db17de |+| 0xaffc7173b33be98 |+| done
private theorem cost_5_1 : Band 4 34 5 1 :=
  0x102edc597800c9a0 |+| 0x102ae22837561ad6 |+| 0x1234cac91086faf6 |+| 0x143eb369e9bacc8e |+| 0x16489c0ac2f18f9e |+| 0x185284ab9c2b4426 |+| 0x1a5c6d4c7567ea26 |+| 0x1c6655ed4ea7819e |+| 0x1e703e8e27ea0a8e |+| 0x207a272f012f84f6 |+| 0x22840fcfda77f0d6 |+| 0x248df870b3c34e2e |+| 0x2697e1118d119cfe |+| 0x28a1c9b26662dd46 |+| 0x2aabb2533fb70f06 |+| 0x2cb59af4190e323e |+| 0x2ebf8394f26846ee |+| 0x30c96c35cbc54d16 |+| 0x32d354d6a52544b6 |+| 0x34dd3d777e882dce |+| 0x36e7261857ee085e |+| 0x38f10eb93156d466 |+| 0x3afaf75a0ac291e6 |+| 0x3d04dffae43140de |+| 0x3f0ec89bbda2e14e |+| 0x4118b13c97177336 |+| 0x432299dd708ef696 |+| 0x452c827e4a096b6e |+| 0x47366b1f2386d1be |+| 0x494053bffd072986 |+| done
private theorem cost_5_2 : Band 3 34 5 2 :=
  0x13dd881f459b9b30 |+| 0x13d98e04c63cff4a |+| 0x13d593ea46dfdc20 |+| 0x17740362856b8868 |+| 0x1b1272dac405ec08 |+| 0x1eb0e25302af0700 |+| 0x224f51cb4166d950 |+| 0x25edc143802d62f8 |+| 0x298c30bbbf02a3f8 |+| 0x2d2aa033fde69c50 |+| 0x30c90fac3cd94c00 |+| 0x34677f247bdab308 |+| 0x3805ee9cbaead168 |+| 0x3ba45e14fa09a720 |+| 0x3f42cd8d39373430 |+| 0x42e13d0578737898 |+| 0x467fac7db7be7458 |+| 0x4a1e1bf5f7182770 |+| 0x4dbc8b6e368091e0 |+| 0x515afae675f7b3a8 |+| 0x54f96a5eb57d8cc8 |+| 0x5897d9d6f5121d40 |+| 0x5c36494f34b56510 |+| 0x5fd4b8c774676438 |+| 0x6373283fb4281ab8 |+| 0x671197b7f3f78890 |+| 0x6ab0073033d5adc0 |+| 0x6e4e76a873c28a48 |+| 0x71ece620b3be1e28 |+| 0x758b5598f3c86960 |+| 0x7929c51133e16bf0 |+| done
private theorem cost_6_0 : Band 6 31 6 0 :=
  0xb568d6ec908be7e |+| 0xb52947c1ad33058 |+| 0xb4e9b896ca093aa |+| 0xb4aa296be70e874 |+| 0xb46a9a410442eb6 |+| 0xb42b0b1621a6670 |+| 0xb3eb7beb3f38fa2 |+| 0xb3abecc05cfaa4c |+| 0xb36c5d957aeb66e |+| 0xb32cce6a990b408 |+| 0xb2ed3f3fb75a31a |+| 0xb2adb014d5d83a4 |+| 0xb26e20e9f4855a6 |+| 0xb22e91bf1361920 |+| 0xb1ef0294326ce12 |+| 0xb1af736951a747c |+| 0xb16fe43e7110c5e |+| 0xb130551390a95b8 |+| 0xb0f0c5e8b07108a |+| 0xb0b136bdd067cd4 |+| 0xb071a792f08da96 |+| 0xb032186810e29d0 |+| 0xaff2893d3166a82 |+| 0xafb2fa125219cac |+| 0xaf736ae772fc04e |+| done
private theorem cost_6_1 : Band 5 31 6 1 :=
  0x12e6245d16d4a8dc |+| 0x12e22b304190dcdc |+| 0x158de465f60ad440 |+| 0x18399d9baa87bd1c |+| 0x1ae556d15f079770 |+| 0x1d911007138a633c |+| 0x203cc93cc8102080 |+| 0x22e882727c98cf3c |+| 0x25943ba831246f70 |+| 0x283ff4dde5b3011c |+| 0x2aebae139a448440 |+| 0x2d9767494ed8f8dc |+| 0x3043207f03705ef0 |+| 0x32eed9b4b80ab67c |+| 0x359a92ea6ca7ff80 |+| 0x38464c20214839fc |+| 0x3af20555d5eb65f0 |+| 0x3d9dbe8b8a91835c |+| 0x404977c13f3a9240 |+| 0x42f530f6f3e6929c |+| 0x45a0ea2ca8958470 |+| 0x484ca3625d4767bc |+| 0x4af85c9811fc3c80 |+| 0x4da415cdc6b402bc |+| 0x504fcf037b6eba70 |+| 0x52fb8839302c639c |+| done
private theorem cost_6_2 : Band 4 31 6 2 :=
  0x1a0ec199ec1d6825 |+| 0x1a0ac883d825af09 |+| 0x1a06cf6dc42f6ea9 |+| 0x1f39c6ba3d722f89 |+| 0x246cbe06b6c3a7c1 |+| 0x299fb5533023d751 |+| 0x2ed2ac9fa992be39 |+| 0x3405a3ec23105c79 |+| 0x39389b389c9cb211 |+| 0x3e6b92851637bf01 |+| 0x439e89d18fe18349 |+| 0x48d1811e0999fee9 |+| 0x4e04786a836131e1 |+| 0x53376fb6fd371c31 |+| 0x586a6703771bbdd9 |+| 0x5d9d5e4ff10f16d9 |+| 0x62d0559c6b112731 |+| 0x68034ce8e521eee1 |+| 0x6d3644355f416de9 |+| 0x72693b81d96fa449 |+| 0x779c32ce53ac9201 |+| 0x7ccf2a1acdf83711 |+| 0x8202216748529379 |+| 0x873518b3c2bba739 |+| 0x8c6810003d337251 |+| 0x919b074cb7b9f4c1 |+| 0x96cdfe99324f2e89 |+| done
private theorem cost_6_3 : Band 3 31 6 3 :=
  0x1be728ff9f0a0454 |+| 0x1be330004c5e5e1c |+| 0x1bdf3700f9b430a0 |+| 0x1bdb3e01a70b7be0 |+| 0x21b5144179e0331c |+| 0x278eea814cdb2d70 |+| 0x2d68c0c11ffc6adc |+| 0x33429700f343eb60 |+| 0x391c6d40c6b1aefc |+| 0x3ef643809a45b5b0 |+| 0x44d019c06dffff7c |+| 0x4aa9f00041e08c60 |+| 0x5083c64015e75c5c |+| 0x565d9c7fea146f70 |+| 0x5c3772bfbe67c59c |+| 0x621148ff92e15ee0 |+| 0x67eb1f3f67813b3c |+| 0x6dc4f57f3c475ab0 |+| 0x739ecbbf1133bd3c |+| 0x7978a1fee64662e0 |+| 0x7f52783ebb7f4b9c |+| 0x852c4e7e90de7770 |+| 0x8b0624be6663e65c |+| 0x90dffafe3c0f9860 |+| 0x96b9d13e11e18d7c |+| 0x9c93a77de7d9c5b0 |+| 0xa26d7dbdbdf840fc |+| 0xa84753fd943cff60 |+| done
private theorem cost_7_0 : Band 7 28 7 0 :=
  0xb3fe0670d3c95a6 |+| 0xb3be86c262d3308 |+| 0xb37f0713f20c1e2 |+| 0xb33f87658174234 |+| 0xb30007b7110b3fe |+| 0xb2c08808a0d1740 |+| 0xb281085a30c6bfa |+| 0xb24188abc0eb22c |+| 0xb20208fd513e9d6 |+| 0xb1c2894ee1c12f8 |+| 0xb18309a07272d92 |+| 0xb14389f203539a4 |+| 0xb1040a43946372e |+| 0xb0c48a9525a2630 |+| 0xb0850ae6b7106aa |+| 0xb0458b3848ad89c |+| 0xb0060b89da79c06 |+| 0xafc68bdb6c750e8 |+| 0xaf870c2cfe9f742 |+| 0xaf478c7e90f8f14 |+| 0xaf080cd0238185e |+| done
private theorem cost_7_1 : Band 6 28 7 1 :=
  0x163f4ee509c5d5ce |+| 0x163b56a5de9b60f8 |+| 0x1988e059ad10e400 |+| 0x1cd66a0d7b895880 |+| 0x2023f3c14a04be78 |+| 0x23717d75188315e8 |+| 0x26bf0728e7045ed0 |+| 0x2a0c90dcb5889930 |+| 0x2d5a1a90840fc508 |+| 0x30a7a4445299e258 |+| 0x33f52df82126f120 |+| 0x3742b7abefb6f160 |+| 0x3a90415fbe49e318 |+| 0x3dddcb138cdfc648 |+| 0x412b54c75b789af0 |+| 0x4478de7b2a146110 |+| 0x47c6682ef8b318a8 |+| 0x4b13f1e2c754c1b8 |+| 0x4e617b9695f95c40 |+| 0x51af054a64a0e840 |+| 0x54fc8efe334b65b8 |+| 0x584a18b201f8d4a8 |+| done
private theorem cost_7_2 : Band 5 28 7 2 :=
  0x21d49a838b317256 |+| 0x21d0a25b21531064 |+| 0x21ccaa32b776272e |+| 0x2894293caa227106 |+| 0x2f5ba8469cdd7236 |+| 0x362327508fa72abe |+| 0x3ceaa65a827f9a9e |+| 0x43b225647566c1d6 |+| 0x4a79a46e685ca066 |+| 0x514123785b61364e |+| 0x5808a2824e74838e |+| 0x5ed0218c41968826 |+| 0x6597a09634c74416 |+| 0x6c5f1fa02806b75e |+| 0x73269eaa1b54e1fe |+| 0x79ee1db40eb1c3f6 |+| 0x80b59cbe021d5d46 |+| 0x877d1bc7f597adee |+| 0x8e449ad1e920b5ee |+| 0x950c19dbdcb87546 |+| 0x9bd398e5d05eebf6 |+| 0xa29b17efc41419fe |+| 0xa96296f9b7d7ff5e |+| done
private theorem cost_7_3 : Band 4 28 7 3 :=
  0x2717cf1f7a94f17a |+| 0x2713d70dd202a26c |+| 0x270fdefc2971cc1a |+| 0x270be6ea80e26e84 |+| 0x2f67edfb408f31e4 |+| 0x37c3f50c0062385c |+| 0x401ffc1cc05b81ec |+| 0x487c032d807b0e94 |+| 0x50d80a3e40c0de54 |+| 0x5934114f012cf12c |+| 0x6190185fc1bf471c |+| 0x69ec1f708277e024 |+| 0x724826814356bc44 |+| 0x7aa42d92045bdb7c |+| 0x830034a2c5873dcc |+| 0x8b5c3bb386d8e334 |+| 0x93b842c44850cbb4 |+| 0x9c1449d509eef74c |+| 0xa47050e5cbb365fc |+| 0xaccc57f68d9e17c4 |+| 0xb5285f074faf0ca4 |+| 0xbd84661811e6449c |+| 0xc5e06d28d443bfac |+| 0xce3c743996c77dd4 |+| done
private theorem cost_8_0 : Band 8 24 8 0 :=
  0xb2753e7d659a736 |+| 0xb235d12390b8760 |+| 0xb1f663c9bc05902 |+| 0xb1b6f66fe781c1c |+| 0xb1778916132d0ae |+| 0xb1381bbc3f076b8 |+| 0xb0f8ae626b10e3a |+| 0xb0b941089749734 |+| 0xb079d3aec3b11a6 |+| 0xb03a6654f047d90 |+| 0xaffaf8fb1d0daf2 |+| 0xafbb8ba14a029cc |+| 0xaf7c1e477726a1e |+| 0xaf3cb0eda479be8 |+| 0xaefd4393d1fbf2a |+| 0xaebdd639ffad3e4 |+| done
private theorem cost_8_1 : Band 7 24 8 1 :=
  0x1a38694e51da8604 |+| 0x1a34722a53647f98 |+| 0x1e23cc89be70a584 |+| 0x221326e9297fbce8 |+| 0x260281489491c5c4 |+| 0x29f1dba7ffa6c018 |+| 0x2de136076abeabe4 |+| 0x31d09066d5d98928 |+| 0x35bfeac640f757e4 |+| 0x39af4525ac181818 |+| 0x3d9e9f85173bc9c4 |+| 0x418df9e482626ce8 |+| 0x457d5443ed8c0184 |+| 0x496caea358b88798 |+| 0x4d5c0902c3e7ff24 |+| 0x514b63622f1a6828 |+| 0x553abdc19a4fc2a4 |+| done
private theorem cost_8_2 : Band 6 24 8 2 :=
  0x2b2eebfa0c10bc86 |+| 0x2b2af4d60d993d5e |+| 0x2b26fdb20f2336f2 |+| 0x338304903c869562 |+| 0x3bdf0b6e69f8ab2a |+| 0x443b124c9779784a |+| 0x4c97192ac508fcc2 |+| 0x54f32008f2a73892 |+| 0x5d4f26e720542bba |+| 0x65ab2dc54e0fd63a |+| 0x6e0734a37bda3812 |+| 0x76633b81a9b35142 |+| 0x7ebf425fd79b21ca |+| 0x871b493e0591a9aa |+| 0x8f77501c3396e8e2 |+| 0x97d356fa61aadf72 |+| 0xa02f5dd88fcd8d5a |+| 0xa88b64b6bdfef29a |+| done
private theorem cost_8_3 : Band 5 24 8 3 :=
  0x34decb27b7eb23f9 |+| 0x34dad41a7abfb7b5 |+| 0x34d6dd0d3d95c42d |+| 0x34d2e600006d4961 |+| 0x3fb62c7542a5c19d |+| 0x4a9972ea85047cf1 |+| 0x557cb95fc7897b5d |+| 0x605fffd50a34bce1 |+| 0x6b43464a4d06417d |+| 0x76268cbf8ffe0931 |+| 0x8109d334d31c13fd |+| 0x8bed19aa166061e1 |+| 0x96d0601f59caf2dd |+| 0xa1b3a6949d5bc6f1 |+| 0xac96ed09e112de1d |+| 0xb77a337f24f03861 |+| 0xc25d79f468f3d5bd |+| 0xcd40c069ad1db631 |+| 0xd82406def16dd9bd |+| done
private theorem cost_8_4 : Band 4 24 8 4 :=
  0x375e13cde2016174 |+| 0x375a1cd766220814 |+| 0x375625e0ea442770 |+| 0x37522eea6e67bf88 |+| 0x374e37f3f28cd05c |+| 0x42d85e77bbf66524 |+| 0x4e6284fb85a98ea4 |+| 0x59ecab7f4fa64cdc |+| 0x6576d20319ec9fcc |+| 0x7100f886e47c8774 |+| 0x7c8b1f0aaf5603d4 |+| 0x8815458e7a7914ec |+| 0x939f6c1245e5babc |+| 0x9f299296119bf544 |+| 0xaab3b919dd9bc484 |+| 0xb63ddf9da9e5287c |+| 0xc1c806217678212c |+| 0xcd522ca54354ae94 |+| 0xd8dc5329107ad0b4 |+| 0xe46679acddea878c |+| done
private theorem cost_9_0 : Band 9 17 9 0 :=
  0xb10ae7aede0c7a0 |+| 0xb0cb89d17b8d352 |+| 0xb08c2bf4193d07c |+| 0xb04cce16b71bf1e |+| 0xb00d70395529f38 |+| 0xafce125bf3670ca |+| 0xaf8eb47e91d33d4 |+| 0xaf4f56a1306e856 |+| done
private theorem cost_9_1 : Band 8 17 9 1 :=
  0x1ed53a7dbdc9bc70 |+| 0x1ed14447696d0d2e |+| 0x23626f24ee74bebe |+| 0x27f39a02737f61c6 |+| 0x2c84c4dff88cf646 |+| 0x3115efbd7d9d7c3e |+| 0x35a71a9b02b0f3ae |+| 0x3a38457887c75c96 |+| 0x3ec970560ce0b6f6 |+| done
private theorem cost_9_2 : Band 7 17 9 2 :=
  0x361dd734407b51c0 |+| 0x3619e0fdec1d29c2 |+| 0x3615eac797c07a80 |+| 0x400679633e8d61e8 |+| 0x49f707fee56900a8 |+| 0x53e7969a8c5356c0 |+| 0x5dd82536334c6430 |+| 0x67c8b3d1da5428f8 |+| 0x71b9426d816aa518 |+| 0x7ba9d109288fd890 |+| done
private theorem cost_9_3 : Band 6 17 9 3 :=
  0x452d1e2f35a833f8 |+| 0x4529280fa2961ede |+| 0x452531f00f858280 |+| 0x45213bd07c765ede |+| 0x528bc1937fed0056 |+| 0x5ff647568389e4e6 |+| 0x6d60cd19874d0c8e |+| 0x7acb52dc8b36774e |+| 0x8835d89f8f462526 |+| 0x95a05e62937c1616 |+| 0xa30ae42597d84a1e |+| done
private theorem cost_9_4 : Band 5 17 9 4 :=
  0x4c04df18bc2551f0 |+| 0x4c00e90fea5f4fba |+| 0x4bfcf307189ac640 |+| 0x4bf8fcfe46d7b582 |+| 0x4bf506f575161d80 |+| 0x5af4162b5b9301a0 |+| 0x69f3256142597a78 |+| 0x78f2349729698808 |+| 0x87f143cd10c32a50 |+| 0x96f05302f8666150 |+| 0xa5ef6238e0532d08 |+| 0xb4ee716ec8898d78 |+| done
private theorem cost_10_0 : Band 8 8 10 0 :=
  done
private theorem cost_10_1 : Band 8 8 10 1 :=
  done
private theorem cost_10_2 : Band 8 8 10 2 :=
  done
private theorem cost_10_3 : Band 7 8 10 3 :=
  0x5802a153dd05243a |+| done
private theorem cost_10_4 : Band 6 8 10 4 :=
  0x6439c6a9fcb5e811 |+| 0x6435d1a59656c8a5 |+| done
private theorem cost_10_5 : Band 5 8 10 5 :=
  0x675ff45b830338f0 |+| 0x675bff6dddf02c68 |+| 0x67580a8038de989c |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 10) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 16457975671636526988 := by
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
