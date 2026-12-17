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
    (hv : 48331 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

private theorem cutoff_0 : (gap A + 2) * Gq ⟨36, 0, 0⟩ < donorMargin := by
  refine excluded (n := 173) (v := 370797483024) (cofactor_zero 36) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨35, 1, 0⟩ < donorMargin := by
  refine excluded (n := 178) (v := 366679523494) (cofactor_index 35 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨34, 2, 0⟩ < donorMargin := by
  refine excluded (n := 183) (v := 361352572484) (cofactor_index 34 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨32, 3, 0⟩ < donorMargin := by
  refine excluded (n := 195) (v := 364198193996) (cofactor_index 32 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨30, 4, 0⟩ < donorMargin := by
  refine excluded (n := 208) (v := 364640483467) (cofactor_index 30 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨28, 5, 0⟩ < donorMargin := by
  refine excluded (n := 223) (v := 361751592143) (cofactor_index 28 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨24, 6, 0⟩ < donorMargin := by
  refine excluded (n := 260) (v := 370509739293) (cofactor_index 24 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨20, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 367063822020) (cofactor_index 20 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨13, 8, 0⟩ < donorMargin := by
  refine excluded (n := 244) (v := 368314682820) (cofactor_index 13 8 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_9 : (gap A + 2) * Gq ⟨5, 9, 0⟩ < donorMargin := by
  refine excluded (n := 217) (v := 363718271920) (cofactor_index 5 9 (by decide)) ?_ (by decide)
  decide +kernel
private def cutoff : ℕ → ℕ
  | 0 => 36
  | 1 => 35
  | 2 => 34
  | 3 => 32
  | 4 => 30
  | 5 => 28
  | 6 => 24
  | 7 => 20
  | _ => 13

private theorem reject {a : Jn}
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (dNb hp hB hJ (Nat.zero_le a.C))))

private theorem limits {b j c : ℕ}
    (capacity : 0 < b → donorMargin ≤ (gap A + 2) * Gq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 8 ∧ b < cutoff j := by
  have hj : j ≤ 8 := by
    by_contra! h
    exact reject (a := ⟨b, j, c⟩) capacity (by decide : 0 < 5)
      (show 5 ≤ b by omega) (show 9 ≤ j by omega) cutoff_9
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
  have hp : 0 < cutoff j := by interval_cases j <;> decide
  exact ⟨hj, Nat.lt_of_not_ge fun hb => reject (a := ⟨b, j, c⟩) capacity hp hb le_rfl hc⟩

def lowFee (s : Source) : ℕ := errors A * R₁ s + gap A * H s ^ 2
def regularFee (s : Source) : ℕ := errors A * (2 * R₂ s) + gap A * s.B
def commonFee (a : Jn) : ℕ :=
  lowFee (tariffShape a) + if a.C = 0 then 0 else regularFee (tariffShape a)

def offCommonFee (a : Jn) : ℕ :=
  errors A * properDegree a + gap A * componentCap a

private theorem exact_chart :
    chartCaps = ⟨36961318, 11140825, 5111673⟩ := by
  have ha : a₀ small = 36961318 := rfl
  have hd : D small = 11140825 := rfl
  have he : e small = 5111673 := by
    have hx : t * (small.C - 1) + k - 2 = 5111673 := rfl
    have hy : D small / 2 = 5570412 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 185904155619090660 := by decide +kernel

private def fee (r n : ℕ) := 82744 * r + 48329 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨36961318, 11140825, 5111673⟩) (componentCap a) + 185904155619090660

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82744 := rfl
  have hgap : gap A = 48329 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 9696608724407360899

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 9696608724407360899)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 36 0 0 :=
  0x71c0c599746e232 |+| 0x718c4dbfe0809da |+| 0x7157d5e64caab14 |+| 0x71235f2788e424d |+| 0x70eee868c54ccaa |+| 0x70ba71aa01e4a2b |+| 0x7085faeb3eabad0 |+| 0x7051842c7ba1e99 |+| 0x701d0d6db8c7586 |+| 0x6fe896aef61bf97 |+| 0x6fb41ff0339fccc |+| 0x6f7fa9317152d25 |+| 0x6f4b3272af350a2 |+| 0x6f16bbb3ed46743 |+| 0x6ee244f52b87108 |+| 0x6eadce3669f6df1 |+| 0x6e795777a895dfe |+| 0x6e44e0b8e76412f |+| 0x6e1069fa2661784 |+| 0x6ddbf33b658e0fd |+| 0x6da77c7ca4e9d9a |+| 0x6d7305bde474d5b |+| 0x6d3e8eff242f040 |+| 0x6d0a18406418649 |+| 0x6cd5a181a430f76 |+| 0x6ca12ac2e478bc7 |+| 0x6c6cb40424efb3c |+| 0x6c383d456595dd5 |+| 0x6c03c686a66b392 |+| 0x6bcf4fc7e76fc73 |+| 0x6b9ad90928a3878 |+| 0x6b66624a6a067a1 |+| 0x6b31eb8bab989ee |+| 0x6afd74cced59f5f |+| 0x6ac8fe0e2f4a7f4 |+| 0x6a94874f716a3ad |+| done
private theorem cost_1_0 : Band 1 35 1 0 :=
  0x7091704d1e83c52 |+| 0x705d04c2d75f87c |+| 0x70289a53604aaa5 |+| 0x6ff42fe3e964ff2 |+| 0x6fbfc57472ae863 |+| 0x6f8b5b04fc273f8 |+| 0x6f56f09585cf2b1 |+| 0x6f2286260fa648e |+| 0x6eee1bb699ac98f |+| 0x6eb9b14723e21b4 |+| 0x6e8546d7ae46cfd |+| 0x6e50dc6838dab6a |+| 0x6e1c71f8c39dcfb |+| 0x6de807894e901b0 |+| 0x6db39d19d9b1989 |+| 0x6d7f32aa6502486 |+| 0x6d4ac83af0822a7 |+| 0x6d165dcb7c313ec |+| 0x6ce1f35c080f855 |+| 0x6cad88ec941cfe2 |+| 0x6c791e7d2059a93 |+| 0x6c44b40dacc5868 |+| 0x6c10499e3960961 |+| 0x6bdbdf2ec62ad7e |+| 0x6ba774bf53244bf |+| 0x6b730a4fe04cf24 |+| 0x6b3e9fe06da4cad |+| 0x6b0a3570fb2bd5a |+| 0x6ad5cb0188e212b |+| 0x6aa1609216c7820 |+| 0x6a6cf622a4dc239 |+| 0x6a388bb3331ff76 |+| 0x6a042143c192fd7 |+| 0x69cfb6d4503535c |+| done
private theorem cost_2_0 : Band 2 34 2 0 :=
  0x6f615841a47a894 |+| 0x6f2cfb3c491e535 |+| 0x6ef89e36edf14fa |+| 0x6ec4413192f37e3 |+| 0x6e8fe42c3824df0 |+| 0x6e5b8726dd85721 |+| 0x6e272a218315376 |+| 0x6df2cd1c28d42ef |+| 0x6dbe7016cec258c |+| 0x6d8a131174dfb4d |+| 0x6d55b60c1b2c432 |+| 0x6d215906c1a803b |+| 0x6cecfc016852f68 |+| 0x6cb89efc0f2d1b9 |+| 0x6c8441f6b63672e |+| 0x6c4fe4f15d6efc7 |+| 0x6c1b87ec04d6b84 |+| 0x6be72ae6ac6da65 |+| 0x6bb2cde15433c6a |+| 0x6b7e70dbfc29193 |+| 0x6b4a13d6a44d9e0 |+| 0x6b15b6d14ca1551 |+| 0x6ae159cbf5243e6 |+| 0x6aacfcc69dd659f |+| 0x6a789fc146b7a7c |+| 0x6a4442bbefc827d |+| 0x6a0fe5b69907da2 |+| 0x69db88b14276beb |+| 0x69a72babec14d58 |+| 0x6972cea695e21e9 |+| 0x693e71a13fde99e |+| 0x690a149bea0a477 |+| done
private theorem cost_2_1 : Band 1 34 2 1 :=
  0x71b46e4f955ac44 |+| 0x7180114a38f626e |+| 0x7422ed6064e2580 |+| 0x76c5c97690fdbb6 |+| 0x7968a58cbd48510 |+| 0x7c0b81a2e9c218e |+| 0x7eae5db9166b130 |+| 0x815139cf43433f6 |+| 0x83f415e5704a9e0 |+| 0x8696f1fb9d812ee |+| 0x8939ce11cae6f20 |+| 0x8bdcaa27f87be76 |+| 0x8e7f863e26400f0 |+| 0x91226254543368e |+| 0x93c53e6a8255f50 |+| 0x96681a80b0a7b36 |+| 0x990af696df28a40 |+| 0x9badd2ad0dd8c6e |+| 0x9e50aec33cb81c0 |+| 0xa0f38ad96bc6a36 |+| 0xa39666ef9b045d0 |+| 0xa6394305ca7148e |+| 0xa8dc1f1bfa0d670 |+| 0xab7efb3229d8b76 |+| 0xae21d74859d33a0 |+| 0xb0c4b35e89fceee |+| 0xb3678f74ba55d60 |+| 0xb60a6b8aeaddef6 |+| 0xb8ad47a11b953b0 |+| 0xbb5023b74c7bb8e |+| 0xbdf2ffcd7d91690 |+| 0xc095dbe3aed64b6 |+| 0xc338b7f9e04a600 |+| done
private theorem cost_3_0 : Band 3 32 3 0 :=
  0x6e324330a0b6b55 |+| 0x6dfdf31c2d715da |+| 0x6dc9a307ba5b383 |+| 0x6d9552f34774450 |+| 0x6d6102ded4bc841 |+| 0x6d2cb2ca6233f56 |+| 0x6cf862b5efda98f |+| 0x6cc412a17db06ec |+| 0x6c8fc28d0bb576d |+| 0x6c5b727899e9b12 |+| 0x6c272264284d1db |+| 0x6bf2d24fb6dfbc8 |+| 0x6bbe823b45a18d9 |+| 0x6b8a3226d49290e |+| 0x6b55e21263b2c67 |+| 0x6b2191fdf3022e4 |+| 0x6aed41e98280c85 |+| 0x6ab8f1d5122e94a |+| 0x6a84a1c0a20b933 |+| 0x6a5051ac3217c40 |+| 0x6a1c0197c253271 |+| 0x69e7b18352bdbc6 |+| 0x69b3616ee35783f |+| 0x697f115a74207dc |+| 0x694ac1460518a9d |+| 0x691671319640082 |+| 0x68e2211d279698b |+| 0x68add108b91c5b8 |+| 0x687980f44ad1509 |+| done
private theorem cost_3_1 : Band 2 32 3 1 :=
  0x7eb97e0aa90cbd4 |+| 0x7e852d549971680 |+| 0x8af0e9bdb720d16 |+| 0x975ca626d4ff6d0 |+| 0xa3c8628ff30d3ae |+| 0xb0341ef9114a3b0 |+| 0xbc9fdb622fb66d6 |+| 0xc90b97cb4e51d20 |+| 0xd57754346d1c68e |+| 0xe1e3109d8c16320 |+| 0xee4ecd06ab3f2d6 |+| 0xfaba896fca975b0 |+| 0x1072645d8ea1ebae |+| 0x11392024209d54d0 |+| 0x11ffdbeab29bb116 |+| 0x12c697b1449d0080 |+| 0x138d5377d6a1430e |+| 0x14540f3e68a878c0 |+| 0x151acb04fab2a196 |+| 0x15e186cb8cbfbd90 |+| 0x16a842921ecfccae |+| 0x176efe58b0e2cef0 |+| 0x1835ba1f42f8c456 |+| 0x18fc75e5d511ace0 |+| 0x19c331ac672d888e |+| 0x1a89ed72f94c5760 |+| 0x1b50a9398b6e1956 |+| 0x1c1765001d92ce70 |+| 0x1cde20c6afba76ae |+| 0x1da4dc8d41e51210 |+| done
private theorem cost_4_0 : Band 4 30 4 0 :=
  0x6d02b8b517d334a |+| 0x6cce76ac5babb3b |+| 0x6c9a34a39fb3650 |+| 0x6c65f29ae3ea489 |+| 0x6c31b09228505e6 |+| 0x6bfd6e896ce5a67 |+| 0x6bc92c80b1aa20c |+| 0x6b94ea77f69dcd5 |+| 0x6b60a86f3bc0ac2 |+| 0x6b2c66668112bd3 |+| 0x6af8245dc694008 |+| 0x6ac3e2550c44761 |+| 0x6a8fa04c52241de |+| 0x6a5b5e439832f7f |+| 0x6a271c3ade71044 |+| 0x69f2da3224de42d |+| 0x69be98296b7ab3a |+| 0x698a5620b24656b |+| 0x69561417f9412c0 |+| 0x6921d20f406b339 |+| 0x68ed900687c46d6 |+| 0x68b94dfdcf4cd97 |+| 0x68850bf5170477c |+| 0x6850c9ec5eeb485 |+| 0x681c87e3a7014b2 |+| 0x67e845daef46803 |+| done
private theorem cost_4_1 : Band 3 30 4 1 :=
  0x962839256add008 |+| 0x95f3f5d97711ebe |+| 0xac7960bdec2d220 |+| 0xc2fecba261778a6 |+| 0xd9843686d6f1250 |+| 0xf009a16b4c99f1e |+| 0x1068f0c4fc271f10 |+| 0x11d1477343879226 |+| 0x13399e218aeaf860 |+| 0x14a1f4cfd25151be |+| 0x160a4b7e19ba9e40 |+| 0x1772a22c6126dde6 |+| 0x18daf8daa89610b0 |+| 0x1a434f88f008369e |+| 0x1baba637377d4fb0 |+| 0x1d13fce57ef55be6 |+| 0x1e7c5393c6705b40 |+| 0x1fe4aa420dee4dbe |+| 0x214d00f0556f3360 |+| 0x22b5579e9cf30c26 |+| 0x241dae4ce479d810 |+| 0x258604fb2c03971e |+| 0x26ee5ba973904950 |+| 0x2856b257bb1feea6 |+| 0x29bf090602b28720 |+| 0x2b275fb44a4812be |+| 0x2c8fb66291e09180 |+| done
private theorem cost_4_2 : Band 2 30 4 2 :=
  0xa935a3c421909d4 |+| 0xa9016192fcb4e80 |+| 0xa8cd1f61d7f0cbe |+| 0xc9bcf88d8a60f38 |+| 0xeaacd1b93dbd166 |+| 0x10b9caae4f205348 |+| 0x12c8c8410a7394de |+| 0x14d7c5d3c5d59628 |+| 0x16e6c36681465726 |+| 0x18f5c0f93cc5d7d8 |+| 0x1b04be8bf854183e |+| 0x1d13bc1eb3f11858 |+| 0x1f22b9b16f9cd826 |+| 0x2131b7442b5757a8 |+| 0x2340b4d6e72096de |+| 0x254fb269a2f895c8 |+| 0x275eaffc5edf5466 |+| 0x296dad8f1ad4d2b8 |+| 0x2b7cab21d6d910be |+| 0x2d8ba8b492ec0e78 |+| 0x2f9aa6474f0dcbe6 |+| 0x31a9a3da0b3e4908 |+| 0x33b8a16cc77d85de |+| 0x35c79eff83cb8268 |+| 0x37d69c9240283ea6 |+| 0x39e59a24fc93ba98 |+| 0x3bf497b7b90df63e |+| 0x3e03954a7596f198 |+| done
private theorem cost_5_0 : Band 5 28 5 0 :=
  0x6bbd27185b9d483 |+| 0x6b88f31b56939e0 |+| 0x6b54bf1e51b9261 |+| 0x6b208b214d0de06 |+| 0x6aec57244891ccf |+| 0x6ab823274444ebc |+| 0x6a83ef2a40273cd |+| 0x6a4fbb2d3c38c02 |+| 0x6a1b8730387975b |+| 0x69e7533334e95d8 |+| 0x69b31f363188779 |+| 0x697eeb392e56c3e |+| 0x694ab73c2b54427 |+| 0x6916833f2880f34 |+| 0x68e24f4225dcd65 |+| 0x68ae1b452367eba |+| 0x6879e7482122333 |+| 0x6845b34b1f0bad0 |+| 0x68117f4e1d24591 |+| 0x67dd4b511b6c376 |+| 0x67a9175419e347f |+| 0x6774e35718898ac |+| 0x6740af5a175effd |+| done
private theorem cost_5_1 : Band 4 28 5 1 :=
  0xb7b19708a7d30b8 |+| 0xb77d600c00d13f0 |+| 0xd81c7850fe51496 |+| 0xf8bb9095fc00860 |+| 0x1195aa8daf9def4e |+| 0x139f9c11ff7ec960 |+| 0x15a98d964f629696 |+| 0x17b37f1a9f4956f0 |+| 0x19bd709eef330a6e |+| 0x1bc762233f1fb110 |+| 0x1dd153a78f0f4ad6 |+| 0x1fdb452bdf01d7c0 |+| 0x21e536b02ef757ce |+| 0x23ef28347eefcb00 |+| 0x25f919b8ceeb3156 |+| 0x28030b3d1ee98ad0 |+| 0x2a0cfcc16eead76e |+| 0x2c16ee45beef1730 |+| 0x2e20dfca0ef64a16 |+| 0x302ad14e5f007020 |+| 0x3234c2d2af0d894e |+| 0x343eb456ff1d95a0 |+| 0x3648a5db4f309516 |+| 0x3852975f9f4687b0 |+| done
private theorem cost_5_2 : Band 3 28 5 2 :=
  0xf2840170207c84a |+| 0xf24fcb8e486a178 |+| 0xf21b95ac706f438 |+| 0x12bfabf30ed759e6 |+| 0x165d9e8b56b67f48 |+| 0x19fb91239ea4645e |+| 0x1d9983bbe6a10928 |+| 0x213776542eac6da6 |+| 0x24d568ec76c691d8 |+| 0x28735b84beef75be |+| 0x2c114e1d07271958 |+| 0x2faf40b54f6d7ca6 |+| 0x334d334d97c29fa8 |+| 0x36eb25e5e026825e |+| 0x3a89187e289924c8 |+| 0x3e270b16711a86e6 |+| 0x41c4fdaeb9aaa8b8 |+| 0x4562f04702498a3e |+| 0x4900e2df4af72b78 |+| 0x4c9ed57793b38c66 |+| 0x503cc80fdc7ead08 |+| 0x53dabaa825588d5e |+| 0x5778ad406e412d68 |+| 0x5b169fd8b7388d26 |+| 0x5eb49271003eac98 |+| done
private theorem cost_6_0 : Band 6 24 6 0 :=
  0x6a8e044c75a0178 |+| 0x6a59de5b27b4441 |+| 0x6a25b869d9f7a2e |+| 0x69f192788c6a33f |+| 0x69bd6c873f0bf74 |+| 0x69894695f1dcecd |+| 0x695520a4a4dd14a |+| 0x6920fab3580c6eb |+| 0x68ecd4c20b6afb0 |+| 0x68b8aed0bef8b99 |+| 0x688488df72b5aa6 |+| 0x685062ee26a1cd7 |+| 0x681c3cfcdabd22c |+| 0x67e8170b8f07aa5 |+| 0x67b3f11a4381642 |+| 0x677fcb28f82a503 |+| 0x674ba537ad026e8 |+| 0x67177f466209bf1 |+| done
private theorem cost_6_1 : Band 5 24 6 1 :=
  0xe3541ff0fff75fc |+| 0xe31ff65e74c5d3e |+| 0x10dd8bd1ec9b1ab0 |+| 0x1389183df1eccb46 |+| 0x1634a4a9f7416f00 |+| 0x18e03115fc9905de |+| 0x1b8bbd8201f38fe0 |+| 0x1e3749ee07510d06 |+| 0x20e2d65a0cb17d50 |+| 0x238e62c61214e0be |+| 0x2639ef32177b3750 |+| 0x28e57b9e1ce48106 |+| 0x2b91080a2250bde0 |+| 0x2e3c947627bfedde |+| 0x30e820e22d321100 |+| 0x3393ad4e32a72746 |+| 0x363f39ba381f30b0 |+| 0x38eac6263d9a2d3e |+| 0x3b96529243181cf0 |+| done
private theorem cost_6_2 : Band 4 24 6 2 :=
  0x155b3478f3cfb4d4 |+| 0x1557f1f1780b920c |+| 0x1554af69fc48e8d6 |+| 0x1a86a3ea571d3b00 |+| 0x1fb8986ab2004cde |+| 0x24ea8ceb0cf21e70 |+| 0x2a1c816b67f2afb6 |+| 0x2f4e75ebc30200b0 |+| 0x34806a6c1e20115e |+| 0x39b25eec794ce1c0 |+| 0x3ee4536cd48871d6 |+| 0x441647ed2fd2c1a0 |+| 0x49483c6d8b2bd11e |+| 0x4e7a30ede693a050 |+| 0x53ac256e420a2f36 |+| 0x58de19ee9d8f7dd0 |+| 0x5e100e6ef9238c1e |+| 0x634202ef54c65a20 |+| 0x6873f76fb077e7d6 |+| 0x6da5ebf00c383540 |+| done
private theorem cost_6_3 : Band 3 24 6 3 :=
  0x1732b2db700dee0b |+| 0x172f7065a138c139 |+| 0x172c2defd2650df9 |+| 0x1728eb7a0392d44b |+| 0x1d0187bd07ec033b |+| 0x22da24000c6b8aff |+| 0x28b2c04311116b97 |+| 0x2e8b5c8615dda503 |+| 0x3463f8c91ad03743 |+| 0x3a3c950c1fe92257 |+| 0x4015314f2528663f |+| 0x45edcd922a8e02fb |+| 0x4bc669d53019f88b |+| 0x519f061835cc46ef |+| 0x5777a25b3ba4ee27 |+| 0x5d503e9e41a3ee33 |+| 0x6328dae147c94713 |+| 0x690177244e14f8c7 |+| 0x6eda13675487034f |+| 0x74b2afaa5b1f66ab |+| 0x7a8b4bed61de22db |+| done
private theorem cost_7_0 : Band 7 20 7 0 :=
  0x6948da5f5c507b1 |+| 0x6914c279c5827e6 |+| 0x68e0aa942ee3b3f |+| 0x68ac92ae98741bc |+| 0x68787ac90233b5d |+| 0x684462e36c22822 |+| 0x68104afdd64080b |+| 0x67dc3318408db18 |+| 0x67a81b32ab0a149 |+| 0x6774034d15b5a9e |+| 0x673feb678090717 |+| 0x670bd381eb9a6b4 |+| 0x66d7bb9c56d3975 |+| done
private theorem cost_7_1 : Band 6 20 7 1 :=
  0x118fa4227c5173e4 |+| 0x118c625ff55b5f30 |+| 0x14d989b3b020d96e |+| 0x1826b1076ae946d0 |+| 0x1b73d85b25b4a756 |+| 0x1ec0ffaee082fb00 |+| 0x220e27029b5441ce |+| 0x255b4e5656287bc0 |+| 0x28a875aa10ffa8d6 |+| 0x2bf59cfdcbd9c910 |+| 0x2f42c45186b6dc6e |+| 0x328feba54196e2f0 |+| 0x35dd12f8fc79dc96 |+| 0x392a3a4cb75fc960 |+| done
private theorem cost_7_2 : Band 5 20 7 2 :=
  0x1d223a07cad72d8a |+| 0x1d1ef84543df9f44 |+| 0x1d1bb682bce98a90 |+| 0x23e1acd97dd159ae |+| 0x2aa7a3303ec7e880 |+| 0x316d9986ffcd3706 |+| 0x38338fddc0e14540 |+| 0x3ef986348204132e |+| 0x45bf7c8b4335a0d0 |+| 0x4c8572e20475ee26 |+| 0x534b6938c5c4fb30 |+| 0x5a115f8f8722c7ee |+| 0x60d755e6488f5460 |+| 0x679d4c3d0a0aa086 |+| 0x6e634293cb94ac60 |+| done
private theorem cost_7_3 : Band 4 20 7 3 :=
  0x2263642041e4f865 |+| 0x2260226f67dc6015 |+| 0x225ce0be8dd54157 |+| 0x22599f0db3cf9c2b |+| 0x2ab397a77006290f |+| 0x330d90412c630ec7 |+| 0x3b6788dae8e64d53 |+| 0x43c18174a58fe4b3 |+| 0x4c1b7a0e625fd4e7 |+| 0x547572a81f561def |+| 0x5ccf6b41dc72bfcb |+| 0x652963db99b5ba7b |+| 0x6d835c75571f0dff |+| 0x75dd550f14aeba57 |+| 0x7e374da8d264bf83 |+| 0x8691464290411d83 |+| done
private theorem cost_8_0 : Band 8 13 8 0 :=
  0x681a1f4319399a6 |+| 0x67e615693989747 |+| 0x67b20b8f5a0880c |+| 0x677e01b57ab6bf5 |+| 0x6749f7db9b94302 |+| done
private theorem cost_8_1 : Band 7 13 8 1 :=
  0x158d0739f00bdce8 |+| 0x1589c64e0ad2cc3e |+| 0x197888897b0f0348 |+| 0x1d674ac4eb4e2d76 |+| 0x21560d005b904ac8 |+| 0x2544cf3bcbd55b3e |+| done
private theorem cost_8_2 : Band 6 13 8 2 :=
  0x267d3947511eba84 |+| 0x2679f85b6be43048 |+| 0x2676b76f86ab1f9e |+| 0x2ed0afae5a96db38 |+| 0x372aa7ed2e915686 |+| 0x3f84a02c029a9188 |+| 0x47de986ad6b28c3e |+| done
private theorem cost_8_3 : Band 5 13 8 3 :=
  0x3029980e4a334553 |+| 0x3026573411e7b10d |+| 0x30231659d99d9659 |+| 0x301fd57fa154f537 |+| 0x3b0037529bc36957 |+| 0x45e099259658364b |+| 0x50c0faf891135c13 |+| 0x5ba15ccb8bf4daaf |+| done
private theorem cost_8_4 : Band 4 13 8 4 :=
  0x32a7c0dfbec11e22 |+| 0x32a4801733647fd2 |+| 0x32a13f4ea8095b14 |+| 0x329dfe861cafafe8 |+| 0x329abdbd91577e4e |+| 0x3e21c86e054aa198 |+| 0x49a8d31e79878366 |+| 0x552fddceee0e23b8 |+| 0x60b6e87f62de828e |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 8) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 9696608724407360899 := by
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
