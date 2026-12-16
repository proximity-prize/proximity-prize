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
    (hv : 48476 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

local notation:65 s:65 " +[" len "," val "]" => extendSum (n := len) (y := val) s rfl

private theorem cutoff_0 : (gap A + 2) * Gq ⟨31, 0, 0⟩ < donorMargin := by
  refine excluded (n := 201) (v := 431011443016) (cofactor_zero 31) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨29, 1, 0⟩ < donorMargin := by
  refine excluded (n := 215) (v := 439364797608) (cofactor_index 29 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨28, 2, 0⟩ < donorMargin := by
  refine excluded (n := 223) (v := 431122227911) (cofactor_index 28 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨26, 3, 0⟩ < donorMargin := by
  refine excluded (n := 240) (v := 433670819173) (cofactor_index 26 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨24, 4, 0⟩ < donorMargin := by
  refine excluded (n := 260) (v := 431351046574) (cofactor_index 24 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨21, 5, 0⟩ < donorMargin := by
  refine excluded (n := 297) (v := 433454327505) (cofactor_index 21 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨16, 6, 0⟩ < donorMargin := by
  refine excluded (n := 326) (v := 438442406382) (cofactor_index 16 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨9, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 436224599090) (cofactor_index 9 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨4, 8, 0⟩ < donorMargin := by
  refine excluded (n := 244) (v := 411638205300) (cofactor_index 4 8 (by decide)) ?_ (by decide)
  decide +kernel
private def cutoff : ℕ → ℕ
  | 0 => 31
  | 1 => 29
  | 2 => 28
  | 3 => 26
  | 4 => 24
  | 5 => 21
  | 6 => 16
  | _ => 9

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

private theorem low_eq : lowFee small = 49083698286879198 := by decide +kernel

private def fee (r n : ℕ) := 82599 * r + 48474 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨27262249, 7995181, 3538851⟩) (componentCap a) + 49083698286879198

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82599 := rfl
  have hgap : gap A = 48474 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 5172485029493520213

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 5172485029493520213)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail


private theorem cost_0_0 : Band 0 31 0 0 :=
  0x313eb93da5b5a70 |+| 0x31195d3dcdb799e |+| 0x30f4013df5d1380 |+| 0x30cea6586f1b068 |+| 0x30a94b72e8942b8 |+| 0x3083f08d623ca70 |+| 0x305e95a7dc14790 |+| 0x30393ac2561ba18 |+| 0x3013dfdcd052208 |+| 0x2fee84f74ab7f60 |+| 0x2fc92a11c54d220 |+| 0x2fa3cf2c4011a48 |+| 0x2f7e7446bb057d8 |+| 0x2f5919613628ad0 |+| 0x2f33be7bb17b330 |+| 0x2f0e63962cfd0f8 |+| 0x2ee908b0a8ae428 |+| 0x2ec3adcb248ecc0 |+| 0x2e9e52e5a09eac0 |+| 0x2e78f8001cdde28 |+| 0x2e539d1a994c6f8 |+| 0x2e2e423515ea530 |+| 0x2e08e74f92b78d0 |+| 0x2de38c6a0fb41d8 |+| 0x2dbe31848ce0048 |+| 0x2d98d69f0a3b420 |+| 0x2d737bb987c5d60 |+| 0x2d4e20d4057fc08 |+| 0x2d28c5ee8369018 |+| 0x2d036b090181990 |+| 0x2cde10237fc9870 |+| done
private theorem cost_1_0 : Band 1 29 1 0 :=
  0x3066864710a2709 |+| 0x304132c91155395 |+| 0x301be0656338327 |+| 0x2ff68e01b54a821 |+| 0x2fd13b9e078c283 |+| 0x2fabe93a59fd24d |+| 0x2f8696d6ac9d77f |+| 0x2f614472ff6d219 |+| 0x2f3bf20f526c21b |+| 0x2f169faba59a785 |+| 0x2ef14d47f8f8257 |+| 0x2ecbfae44c85291 |+| 0x2ea6a880a041833 |+| 0x2e81561cf42d33d |+| 0x2e5c03b948483af |+| 0x2e36b1559c92989 |+| 0x2e115ef1f10c4cb |+| 0x2dec0c8e45b5575 |+| 0x2dc6ba2a9a8db87 |+| 0x2da167c6ef95701 |+| 0x2d7c156344cc7e3 |+| 0x2d56c2ff9a32e2d |+| 0x2d31709befc89df |+| 0x2d0c1e38458daf9 |+| 0x2ce6cbd49b8217b |+| 0x2cc17970f1a5d65 |+| 0x2c9c270d47f8eb7 |+| 0x2c76d4a99e7b571 |+| done
private theorem cost_2_0 : Band 2 28 2 0 :=
  0x2f8dc2d975d6d05 |+| 0x2f687a11f07acf2 |+| 0x2f43314a6b4e247 |+| 0x2f1de882e650d04 |+| 0x2ef89fbb6182d29 |+| 0x2ed356f3dce42b6 |+| 0x2eae0e2c5874dab |+| 0x2e88c564d434e08 |+| 0x2e637c9d50243cd |+| 0x2e3e33d5cc42efa |+| 0x2e18eb0e4890f8f |+| 0x2df3a246c50e58c |+| 0x2dce597f41bb0f1 |+| 0x2da910b7be971be |+| 0x2d83c7f03ba27f3 |+| 0x2d5e7f28b8dd390 |+| 0x2d3936613647495 |+| 0x2d13ed99b3e0b02 |+| 0x2ceea4d231a96d7 |+| 0x2cc95c0aafa1814 |+| 0x2ca413432dc8eb9 |+| 0x2c7eca7bac1fac6 |+| 0x2c5981b42aa5c3b |+| 0x2c3438eca95b318 |+| 0x2c0ef025283ff5d |+| 0x2be9a75da75410a |+| done
private theorem cost_2_1 : Band 1 28 2 1 :=
  0x31d0daf526e7f5b |+| 0x31ab922da0839f3 |+| 0x345c3c43d44ff2f |+| 0x370ce65a084b9d3 |+| 0x39bd90703c769df |+| 0x3c6e3a8670d0f53 |+| 0x3f1ee49ca55aa2f |+| 0x41cf8eb2da13a73 |+| 0x448038c90efc01f |+| 0x4730e2df4413b33 |+| 0x49e18cf5795abaf |+| 0x4c92370baed1193 |+| 0x4f42e121e476cdf |+| 0x51f38b381a4bd93 |+| 0x54a4354e50503af |+| 0x5754df648683f33 |+| 0x5a05897abce701f |+| 0x5cb63390f379673 |+| 0x5f66dda72a3b22f |+| 0x621787bd612c353 |+| 0x64c831d3984c9df |+| 0x6778dbe9cf9c5d3 |+| 0x6a298600071b72f |+| 0x6cda30163ec9df3 |+| 0x6f8ada2c76a7a1f |+| 0x723b8442aeb4bb3 |+| 0x74ec2e58e6f12af |+| done
private theorem cost_3_0 : Band 3 26 3 0 :=
  0x2eb5bead0850321 |+| 0x2e907f08ae7309a |+| 0x2e6b3f6454c537b |+| 0x2e45ffbffb46bc4 |+| 0x2e20c01ba1f7975 |+| 0x2dfb807748d7c8e |+| 0x2dd640d2efe750f |+| 0x2db1012e97262f8 |+| 0x2d8bc18a3e94649 |+| 0x2d6681e5e631f02 |+| 0x2d4142418dfed23 |+| 0x2d1c029d35fb0ac |+| 0x2cf6c2f8de2699d |+| 0x2cd1835486817f6 |+| 0x2cac43b02f0bbb7 |+| 0x2c87040bd7c54e0 |+| 0x2c61c46780ae371 |+| 0x2c3c84c329c676a |+| 0x2c17451ed30e0cb |+| 0x2bf2057a7c84f94 |+| 0x2bccc5d6262b3c5 |+| 0x2ba78631d000d5e |+| 0x2b82468d7a05c5f |+| done
private theorem cost_3_1 : Band 2 26 3 1 :=
  0x3f26965ff9b7353 |+| 0x3f01561a4c03b49 |+| 0x4b76790371309c5 |+| 0x57eb9bec968cda9 |+| 0x6460bed5bc186f5 |+| 0x70d5e1bee1d35a9 |+| 0x7d4b04a807bd9c5 |+| 0x89c027912dd7349 |+| 0x96354a7a5420235 |+| 0xa2aa6d637a98689 |+| 0xaf1f904ca140045 |+| 0xbb94b335c816f69 |+| 0xc809d61eef1d3f5 |+| 0xd47ef9081652de9 |+| 0xe0f41bf13db7d45 |+| 0xed693eda654c209 |+| 0xf9de61c38d0fc35 |+| 0x1065384acb502bc9 |+| 0x112c8a795dd250c5 |+| 0x11f3dca7f0576b29 |+| 0x12bb2ed682df7af5 |+| 0x13828105156a8029 |+| 0x1449d333a7f87ac5 |+| 0x151125623a896ac9 |+| done
private theorem cost_4_0 : Band 4 24 4 0 :=
  0x2ddd63b288bcfa2 |+| 0x2db82e4baa86858 |+| 0x2d92f8e4cc7f676 |+| 0x2d6dc37deea79fc |+| 0x2d488e1710ff2ea |+| 0x2d2358b03386140 |+| 0x2cfe2349563c4fe |+| 0x2cd8ede27921e24 |+| 0x2cb3b87b9c36cb2 |+| 0x2c8e8314bf7b0a8 |+| 0x2c694dade2eea06 |+| 0x2c44184706918cc |+| 0x2c1ee2e02a63cfa |+| 0x2bf9ad794e65690 |+| 0x2bd47812729658e |+| 0x2baf42ab96f69f4 |+| 0x2b8a0d44bb863c2 |+| 0x2b64d7dde0452f8 |+| 0x2b3fa2770533796 |+| 0x2b1a6d102a5119c |+| done
private theorem cost_4_1 : Band 3 24 4 1 :=
  0x56e18340e640700 |+| 0x56bc4c976165a05 |+| 0x6d46923bcb7c4aa |+| 0x83d0d7e035c24b7 |+| 0x9a5b1d84a037a2c |+| 0xb0e563290adc509 |+| 0xc76fa8cd75b054e |+| 0xddf9ee71e0b3afb |+| 0xf48434164be6610 |+| 0x10b0e79bab74868d |+| 0x12198bf5f22d9c72 |+| 0x1382305038e9a7bf |+| 0x14ead4aa7fa8a874 |+| 0x16537904c66a9e91 |+| 0x17bc1d5f0d2f8a16 |+| 0x1924c1b953f76b03 |+| 0x1a8d66139ac24158 |+| 0x1bf60a6de1900d15 |+| 0x1d5eaec82860ce3a |+| 0x1ec753226f3484c7 |+| 0x202ff77cb60b30bc |+| done
private theorem cost_4_2 : Band 2 24 4 2 :=
  0x69d77661c23fb28 |+| 0x69b240d28d7512a |+| 0x698d0b4358c21e0 |+| 0x8a7d12fd3b43b52 |+| 0xab6d1ab71eb1fcc |+| 0xcc5d2271030cf4e |+| 0xed4d2a2ae8549d8 |+| 0x10e3d31e4ce88f6a |+| 0x12f2d399eb5aa004 |+| 0x1501d41589db7ba6 |+| 0x1710d491286b2250 |+| 0x191fd50cc7099402 |+| 0x1b2ed58865b6d0bc |+| 0x1d3dd6040472d87e |+| 0x1f4cd67fa33dab48 |+| 0x215bd6fb4217491a |+| 0x236ad776e0ffb1f4 |+| 0x2579d7f27ff6e5d6 |+| 0x2788d86e1efce4c0 |+| 0x2997d8e9be11aeb2 |+| 0x2ba6d9655d3543ac |+| 0x2db5d9e0fc67a3ae |+| done
private theorem cost_5_0 : Band 5 21 5 0 :=
  0x2ceedbbc7e5333b |+| 0x2cc9b0931bc372e |+| 0x2ca48569b963089 |+| 0x2c7f5a405731f4c |+| 0x2c5a2f16f530377 |+| 0x2c3503ed935dd0a |+| 0x2c0fd8c431bac05 |+| 0x2beaad9ad047068 |+| 0x2bc582716f02a33 |+| 0x2ba057480ded966 |+| 0x2b7b2c1ead07e01 |+| 0x2b5600f54c51804 |+| 0x2b30d5cbebca76f |+| 0x2b0baaa28b72c42 |+| 0x2ae67f792b4a67d |+| 0x2ac1544fcb51620 |+| done
private theorem cost_5_1 : Band 4 21 5 1 :=
  0x78b2473f7663b8a |+| 0x788d1917ca39bed |+| 0x992c805d291250a |+| 0xb9cbe7a2881a38f |+| 0xda6b4ee7e75177c |+| 0xfb0ab62d46b80d1 |+| 0x11baa1d72a64df8e |+| 0x13c4984b806133b3 |+| 0x15ce8ebfd6607d40 |+| 0x17d885342c62bc35 |+| 0x19e27ba88267f092 |+| 0x1bec721cd8701a57 |+| 0x1df668912e7b3984 |+| 0x20005f0584894e19 |+| 0x220a5579da9a5816 |+| 0x24144bee30ae577b |+| 0x261e426286c54c48 |+| done
private theorem cost_5_2 : Band 3 21 5 2 :=
  0xb35b5cd97ad9396 |+| 0xb3362fcc1ebf6f6 |+| 0xb31102bec2bd50a |+| 0xece52766f5610c0 |+| 0x126b94c0f28f177e |+| 0x1608d70b75d6e944 |+| 0x19a61955f92d8612 |+| 0x1d435ba07c92ede8 |+| 0x20e09deb000720c6 |+| 0x247de035838a1eac |+| 0x281b2280071be79a |+| 0x2bb864ca8abc7b90 |+| 0x2f55a7150e6bda8e |+| 0x32f2e95f922a0494 |+| 0x36902baa15f6f9a2 |+| 0x3a2d6df499d2b9b8 |+| 0x3dcab03f1dbd44d6 |+| 0x4167f289a1b69afc |+| done
private theorem cost_6_0 : Band 6 16 6 0 :=
  0x2c16cd2a46c3559 |+| 0x2bf1ac3e5fda489 |+| 0x2bcc8b527920921 |+| 0x2ba76a669296321 |+| 0x2b82497aac3b289 |+| 0x2b5d288ec60f759 |+| 0x2b3807a2e013191 |+| 0x2b12e6b6fa46131 |+| 0x2aedc5cb14a8639 |+| 0x2ac8a4df2f3a0a9 |+| done
private theorem cost_6_1 : Band 5 16 6 1 :=
  0xa497ccedbdbd765 |+| 0xa472a8623a6c2d7 |+| 0xcf273262de2e81d |+| 0xf9dbbc6382202cb |+| 0x12490466426412e1 |+| 0x14f44d064ca9185f |+| 0x179f95a656f11345 |+| 0x1a4ade46613c0393 |+| 0x1cf626e66b89e949 |+| 0x1fa16f8675dac467 |+| 0x224cb826802e94ed |+| done
private theorem cost_6_2 : Band 4 16 6 2 :=
  0x116b4c1b0af4f9f5 |+| 0x1168f9e3f7c0e864 |+| 0x1166a7ace48e5187 |+| 0x16973664d1f3426a |+| 0x1bc7c51cbf66fe55 |+| 0x20f853d4ace98548 |+| 0x2628e28c9a7ad743 |+| 0x2b597144881af446 |+| 0x3089fffc75c9dc51 |+| 0x35ba8eb463878f64 |+| 0x3aeb1d6c51540d7f |+| 0x401bac243f2f56a2 |+| done
private theorem cost_6_3 : Band 3 16 6 3 :=
  0x134108bb2bddf7dd |+| 0x133eb695bdaae949 |+| 0x133c64704f795569 |+| 0x133a124ae1493c3d |+| 0x1910fe01f8351b75 |+| 0x1ee7e9b90f4770f5 |+| 0x24bed57026803cbd |+| 0x2a95c1273ddf7ecd |+| 0x306cacde55653725 |+| 0x364398956d1165c5 |+| 0x3c1a844c84e40aad |+| 0x41f170039cdd25dd |+| 0x47c85bbab4fcb755 |+| done
private theorem cost_7_0 : Band 7 9 7 0 :=
  0x2b28919c845ce8f |+| 0x2b037aee191a8fc |+| done
private theorem cost_7_1 : Band 6 9 7 1 :=
  0xda7c3e1e4383b44 |+| 0xda57232ee90b1c5 |+| 0x10f20cfead1b7334 |+| done
private theorem cost_7_2 : Band 5 9 7 2 :=
  0x19343a1c0e621a35 |+| 0x1931e86d18b91602 |+| 0x192f96be23118c83 |+| 0x1ff371d1d5aeb4e2 |+| done
private theorem cost_7_3 : Band 4 9 7 3 :=
  0x1e721a21d15ea6cf |+| 0x1e6fc88480b6a599 |+| 0x1e6d76e730101f17 |+| 0x1e6b2549df6b1349 |+| 0x26c24d623aac2f39 |+| done
private theorem total_le {b j c : ℕ} (hj : j ≤ 7) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 5172485029493520213 := by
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
