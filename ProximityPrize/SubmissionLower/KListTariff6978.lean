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
    (hv : 48544 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

local notation:65 s:65 " +[" len "," val "]" => extendSum (n := len) (y := val) s rfl

private theorem cutoff_0 : (gap A + 2) * Gq ⟨29, 0, 0⟩ < donorMargin := by
  refine excluded (n := 215) (v := 0x6b506d1823) (cofactor_zero 29) ?_ (by decide)
  exact emptySum (capRow 29 0)
    +[32,0x2256b1d500] +[32,0x1bb1088500] +[32,0x150b5f3500] +[32,0xe65b5e500] +[32,0x7c185eed5] +[32,0x204ccd454] +[23,0x114ae0fa]
private theorem cutoff_1 : (gap A + 2) * Gq ⟨27, 1, 0⟩ < donorMargin := by
  refine excluded (n := 231) (v := 0x6d84ba8a69) (cofactor_index 27 1 (by decide)) ?_ (by decide)
  exact emptySum (capRow 27 1)
    +[32,0x2212251e10] +[32,0x1b2e784810] +[32,0x14b1ace210] +[32,0xe9946ec10] +[32,0x8e2ca6610] +[32,0x3a466bebf] +[32,0x71d8d75c] +[7,0x1f59fe]
private theorem cutoff_2 : (gap A + 2) * Gq ⟨26, 2, 0⟩ < donorMargin := by
  refine excluded (n := 240) (v := 0x6b3f82d565) (cofactor_index 26 2 (by decide)) ?_ (by decide)
  exact emptySum (capRow 26 2)
    +[32,0x21aeef0cc0] +[32,0x1a4eb77ec0] +[32,0x13b463f0c0] +[32,0xdd69462c0] +[32,0x8abe8d4c0] +[32,0x42c3310a0] +[32,0xdbed2c05] +[16,0x2dae500]
private theorem cutoff_3 : (gap A + 2) * Gq ⟨24, 3, 0⟩ < donorMargin := by
  refine excluded (n := 260) (v := 0x6bbd394d63) (cofactor_index 24 3 (by decide)) ?_ (by decide)
  exact emptySum (capRow 24 3)
    +[32,0x2167a579d0] +[32,0x19b70e41d0] +[32,0x131a8ff9d0] +[32,0xd7f2ea1d0] +[32,0x8d1ee39d0] +[32,0x4ffd2c1d0] +[32,0x1f9a3bb87] +[32,0x395ff91c] +[4,0x245e0]
private theorem cutoff_4 : (gap A + 2) * Gq ⟨22, 4, 0⟩ < donorMargin := by
  refine excluded (n := 284) (v := 0x6abea92b57) (cofactor_index 22 4 (by decide)) ?_ (by decide)
  exact emptySum (capRow 22 4)
    +[32,0x211ebfc090] +[32,0x1913f3a490] +[32,0x1260798890] +[32,0xce6516c90] +[32,0x8877b5090] +[32,0x525f73490] +[32,0x2a3c51890] +[32,0xe46e7103] +[28,0xf84c264]
private theorem cutoff_5 : (gap A + 2) * Gq ⟨18, 5, 0⟩ < donorMargin := by
  refine excluded (n := 347) (v := 0x6d3dd4b913) (cofactor_index 18 5 (by decide)) ?_ (by decide)
  exact emptySum (capRow 18 5)
    +[32,0x210a57a198] +[32,0x18ed9caa98] +[32,0x1243604398] +[32,0xce74e6c98] +[32,0x8b5132598] +[32,0x5885a6e98] +[32,0x33cd04798] +[32,0x1ae20b098] +[32,0xb7f7a998] +[32,0x36013298] +[27,0x4da5423]
private theorem cutoff_6 : (gap A + 2) * Gq ⟨13, 6, 0⟩ < donorMargin := by
  refine excluded (n := 326) (v := 0x6c0f74fa42) (cofactor_index 13 6 (by decide)) ?_ (by decide)
  exact emptySum (capRow 13 6)
    +[32,0x210c5a41a0] +[32,0x18edd001a0] +[32,0x123b4941a0] +[32,0xcd30601a0] +[32,0x8934641a0] +[32,0x55a4a01a0] +[32,0x3065141a0] +[32,0x1759c01a0] +[32,0x866a41a0] +[32,0x16fc01a0] +[6,0x17aa02]
private theorem cutoff_7 : (gap A + 2) * Gq ⟨4, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 0x6ce2c95f64) (cofactor_index 4 7 (by decide)) ?_ (by decide)
  exact emptySum (capRow 4 7)
    +[32,0x2170641c30] +[32,0x19becd5830] +[32,0x13136f4430] +[32,0xd6bfde030] +[32,0x8c62d2c30] +[32,0x51fb12830] +[32,0x2763dd430] +[32,0xc7873030] +[23,0x10876de4]

private def cutoff : ℕ → ℕ
  | 0 => 29
  | 1 => 27
  | 2 => 26
  | 3 => 24
  | 4 => 22
  | 5 => 18
  | _ => 13

private theorem reject {a : Jn}
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (dNb hp hB hJ (Nat.zero_le a.C))))

private theorem limits {b j c : ℕ}
    (capacity : 0 < b → donorMargin ≤ (gap A + 2) * Gq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 6 ∧ b < cutoff j := by
  have hj : j ≤ 6 := by
    by_contra! h
    exact reject (a := ⟨b, j, c⟩) capacity (by decide : 0 < 4)
      (show 4 ≤ b by omega) (show 7 ≤ j by omega) cutoff_7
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
  have hp : 0 < cutoff j := by interval_cases j <;> decide
  exact ⟨hj, Nat.lt_of_not_ge fun hb => reject (a := ⟨b, j, c⟩) capacity hp hb le_rfl hc⟩

def lowFee (s : Source) : ℕ := errors A * R₁ s + gap A * H s ^ 2
def regularFee (s : Source) : ℕ := errors A * (2 * R₂ s) + gap A * s.B
def commonFee (a : Jn) : ℕ :=
  lowFee (tariffShape a) + if a.C = 0 then 0 else regularFee (tariffShape a)

def offCommonFee (a : Jn) : ℕ :=
  errors A * properDegree a + gap A * componentCap a

private theorem exact_chart :
    chartCaps = ⟨24378742, 7208770, 3014577⟩ := by
  have ha : a₀ small = 24378742 := rfl
  have hd : D small = 7208770 := rfl
  have he : e small = 3014577 := by
    have hx : t * (small.C - 1) + k - 2 = 3014577 := rfl
    have hy : D small / 2 = 3604385 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 29959880775308661 := by decide +kernel

private def fee (r n : ℕ) := 82531 * r + 48542 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨24378742, 7208770, 3014577⟩) (componentCap a) + 29959880775308661

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82531 := rfl
  have hgap : gap A = 48542 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 3878953220751507784

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 3878953220751507784)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail


private theorem cost_0_0 : Band 0 29 0 0 :=
  0x259080b27a43ab0 |+| 0x256ee7452ea25d4 |+| 0x254d4dd7e318c34 |+| 0x252bb584ad3fbb6 |+| 0x250a1d3177961b0 |+| 0x24e884de421be22 |+|
  0x24c6ec8b0cd110c |+| 0x24a55437d7b5a6e |+| 0x2483bbe4a2c9a48 |+| 0x246223916e0d09a |+| 0x24408b3e397fd64 |+| 0x241ef2eb05220a6 |+|
  0x23fd5a97d0f3a60 |+| 0x23dbc2449cf4a92 |+| 0x23ba29f1692513c |+| 0x2398919e3584e5e |+| 0x2376f94b02141f8 |+| 0x235560f7ced2c0a |+|
  0x2333c8a49bc0c94 |+| 0x2312305168de396 |+| 0x22f097fe362b110 |+| 0x22ceffab03a7502 |+| 0x22ad6757d152f6c |+| 0x228bcf049f2e04e |+|
  0x226a36b16d387a8 |+| 0x22489e5e3b7257a |+| 0x2227060b09db9c4 |+| 0x22056db7d874486 |+| 0x21e3d564a73c5c0 |+| done
private theorem cost_1_0 : Band 1 27 1 0 :=
  0x24d375664cba477 |+| 0x24b1e336ae011bd |+| 0x2490522124f8825 |+| 0x246ec10b9c1f505 |+| 0x244d2ff6137585d |+| 0x242b9ee08afb22d |+|
  0x240a0dcb02b0275 |+| 0x23e87cb57a94935 |+| 0x23c6eb9ff2a866d |+| 0x23a55a8a6aeba1d |+| 0x2383c974e35e445 |+| 0x2362385f5c004e5 |+|
  0x2340a749d4d1bfd |+| 0x231f16344dd298d |+| 0x22fd851ec702d95 |+| 0x22dbf4094062815 |+| 0x22ba62f3b9f190d |+| 0x2298d1de33b007d |+|
  0x227740c8ad9de65 |+| 0x2255afb327bb2c5 |+| 0x22341e9da207d9d |+| 0x22128d881c83eed |+| 0x21f0fc72972f6b5 |+| 0x21cf6b5d120a4f5 |+|
  0x21adda478d149ad |+| 0x218c4932084e4dd |+| done
private theorem cost_2_0 : Band 2 26 2 0 :=
  0x2415b748719c1b3 |+| 0x23f42edb423f2a1 |+| 0x23d2a66e1311a07 |+| 0x23b11e00e4137e5 |+| 0x238f9593b544c3b |+| 0x236e0d2686a5709 |+|
  0x234c84b9583584f |+| 0x232afc4c29f500d |+| 0x230973defbe3e43 |+| 0x22e7eb71ce022f1 |+| 0x22c66304a04fe17 |+| 0x22a4da9772ccfb5 |+|
  0x2283522a45797cb |+| 0x2261c9bd1855659 |+| 0x2240414feb60b5f |+| 0x221eb8e2be9b6dd |+| 0x21fd307592058d3 |+| 0x21dba808659f141 |+|
  0x21ba1f9b3968027 |+| 0x2198972e0d60585 |+| 0x21770ec0e18815b |+| 0x21558653b5df3a9 |+| 0x2133fde68a65c6f |+| 0x211275795f1bbad |+| done
private theorem cost_2_1 : Band 1 26 2 1 :=
  0x264e24413b36916 |+| 0x262c9c24a304482 |+| 0x28e06de6cc82982 |+| 0x2b943fa8f6304fa |+| 0x2e48116b200d6ea |+| 0x30fbe32d4a19f52 |+|
  0x33afb4ef7455e32 |+| 0x366386b19ec138a |+| 0x39175873c95bf5a |+| 0x3bcb2a35f4261a2 |+| 0x3e7efbf81f1fa62 |+| 0x4132cdba4a4899a |+|
  0x43e69f7c75a0f4a |+| 0x469a713ea128b72 |+| 0x494e4300ccdfe12 |+| 0x4c0214c2f8c672a |+| 0x4eb5e68524dc6ba |+| 0x5169b8475121cc2 |+|
  0x541d8a097d96942 |+| 0x56d15bcbaa3ac3a |+| 0x59852d8dd70e5aa |+| 0x5c38ff500411592 |+| 0x5eecd1123143bf2 |+| 0x61a0a2d45ea58ca |+|
  0x645474968c36c1a |+| done
private theorem cost_3_0 : Band 3 24 3 0 :=
  0x2358d56273ce3aa |+| 0x233754d42227a18 |+| 0x2315d445d0b06fe |+| 0x22f453b77f68a5c |+| 0x22d2d3292e50432 |+| 0x22b1529add67480 |+|
  0x228fd20c8cadb46 |+| 0x226e517e3c23884 |+| 0x224cd0efebc8c3a |+| 0x222b50619b9d668 |+| 0x2209cfd34ba170e |+| 0x21e84f44fbd4e2c |+|
  0x21c6ceb6ac37bc2 |+| 0x21a54e285cc9fd0 |+| 0x2183cd9a0d8ba56 |+| 0x21624d0bbe7cb54 |+| 0x2140cc7d6f9d2ca |+| 0x211f4bef20ed0b8 |+|
  0x20fdcb60d26c51e |+| 0x20dc4ad2841affc |+| 0x20baca4435f9152 |+| done
private theorem cost_3_1 : Band 2 24 3 1 :=
  0x33bc03646640646 |+| 0x339a82857af63d4 |+| 0x4010bcdcb907a58 |+| 0x4c86f733f748754 |+| 0x58fd318b35b8ac8 |+| 0x65736be274584b4 |+|
  0x71e9a639b327518 |+| 0x7e5fe090f225bf4 |+| 0x8ad61ae83153948 |+| 0x974c553f70b0d14 |+| 0xa3c28f96b03d758 |+| 0xb038c9edeff9814 |+|
  0xbcaf04452fe4f48 |+| 0xc9253e9c6fffcf4 |+| 0xd59b78f3b04a118 |+| 0xe211b34af0c3bb4 |+| 0xee87eda2316ccc8 |+| 0xfafe27f97245454 |+|
  0x107746250b34d258 |+| 0x113ea9ca7f4846d4 |+| 0x12060d6ff35eb1c8 |+| 0x12cd711567781334 |+| done
private theorem cost_4_0 : Band 4 22 4 0 :=
  0x229b749ce1976d2 |+| 0x2279fd581a82660 |+| 0x22588613539cc66 |+| 0x22370ece8ce68e4 |+| 0x22159789c65fbda |+| 0x21f420450008548 |+|
  0x21d2a90039e052e |+| 0x21b131bb73e7b8c |+| 0x218fba76ae1e862 |+| 0x216e4331e884bb0 |+| 0x214ccbed231a576 |+| 0x212b54a85ddf5b4 |+|
  0x2109dd6398d3c6a |+| 0x20e8661ed3f7998 |+| 0x20c6eeda0f4ad3e |+| 0x20a577954acd75c |+| 0x20840050867f7f2 |+| 0x2062890bc260f00 |+| done
private theorem cost_4_1 : Band 3 22 4 1 :=
  0x4b8cc0a9b822c7d |+| 0x4b6b4873269bfcd |+| 0x61f484985c7ce8d |+| 0x787dc0bd928d3c5 |+| 0x8f06fce2c8ccf75 |+| 0xa5903907ff3c19d |+|
  0xbc19752d35daa3d |+| 0xd2a2b1526ca8955 |+| 0xe92bed77a3a5ee5 |+| 0xffb5299cdad2aed |+| 0x1163e65c2122ed6d |+| 0x12cc7a1e749ba665 |+|
  0x14350de0c81755d5 |+| 0x159da1a31b95fbbd |+| 0x170635656f17981d |+| 0x186ec927c29c2af5 |+| 0x19d75cea1623b445 |+| 0x1b3ff0ac69ae340d |+|
  0x1ca8846ebd3baa4d |+| done
private theorem cost_4_2 : Band 2 22 4 2 :=
  0x5e74859ac7cc74c |+| 0x5e530ecee309300 |+| 0x5e319802fe5d9f0 |+| 0x7f1e6594f157b9c |+| 0xa00b3326e53eda0 |+| 0xc0f800b8da12ffc |+|
  0xe1e4ce4acfd42b0 |+| 0x102d19bdcc6825bc |+| 0x123be696ebe1d920 |+| 0x144ab3700b6a5cdc |+| 0x165980492b01b0f0 |+| 0x18684d224aa7d55c |+|
  0x1a7719fb6a5cca20 |+| 0x1c85e6d48a208f3c |+| 0x1e94b3ada9f324b0 |+| 0x20a38086c9d48a7c |+| 0x22b24d5fe9c4c0a0 |+| 0x24c11a3909c3c71c |+|
  0x26cfe71229d19df0 |+| 0x28deb3eb49ee451c |+| done
private theorem cost_5_0 : Band 5 18 5 0 :=
  0x21debc1d13650f8 |+| 0x21bd4cb72a06606 |+| 0x219bdd5140d718c |+| 0x217a6deb57d738a |+| 0x2158fe856f06c00 |+| 0x21378f1f8665aee |+|
  0x21161fb99df4054 |+| 0x20f4b053b5b1c32 |+| 0x20d340edcd9ee88 |+| 0x20b1d187e5bb756 |+| 0x20906221fe0769c |+| 0x206ef2bc1682c5a |+|
  0x204d83562f2d890 |+| done
private theorem cost_5_1 : Band 4 18 5 1 :=
  0x6d71520a23a532c |+| 0x6d4fe1113f0689e |+| 0x8dec1d99bfdbbfa |+| 0xae885a2240e05ce |+| 0xcf2496aac21461a |+| 0xefc0d3334377cde |+|
  0x1105d0fbbc50aa1a |+| 0x130f94c4446ccdce |+| 0x1519588ccc8be7fa |+| 0x17231c5554adf89e |+| 0x192ce01ddcd2ffba |+| 0x1b36a3e664fafd4e |+|
  0x1d4067aeed25f15a |+| 0x1f4a2b777553dbde |+| done
private theorem cost_5_2 : Band 3 18 5 2 :=
  0xa803d9f7bb38180 |+| 0xa7e26a69835cf56 |+| 0xa7c0fadb4b99868 |+| 0xe18ca527c9e01ec |+| 0x11b584f744913bc8 |+| 0x15523f9c0c9345fc |+|
  0x18eefa40d4a42088 |+| 0x1c8bb4e59cc3cb6c |+| 0x20286f8a64f246a8 |+| 0x23c52a2f2d2f923c |+| 0x2761e4d3f57bae28 |+| 0x2afe9f78bdd69a6c |+|
  0x2e9b5a1d86405708 |+| 0x323814c24eb8e3fc |+| 0x35d4cf6717404148 |+| done
private theorem cost_6_0 : Band 6 13 6 0 :=
  0x2104773915b30fe |+| 0x20e3128763c12cc |+| 0x20c1add5b1feb12 |+| 0x20a04924006b9d0 |+| 0x207ee4724f07f06 |+| 0x205d7fc09dd3ab4 |+|
  0x203c1b0eeccecda |+| done
private theorem cost_6_1 : Band 5 13 6 1 :=
  0x99685d0f67fca28 |+| 0x9946f4bedd2155c |+| 0xc3f6331555c60f4 |+| 0xeea5716bce9a304 |+| 0x11954afc2479db8c |+| 0x14403ee18c0d0a8c |+|
  0x16eb32c6f3a33004 |+| 0x199626ac5b3c4bf4 |+| done
private theorem cost_6_2 : Band 4 13 6 2 :=
  0x10b63186a8296e27 |+| 0x10b41b184a47f1bf |+| 0x10b204a9ec67f093 |+| 0x15e1b6adeb34e8a7 |+| 0x1b1168b1ea10b113 |+| 0x20411ab5e8fb49d7 |+|
  0x2570ccb9e7f4b2f3 |+| 0x2aa07ebde6fcec67 |+| 0x2fd030c1e613f633 |+| done
private theorem cost_6_3 : Band 3 13 6 3 :=
  0x128ae8522a0840cc |+| 0x1288d1fa76f2fcc8 |+| 0x1286bba2c3df3400 |+| 0x1284a54b10cce674 |+| 0x185a91437eac0464 |+| 0x1e307d3becb1a66c |+|
  0x240669345addcc8c |+| 0x29dc552cc93076c4 |+| 0x2fb2412537a9a514 |+| 0x35882d1da649577c |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 6) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 3878953220751507784 := by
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
