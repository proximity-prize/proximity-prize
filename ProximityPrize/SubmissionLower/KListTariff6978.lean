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
    (hv : 48564 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

local notation:65 s:65 " +[" len "," val "]" => extendSum (n := len) (y := val) s rfl

private theorem cutoff_0 : (gap A + 2) * Gq ⟨28, 0, 0⟩ < donorMargin := by
  refine excluded (n := 223) (v := 0x6f2af83b8c) (cofactor_zero 28) ?_ (by decide)
  exact emptySum (capRow 28 0)
    +[32,0x2274f35340] +[32,0x1c09f79340] +[32,0x159efbd340] +[32,0xf34001340] +[32,0x8c929c41c] +[32,0x2debb733c] +[31,0x312c3734]
private theorem cutoff_1 : (gap A + 2) * Gq ⟨27, 1, 0⟩ < donorMargin := by
  refine excluded (n := 231) (v := 0x6d84ba8a69) (cofactor_index 27 1 (by decide)) ?_ (by decide)
  exact emptySum (capRow 27 1)
    +[32,0x2212251e10] +[32,0x1b2e784810] +[32,0x14b1ace210] +[32,0xe9946ec10] +[32,0x8e2ca6610] +[32,0x3a466bebf] +[32,0x71d8d75c] +[7,0x1f59fe]
private theorem cutoff_2 : (gap A + 2) * Gq ⟨25, 2, 0⟩ < donorMargin := by
  refine excluded (n := 250) (v := 0x6f0a00218d) (cofactor_index 25 2 (by decide)) ?_ (by decide)
  exact emptySum (capRow 25 2)
    +[32,0x21cbde7bd0] +[32,0x1a9ec65bd0] +[32,0x14307abbd0] +[32,0xe77fb9bd0] +[32,0x96c48fbd0] +[32,0x5046c0ab1] +[32,0x1757b2fa4] +[26,0x10b4bc28]
private theorem cutoff_3 : (gap A + 2) * Gq ⟨23, 3, 0⟩ < donorMargin := by
  refine excluded (n := 271) (v := 0x6f7331e56a) (cofactor_index 23 3 (by decide)) ?_ (by decide)
  exact emptySum (capRow 23 3)
    +[32,0x2183ef1248] +[32,0x1a02db5948] +[32,0x138baa7048] +[32,0xe0c385748] +[32,0x972610e48] +[32,0x5ac009548] +[32,0x2a723879a] +[32,0x8d50ca88] +[15,0x1aebc98]
private theorem cutoff_4 : (gap A + 2) * Gq ⟨21, 4, 0⟩ < donorMargin := by
  refine excluded (n := 297) (v := 0x6e25ab7e3e) (cofactor_index 21 4 (by decide)) ?_ (by decide)
  exact emptySum (capRow 21 4)
    +[32,0x213a65a270] +[32,0x195b9dd670] +[32,0x12c71c0a70] +[32,0xd60603e70] +[32,0x90aea7270] +[32,0x5aa3aa670] +[32,0x321d0da70] +[32,0x1552ddaa7] +[32,0x3bdcdbc5] +[9,0x2b12c2]
private theorem cutoff_5 : (gap A + 2) * Gq ⟨18, 5, 0⟩ < donorMargin := by
  refine excluded (n := 347) (v := 0x6d3dd4b913) (cofactor_index 18 5 (by decide)) ?_ (by decide)
  exact emptySum (capRow 18 5)
    +[32,0x210a57a198] +[32,0x18ed9caa98] +[32,0x1243604398] +[32,0xce74e6c98] +[32,0x8b5132598] +[32,0x5885a6e98] +[32,0x33cd04798] +[32,0x1ae20b098] +[32,0xb7f7a998] +[32,0x36013298] +[27,0x4da5423]
private theorem cutoff_6 : (gap A + 2) * Gq ⟨12, 6, 0⟩ < donorMargin := by
  refine excluded (n := 326) (v := 0x6e0d8a925e) (cofactor_index 12 6 (by decide)) ?_ (by decide)
  exact emptySum (capRow 12 6)
    +[32,0x2126bf1850] +[32,0x192d910e50] +[32,0x128e890450] +[32,0xd2b46fa50] +[32,0x8e56af050] +[32,0x59e94e650] +[32,0x33864dc50] +[32,0x1947ad250] +[32,0x9476c850] +[32,0x19f8be50] +[6,0x1b613e]
private theorem cutoff_7 : (gap A + 2) * Gq ⟨4, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 0x6ce2c95f64) (cofactor_index 4 7 (by decide)) ?_ (by decide)
  exact emptySum (capRow 4 7)
    +[32,0x2170641c30] +[32,0x19becd5830] +[32,0x13136f4430] +[32,0xd6bfde030] +[32,0x8c62d2c30] +[32,0x51fb12830] +[32,0x2763dd430] +[32,0xc7873030] +[23,0x10876de4]

private def cutoff : ℕ → ℕ
  | 0 => 28
  | 1 => 27
  | 2 => 25
  | 3 => 23
  | 4 => 21
  | 5 => 18
  | _ => 12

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

private theorem low_eq : lowFee small = 49031406066394518 := by decide +kernel

private def fee (r n : ℕ) := 82511 * r + 48562 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨27262249, 7995181, 3538851⟩) (componentCap a) + 49031406066394518

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82511 := rfl
  have hgap : gap A = 48562 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 3927501708605653130

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 3927501708605653130)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail


private theorem cost_0_0 : Band 0 28 0 0 :=
  0x31314ae804f0e30 |+| 0x310bf918a6cad76 |+| 0x30e6a74948bc820 |+| 0x30c15693eededb8 |+| 0x309c05de9530a18 |+| 0x3076b5293bb1d40 |+| 0x30516473e262730 |+| 0x302c13be89427e8 |+| 0x3006c3093051f68 |+| 0x2fe17253d790db0 |+| 0x2fbc219e7eff2c0 |+| 0x2f96d0e9269ce98 |+| 0x2f718033ce6a138 |+| 0x2f4c2f7e7666aa0 |+| 0x2f26dec91e92ad0 |+| 0x2f018e13c6ee1c8 |+| 0x2edc3d5e6f78f88 |+| 0x2eb6eca91833410 |+| 0x2e919bf3c11cf60 |+| 0x2e6c4b3e6a36178 |+| 0x2e46fa89137ea58 |+| 0x2e21a9d3bcf6a00 |+| 0x2dfc591e669e070 |+| 0x2dd708691074da8 |+| 0x2db1b7b3ba7b1a8 |+| 0x2d8c66fe64b0c70 |+| 0x2d6716490f15e00 |+| 0x2d41c593b9aa658 |+| done
private theorem cost_1_0 : Band 1 27 1 0 :=
  0x305952e8bae5ce9 |+| 0x30340998e374a2d |+| 0x300ec163103425f |+| 0x2fe9792d3d23159 |+| 0x2fc430f76a4171b |+| 0x2f9ee8c1978f3a5 |+| 0x2f79a08bc50c6f7 |+| 0x2f545855f2b9111 |+| 0x2f2f102020951f3 |+| 0x2f09c7ea4ea099d |+| 0x2ee47fb47cdb80f |+| 0x2ebf377eab45d49 |+| 0x2e99ef48d9df94b |+| 0x2e74a71308a8c15 |+| 0x2e4f5edd37a15a7 |+| 0x2e2a16a766c9601 |+| 0x2e04ce719620d23 |+| 0x2ddf863bc5a7b0d |+| 0x2dba3e05f55dfbf |+| 0x2d94f5d02543b39 |+| 0x2d6fad9a5558d7b |+| 0x2d4a6564859d685 |+| 0x2d251d2eb611657 |+| 0x2cffd4f8e6b4cf1 |+| 0x2cda8cc31787a53 |+| 0x2cb5448d4889e7d |+| done
private theorem cost_2_0 : Band 2 25 2 0 :=
  0x2f80ca99d1dc61d |+| 0x2f5b8bfd8861732 |+| 0x2f364d613f15f0f |+| 0x2f110ec4f5f9db4 |+| 0x2eebd028ad0d321 |+| 0x2ec6918c644ff56 |+| 0x2ea152f01bc2253 |+| 0x2e7c1453d363c18 |+| 0x2e56d5b78b34ca5 |+| 0x2e31971b43353fa |+| 0x2e0c587efb65217 |+| 0x2de719e2b3c46fc |+| 0x2dc1db466c532a9 |+| 0x2d9c9caa251151e |+| 0x2d775e0dddfee5b |+| 0x2d521f71971be60 |+| 0x2d2ce0d5506852d |+| 0x2d07a23909e42c2 |+| 0x2ce2639cc38f71f |+| 0x2cbd25007d6a244 |+| 0x2c97e6643774431 |+| 0x2c72a7c7f1adce6 |+| 0x2c4d692bac16c63 |+| done
private theorem cost_2_1 : Band 1 25 2 1 :=
  0x31c344c46aefcbb |+| 0x319e0628206c92b |+| 0x344df46ae519edf |+| 0x36fde2ada9f6b5b |+| 0x39add0f06f02e9f |+| 0x3c5dbf33343e8ab |+| 0x3f0dad75f9a997f |+| 0x41bd9bb8bf4411b |+| 0x446d89fb850df7f |+| 0x471d783e4b074ab |+| 0x49cd6681113009f |+| 0x4c7d54c3d78835b |+| 0x4f2d43069e0fcdf |+| 0x51dd314964c6d2b |+| 0x548d1f8c2bad43f |+| 0x573d0dcef2c321b |+| 0x59ecfc11ba086bf |+| 0x5c9cea54817d22b |+| 0x5f4cd897492145f |+| 0x61fcc6da10f4d5b |+| 0x64acb51cd8f7d1f |+| 0x675ca35fa12a3ab |+| 0x6a0c91a2698c0ff |+| 0x6cbc7fe5321d51b |+| done
private theorem cost_3_0 : Band 3 23 3 0 :=
  0x2ea90157ec741c9 |+| 0x2e83cbdc507c52a |+| 0x2e5e9660b4b3f53 |+| 0x2e3960e5191b044 |+| 0x2e142b697db17fd |+| 0x2deef5ede27767e |+| 0x2dc9c072476cbc7 |+| 0x2da48af6ac917d8 |+| 0x2d7f557b11e5ab1 |+| 0x2d5a1fff7769452 |+| 0x2d34ea83dd1c4bb |+| 0x2d0fb50842febec |+| 0x2cea7f8ca9109e5 |+| 0x2cc54a110f51ea6 |+| 0x2ca0149575c2a2f |+| 0x2c7adf19dc62c80 |+| 0x2c55a99e4332599 |+| 0x2c307422aa3157a |+| 0x2c0b3ea7115fc23 |+| 0x2be6092b78bd994 |+| done
private theorem cost_3_1 : Band 2 23 3 1 :=
  0x3f155d2016de2fb |+| 0x3ef02703530fd69 |+| 0x4b61e41ee11b9fd |+| 0x57d3a13a6f56d59 |+| 0x64455e55fdc177d |+| 0x70b71b718c5b869 |+| 0x7d28d88d1b2501d |+| 0x899a95a8aa1de99 |+| 0x960c52c439463dd |+| 0xa27e0fdfc89dfe9 |+| 0xaeefccfb58252bd |+| 0xbb618a16e7dbc59 |+| 0xc7d3473277c1cbd |+| 0xd445044e07d73e9 |+| 0xe0b6c169981c1dd |+| 0xed287e852890699 |+| 0xf99a3ba0b93421d |+| 0x1060bf8bc4a07469 |+| 0x1127db5d7db09d7d |+| 0x11eef72f36c3bd59 |+| 0x12b61300efd9d3fd |+| done
private theorem cost_4_0 : Band 4 21 4 0 :=
  0x2dd0e15fa1d4cf2 |+| 0x2dabb61eb6888e8 |+| 0x2d868addcb6bba6 |+| 0x2d615f9ce07e52c |+| 0x2d3c345bf5c057a |+| 0x2d17091b0b31c90 |+| 0x2cf1ddda20d2a6e |+| 0x2cccb29936a2f14 |+| 0x2ca787584ca2a82 |+| 0x2c825c1762d1cb8 |+| 0x2c5d30d679305b6 |+| 0x2c3805958fbe57c |+| 0x2c12da54a67bc0a |+| 0x2bedaf13bd68960 |+| 0x2bc883d2d484d7e |+| 0x2ba35891ebd0864 |+| 0x2b7e2d51034ba12 |+| done
private theorem cost_4_1 : Band 3 21 4 1 :=
  0x56c9d121f13a188 |+| 0x56a4a49eb74903d |+| 0x6d28c47b573cc72 |+| 0x83ace457f75ff6f |+| 0x9a31043497b2934 |+| 0xb0b5241138349c1 |+| 0xc73943edd8e6116 |+| 0xddbd63ca79c6f33 |+| 0xf44183a71ad7418 |+| 0x10ac5a383bc16fc5 |+| 0x12149c3605d8623a |+| 0x137cde33cff24b77 |+| 0x14e520319a0f2b7c |+| 0x164d622f642f0249 |+| 0x17b5a42d2e51cfde |+| 0x191de62af877943b |+| 0x1a862828c2a04f60 |+| 0x1bee6a268ccc014d |+| done
private theorem cost_4_2 : Band 2 21 4 2 :=
  0x69ba9865d126188 |+| 0x69956cfc9a45b22 |+| 0x69704193637d020 |+| 0x8a574d8e1ed59da |+| 0xab3e5988db1b57c |+| 0xcc256583984e306 |+| 0xed0c717e566e278 |+| 0x10df37d79157b3d2 |+| 0x12eda8973d575714 |+| 0x14fc1956e965cc3e |+| 0x170a8a1695831350 |+| 0x1918fad641af2c4a |+| 0x1b276b95edea172c |+| 0x1d35dc559a33d3f6 |+| 0x1f444d15468c62a8 |+| 0x2152bdd4f2f3c342 |+| 0x23612e949f69f5c4 |+| 0x256f9f544beefa2e |+| 0x277e1013f882d080 |+| done
private theorem cost_5_0 : Band 5 18 5 0 :=
  0x2ce29a782291913 |+| 0x2cbd7971e7f0d9e |+| 0x2c98586bad7f8f1 |+| 0x2c733765733db0c |+| 0x2c4e165f392b3ef |+| 0x2c28f558ff4839a |+| 0x2c03d452c594a0d |+| 0x2bdeb34c8c10748 |+| 0x2bb9924652bbb4b |+| 0x2b9471401996616 |+| 0x2b6f5039e0a07a9 |+| 0x2b4a2f33a7da004 |+| 0x2b250e2d6f42f27 |+| done
private theorem cost_5_1 : Band 4 18 5 1 :=
  0x78915c16098554a |+| 0x786c381256491fd |+| 0x9902b99604fc78a |+| 0xb9993b19b3df3df |+| 0xda2fbc9d62f16fc |+| 0xfac63e2112330e1 |+| 0x11b5cbfa4c1a418e |+| 0x13bf341287144903 |+| 0x15c89c2ac2114740 |+| 0x17d20442fd113c45 |+| 0x19db6c5b38142812 |+| 0x1be4d473731a0aa7 |+| 0x1dee3c8bae22e404 |+| 0x1ff7a4a3e92eb429 |+| done
private theorem cost_5_2 : Band 3 18 5 2 :=
  0xb32a71effcd523e |+| 0xb3054f064ca99d6 |+| 0xb2e02c1c9c95cd2 |+| 0xeca48b189003d50 |+| 0x12668ea14845efb6 |+| 0x1602d491079a7404 |+| 0x199f1a80c6fdca3a |+| 0x1d3b6070866ff258 |+| 0x20d7a66045f0ec5e |+| 0x2473ec500580b84c |+| 0x2810323fc51f5622 |+| 0x2bac782f84ccc5e0 |+| 0x2f48be1f44890786 |+| 0x32e5040f04541b14 |+| 0x368149fec42e008a |+| done
private theorem cost_6_0 : Band 6 12 6 0 :=
  0x2c0ac6d34919fd1 |+| 0x2be5b007bf24cf1 |+| 0x2bc0993c355f0d9 |+| 0x2b9b8270abc8b89 |+| 0x2b766ba52261d01 |+| 0x2b5154d9992a541 |+| done
private theorem cost_6_1 : Band 5 12 6 1 :=
  0xa46ae8da1dd5f95 |+| 0xa445ce6ff47708f |+| 0xceeeb2b4b5125bd |+| 0xf99796f975dd1b3 |+| 0x124407b3e36d7471 |+| 0x14ee95f82f800df7 |+| 0x1799243c7b959e45 |+| done
private theorem cost_6_2 : Band 4 12 6 2 :=
  0x11668be170b09d9d |+| 0x11643a4c6e4bb97c |+| 0x1161e8b76be850bf |+| 0x16910d15c32920c2 |+| 0x1bc031741a78c2ad |+| 0x20ef55d271d73680 |+| 0x261e7a30c9447c3b |+| 0x2b4d9e8f20c093de |+| done
private theorem cost_6_3 : Band 3 12 6 3 :=
  0x133bc863f1487f15 |+| 0x133976e08f14a5d9 |+| 0x1337255d2ce24801 |+| 0x1334d3d9cab1658d |+| 0x190a27d799292e8d |+| 0x1edf7bd567c77fb5 |+| 0x24b4cfd3368c5905 |+| 0x2a8a23d10577ba7d |+| 0x305f77ced489a41d |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 6) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 3927501708605653130 := by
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
