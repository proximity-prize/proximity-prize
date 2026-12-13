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
    (hv : 48554 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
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
  | 0 => 29
  | 1 => 27
  | 2 => 26
  | 3 => 24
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
    chartCaps = ⟨24116605, 7208770, 3014577⟩ := by
  have ha : a₀ small = 24116605 := rfl
  have hd : D small = 7208770 := rfl
  have he : e small = 3014577 := by
    have hx : t * (small.C - 1) + k - 2 = 3014577 := rfl
    have hy : D small / 2 = 3604385 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 29579363179717221 := by decide +kernel

private def fee (r n : ℕ) := 82521 * r + 48552 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨24116605, 7208770, 3014577⟩) (componentCap a) + 29579363179717221

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82521 := rfl
  have hgap : gap A = 48552 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 3877017918049834380

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 3877017918049834380)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail


private theorem cost_0_0 : Band 0 29 0 0 :=
  0x2535debffa6ec70 |+| 0x2514465d7cbcfd4 |+| 0x24f2adfaff22e88 |+| 0x24d116b28e79744 |+| 0x24af7f6a1dff6a0 |+| 0x248de821adb4c9c |+|
  0x246c50d93d99938 |+| 0x244ab990cdadc74 |+| 0x242922485df1650 |+| 0x24078affee646cc |+| 0x23e5f3b77f06de8 |+| 0x23c45c6f0fd8ba4 |+|
  0x23a2c526a0da000 |+| 0x23812dde320aafc |+| 0x235f9695c36ac98 |+| 0x233dff4d54fa4d4 |+| 0x231c6804e6b93b0 |+| 0x22fad0bc78a792c |+|
  0x22d939740ac5548 |+| 0x22b7a22b9d12804 |+| 0x22960ae32f8f160 |+| 0x2274739ac23b15c |+| 0x2252dc5255167f8 |+| 0x22314509e821534 |+|
  0x220fadc17b5b910 |+| 0x21ee16790ec538c |+| 0x21cc7f30a25e4a8 |+| 0x21aae7e83626c64 |+| 0x2189509fca1eac0 |+| done
private theorem cost_1_0 : Band 1 27 1 0 :=
  0x247a14e32e6f3c5 |+| 0x245883be2425f8b |+| 0x2436f3b326cd559 |+| 0x241563a829a41c7 |+| 0x23f3d39d2caa4d5 |+| 0x23d243922fdfe83 |+|
  0x23b0b3873344ed1 |+| 0x238f237c36d95bf |+| 0x236d93713a9d34d |+| 0x234c03663e9077b |+| 0x232a735b42b3249 |+| 0x2308e35047053b7 |+|
  0x22e753454b86bc5 |+| 0x22c5c33a5037a73 |+| 0x22a4332f5517fc1 |+| 0x2282a3245a27baf |+| 0x226113195f66e3d |+| 0x223f830e64d576b |+|
  0x221df3036a73739 |+| 0x21fc62f87040da7 |+| 0x21dad2ed763dab5 |+| 0x21b942e27c69e63 |+| 0x2197b2d782c58b1 |+| 0x217622cc895099f |+|
  0x215492c1900b12d |+| 0x213302b696f4f5b |+| done
private theorem cost_2_0 : Band 2 26 2 0 :=
  0x23bd9a96a385538 |+| 0x239c1333bb18cf8 |+| 0x237a8bd0d2dbb58 |+| 0x2359046deace058 |+| 0x23377d0b02efbf8 |+| 0x2315f5a81b40e38 |+|
  0x22f46e4533c1718 |+| 0x22d2e6e24c71698 |+| 0x22b15f7f6550cb8 |+| 0x228fd81c7e5f978 |+| 0x226e50b9979dcd8 |+| 0x224cc956b10b6d8 |+|
  0x222b41f3caa8778 |+| 0x2209ba90e474eb8 |+| 0x21e8332dfe70c98 |+| 0x21c6abcb189c118 |+| 0x21a5246832f6c38 |+| 0x21839d054d80df8 |+|
  0x216215a2683a658 |+| 0x21408e3f8323558 |+| 0x211f06dc9e3baf8 |+| 0x20fd7f79b983738 |+| 0x20dbf816d4faa18 |+| 0x20ba70b3f0a1398 |+| done
private theorem cost_2_1 : Band 1 26 2 1 :=
  0x25f5f63e458526a |+| 0x25d46f2bf1c3502 |+| 0x28882b788672106 |+| 0x2b3be7c51b503aa |+| 0x2defa411b05dcee |+| 0x30a3605e459acd2 |+|
  0x33571caadb07356 |+| 0x360ad8f770a307a |+| 0x38be9544066e43e |+| 0x3b7251909c68ea2 |+| 0x3e260ddd3292fa6 |+| 0x40d9ca29c8ec74a |+|
  0x438d86765f7558e |+| 0x464142c2f62da72 |+| 0x48f4ff0f8d155f6 |+| 0x4ba8bb5c242c81a |+| 0x4e5c77a8bb730de |+| 0x511033f552e9042 |+|
  0x53c3f041ea8e646 |+| 0x5677ac8e82632ea |+| 0x592b68db1a6762e |+| 0x5bdf2527b29b012 |+| 0x5e92e1744afe096 |+| 0x61469dc0e3907ba |+|
  0x63fa5a0d7c5257e |+| done
private theorem cost_3_0 : Band 3 24 3 0 :=
  0x2301f9ce28d08ea |+| 0x22e07a49df9ace2 |+| 0x22befac5969477a |+| 0x229d7b414dbd8b2 |+| 0x227bfbbd051608a |+| 0x225a7c38bc9df02 |+|
  0x2238fcb4745541a |+| 0x22177d302c3bfd2 |+| 0x21f5fdabe45222a |+| 0x21d47e279c97b22 |+| 0x21b2fea3550caba |+| 0x21917f1f0db10f2 |+|
  0x216fff9ac684dca |+| 0x214e80167f88142 |+| 0x212d009238bab5a |+| 0x210b810df21cc12 |+| 0x20ea0189abae36a |+| 0x20c88205656f162 |+|
  0x20a702811f5f5fa |+| 0x208582fcd97f132 |+| 0x2064037893ce30a |+| done
private theorem cost_3_1 : Band 2 24 3 1 :=
  0x3364a5af22351d8 |+| 0x334325da41dbcd2 |+| 0x3fb8fd3c9f1d55a |+| 0x4c2ed49efc8e482 |+| 0x58a4ac015a2ea4a |+| 0x651a8363b7fe6b2 |+|
  0x71905ac615fd9ba |+| 0x7e063228742c362 |+| 0x8a7c098ad28a3aa |+| 0x96f1e0ed3117a92 |+| 0xa367b84f8fd481a |+| 0xafdd8fb1eec0c42 |+|
  0xbc5367144ddc70a |+| 0xc8c93e76ad27872 |+| 0xd53f15d90ca207a |+| 0xe1b4ed3b6c4bf22 |+| 0xee2ac49dcc2546a |+| 0xfaa09c002c2e052 |+|
  0x1071673628c662da |+| 0x1138c4ac4eccdc02 |+| 0x1200222274d64bca |+| 0x12c77f989ae2b232 |+| done
private theorem cost_4_0 : Band 4 21 4 0 :=
  0x2245dbe5407a268 |+| 0x222465aa3816778 |+| 0x2202ef6f2fe2328 |+| 0x21e1793427dd578 |+| 0x21c002f92007e68 |+| 0x219e8cbe1861df8 |+|
  0x217d168310eb428 |+| 0x215ba04809a40f8 |+| 0x213a2a0d028c468 |+| 0x2118b3d1fba3e78 |+| 0x20f73d96f4eaf28 |+| 0x20d5c75bee61678 |+|
  0x20b45120e807468 |+| 0x2092dae5e1dc8f8 |+| 0x207164aadbe1428 |+| 0x204fee6fd6155f8 |+| 0x202e7834d078e68 |+| done
private theorem cost_4_1 : Band 3 21 4 1 :=
  0x4b35e32510e7516 |+| 0x4b146bf84591d52 |+| 0x619cf5294ae2a06 |+| 0x78257e5a5062d5a |+| 0x8eae078b561274e |+| 0xa53690bc5bf17e2 |+|
  0xbbbf19ed61fff16 |+| 0xd247a31e683dcea |+| 0xe8d02c4f6eab15e |+| 0xff58b5807547c72 |+| 0x115e13eb17c13e26 |+| 0x12c69c7e2830f67a |+|
  0x142f251138a3a56e |+| 0x1597ada449194b02 |+| 0x170036375991e736 |+| 0x1868beca6a0d7a0a |+| 0x19d1475d7a8c037e |+| 0x1b39cff08b0d8392 |+| done
private theorem cost_4_2 : Band 2 21 4 2 :=
  0x5e1d124732f4034 |+| 0x5dfb9c850922200 |+| 0x5dda26c2df67f1c |+| 0x7ec5eee19a913f4 |+| 0x9fb1b70056a79ec |+| 0xc09d7f1f13ab104 |+|
  0xe189473dd19b93c |+| 0x102750f5c9079294 |+| 0x12360d77b5043d0c |+| 0x1444c9f9a10fb8a4 |+| 0x1653867b8d2a055c |+| 0x186242fd79532334 |+|
  0x1a70ff7f658b122c |+| 0x1c7fbc0151d1d244 |+| 0x1e8e78833e27637c |+| 0x209d35052a8bc5d4 |+| 0x22abf18716fef94c |+| 0x24baae090380fde4 |+|
  0x26c96a8af011d39c |+| done
private theorem cost_5_0 : Band 5 18 5 0 :=
  0x218a643116f0276 |+| 0x2168f5d4adc33be |+| 0x2147877844c5ba6 |+| 0x2126191bdbf7a2e |+| 0x2104aabf7358f56 |+| 0x20e33c630ae9b1e |+|
  0x20c1ce06a2a9d86 |+| 0x20a05faa3a9968e |+| 0x207ef14dd2b8636 |+| 0x205d82f16b06c7e |+| 0x203c14950384966 |+| 0x201aa6389c31cee |+|
  0x1ff937dc350e716 |+| done
private theorem cost_5_1 : Band 4 18 5 1 :=
  0x6d1aa2034b1d9d0 |+| 0x6cf93213f330a6e |+| 0x8d946ba8fef566e |+| 0xae2fa53e0ae990e |+| 0xcecaded3170d24e |+| 0xef661868236022e |+|
  0x1100151fd2fe28ae |+| 0x1309c8b923c945ce |+| 0x15137c527497598e |+| 0x171d2febc56863ee |+| 0x1926e385163c64ee |+| 0x1b30971e67135c8e |+|
  0x1d3a4ab7b7ed4ace |+| 0x1f43fe5108ca2fae |+| done
private theorem cost_5_2 : Band 3 18 5 2 :=
  0xa7ab58d4b51e600 |+| 0xa789ea4ffeb502e |+| 0xa7687bcb48635ac |+| 0xe1325b26bed7a24 |+| 0x11afc3a823638fbc |+| 0x154c619ddae87674 |+|
  0x18e8ff93927c2e4c |+| 0x1c859d894a1eb744 |+| 0x20223b7f01d0115c |+| 0x23bed974b9903c94 |+| 0x275b776a715f38ec |+| 0x2af81560293d0664 |+|
  0x2e94b355e129a4fc |+| 0x3231514b992514b4 |+| 0x35cdef41512f558c |+| done
private theorem cost_6_0 : Band 6 12 6 0 :=
  0x20b1626e02a0abc |+| 0x208ffec57be11fc |+| 0x206e9b1cf550fdc |+| 0x204d37746ef045c |+| 0x202bd3cbe8bef7c |+| 0x200a702362bd13c |+| done
private theorem cost_6_1 : Band 5 12 6 1 :=
  0x99118c467eef76a |+| 0x98f024ff3c0654a |+| 0xc39e1062efda576 |+| 0xee4bfbc6a3ddc42 |+| 0x118f9e72a58109ae |+| 0x143a7d28e0c72dba |+|
  0x16e55bdf1c104866 |+| done
private theorem cost_6_2 : Band 4 12 6 2 :=
  0x10b08bedc79e4580 |+| 0x10ae758ffd87ecf0 |+| 0x10ac5f3233730fb0 |+| 0x15dbe8074486cb70 |+| 0x1b0b70dc55a95850 |+| 0x203af9b166dab650 |+|
  0x256a8286781ae570 |+| 0x2a9a0b5b8969e5b0 |+| done
private theorem cost_6_3 : Band 3 12 6 3 :=
  0x128534345f174cca |+| 0x12831ded3f192dca |+| 0x128107a61f1c8a1a |+| 0x127ef15eff2161ba |+| 0x1854af0087f344d2 |+| 0x1e2a6ca210ebae0a |+|
  0x24002a439a0a9d62 |+| 0x29d5e7e5235012da |+| 0x2faba586acbc0e72 |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 6) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 3877017918049834380 := by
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
