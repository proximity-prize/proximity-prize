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
    (hv : 48263 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

private theorem cutoff_0 : (gap A + 2) * Gq ⟨40, 0, 0⟩ < donorMargin := by
  refine excluded (n := 156) (v := 333464899586) (cofactor_zero 40) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨39, 1, 0⟩ < donorMargin := by
  refine excluded (n := 160) (v := 330176037958) (cofactor_index 39 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨37, 2, 0⟩ < donorMargin := by
  refine excluded (n := 168) (v := 334196847237) (cofactor_index 37 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨35, 3, 0⟩ < donorMargin := by
  refine excluded (n := 178) (v := 336950351741) (cofactor_index 35 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨33, 4, 0⟩ < donorMargin := by
  refine excluded (n := 189) (v := 337932213720) (cofactor_index 33 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨31, 5, 0⟩ < donorMargin := by
  refine excluded (n := 201) (v := 336496721390) (cofactor_index 31 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨29, 6, 0⟩ < donorMargin := by
  refine excluded (n := 215) (v := 331870207074) (cofactor_index 29 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨25, 7, 0⟩ < donorMargin := by
  refine excluded (n := 250) (v := 335660589875) (cofactor_index 25 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨20, 8, 0⟩ < donorMargin := by
  refine excluded (n := 244) (v := 334618609780) (cofactor_index 20 8 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_9 : (gap A + 2) * Gq ⟨12, 9, 0⟩ < donorMargin := by
  refine excluded (n := 217) (v := 337094310150) (cofactor_index 12 9 (by decide)) ?_ (by decide)
  decide +kernel

private theorem cutoff_10 : (gap A + 2) * Gq ⟨5, 10, 0⟩ < donorMargin := by
  refine excluded (n := 195) (v := 328805226750) (cofactor_index 5 10 (by decide)) ?_ (by decide)
  decide +kernel

private def cutoff : ℕ → ℕ
  | 0 => 40
  | 1 => 39
  | 2 => 37
  | 3 => 35
  | 4 => 33
  | 5 => 31
  | 6 => 29
  | 7 => 25
  | 8 => 20
  | _ => 12

private theorem reject {a : Jn}
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (dNb hp hB hJ (Nat.zero_le a.C))))

private theorem limits {b j c : ℕ}
    (capacity : 0 < b → donorMargin ≤ (gap A + 2) * Gq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 9 ∧ b < cutoff j := by
  have hj : j ≤ 9 := by
    by_contra! h
    exact reject (a := ⟨b, j, c⟩) capacity (by decide : 0 < 5)
      (show 5 ≤ b by omega) (show 10 ≤ j by omega) cutoff_10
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
  have hp : 0 < cutoff j := by interval_cases j <;> decide
  exact ⟨hj, Nat.lt_of_not_ge fun hb => reject (a := ⟨b, j, c⟩) capacity hp hb le_rfl hc⟩

def lowFee (s : Source) : ℕ := errors A * R₁ s + gap A * H s ^ 2
def regularFee (s : Source) : ℕ := errors A * (2 * R₂ s) + gap A * s.B
def commonFee (a : Jn) : ℕ :=
  lowFee (tariffShape a) + if a.C = 0 then 0 else regularFee (tariffShape a)

def offCommonFee (a : Jn) : ℕ :=
  errors A * properDegree a + gap A * componentCap a

private theorem exact_chart :
    chartCaps = ⟨41155510, 12451510, 5635947⟩ := by
  have ha : a₀ small = 41155510 := rfl
  have hd : D small = 12451510 := rfl
  have he : e small = 5635947 := by
    have hx : t * (small.C - 1) + k - 2 = 5635947 := rfl
    have hy : D small / 2 = 6225755 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 283796857951099992 := by decide +kernel

private def fee (r n : ℕ) := 82812 * r + 48261 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨41155510, 12451510, 5635947⟩) (componentCap a) + 283796857951099992

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82812 := rfl
  have hgap : gap A = 48261 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 12964198044211278168

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 12964198044211278168)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 40 0 0 :=
  0x9910291df40b72a |+| 0x98d5546048412a2 |+| 0x989a7fa29c8e724 |+| 0x985fabfffc6ab89 |+| 0x9824d85d5c76202 |+| 0x97ea04babcb0a8f |+| 0x97af31181d1a530 |+| 0x97745d757db31e5 |+| 0x973989d2de7b0ae |+| 0x96feb6303f7218b |+| 0x96c3e28da09847c |+| 0x96890eeb01ed981 |+| 0x964e3b48637209a |+| 0x961367a5c5259c7 |+| 0x95d894032708508 |+| 0x959dc060891a25d |+| 0x9562ecbdeb5b1c6 |+| 0x9528191b4dcb343 |+| 0x94ed4578b06a6d4 |+| 0x94b271d61338c79 |+| 0x94779e337636432 |+| 0x943cca90d962dff |+| 0x9401f6ee3cbe9e0 |+| 0x93c7234ba0497d5 |+| 0x938c4fa904037de |+| 0x93517c0667ec9fb |+| 0x9316a863cc04e2c |+| 0x92dbd4c1304c471 |+| 0x92a1011e94c2cca |+| 0x92662d7bf968737 |+| 0x922b59d95e3d3b8 |+| 0x91f08636c34124d |+| 0x91b5b29428742f6 |+| 0x917adef18dd65b3 |+| 0x91400b4ef367a84 |+| 0x910537ac5928169 |+| 0x90ca6409bf17a62 |+| 0x908f9067253656f |+| 0x9054bcc48b84290 |+| 0x9019e921f2011c5 |+| done
private theorem cost_1_0 : Band 1 39 1 0 :=
  0x97bec93cd8d35ee |+| 0x978402148a97c18 |+| 0x97493c0747eb225 |+| 0x970e75fa056da46 |+| 0x96d3afecc31f47b |+| 0x9698e9df81000c4 |+| 0x965e23d23f0ff21 |+| 0x96235dc4fd4ef92 |+| 0x95e897b7bbbd217 |+| 0x95add1aa7a5a6b0 |+| 0x95730b9d3926d5d |+| 0x9538458ff82261e |+| 0x94fd7f82b74d0f3 |+| 0x94c2b97576a6ddc |+| 0x9487f368362fcd9 |+| 0x944d2d5af5e7dea |+| 0x9412674db5cf10f |+| 0x93d7a14075e5648 |+| 0x939cdb33362ad95 |+| 0x93621525f69f6f6 |+| 0x93274f18b74326b |+| 0x92ec890b7815ff4 |+| 0x92b1c2fe3917f91 |+| 0x9276fcf0fa49142 |+| 0x923c36e3bba9507 |+| 0x920170d67d38ae0 |+| 0x91c6aac93ef72cd |+| 0x918be4bc00e4cce |+| 0x91511eaec3018e3 |+| 0x911658a1854d70c |+| 0x90db929447c8749 |+| 0x90a0cc870a7299a |+| 0x90660679cd4bdff |+| 0x902b406c9054478 |+| 0x8ff07a5f538bd05 |+| 0x8fb5b45216f27a6 |+| 0x8f7aee44da8845b |+| 0x8f4028379e4d324 |+| done
private theorem cost_2_0 : Band 2 37 2 0 :=
  0x966c3c4fab12de8 |+| 0x96318543aed661d |+| 0x95f6ce37b2c9066 |+| 0x95bc172bb6eacc3 |+| 0x9581601fbb3bb34 |+| 0x9546a913bfbbbb9 |+| 0x950bf207c46ae52 |+| 0x94d13afbc9492ff |+| 0x949683efce569c0 |+| 0x945bcce3d393295 |+| 0x942115d7d8fed7e |+| 0x93e65ecbde99a7b |+| 0x93aba7bfe46398c |+| 0x9370f0b3ea5cab1 |+| 0x933639a7f084dea |+| 0x92fb829bf6dc337 |+| 0x92c0cb8ffd62a98 |+| 0x92861484041840d |+| 0x924b5d780afcf96 |+| 0x9210a66c1210d33 |+| 0x91d5ef601953ce4 |+| 0x919b385420c5ea9 |+| 0x916081482867282 |+| 0x9125ca3c303786f |+| 0x90eb13303837070 |+| 0x90b05c244065a85 |+| 0x9075a51848c36ae |+| 0x903aee0c51504eb |+| 0x900037005a0c53c |+| 0x8fc57ff462f77a1 |+| 0x8f8ac8e86c11c1a |+| 0x8f5011dc755b2a7 |+| 0x8f155ad07ed3b48 |+| 0x8edaa3c4887b5fd |+| 0x8e9fecb892522c6 |+| done
private theorem cost_2_1 : Band 1 37 2 1 :=
  0x98bf991206a1a74 |+| 0x9884e256e7cf346 |+| 0x9b21fdb649cda10 |+| 0x9dbf1915abfb2ee |+| 0xa05c34750e57de0 |+| 0xa2f94fd470e3ae6 |+| 0xa5966b33d39ea00 |+| 0xa83386933688b2e |+| 0xaad0a1f299a1e70 |+| 0xad6dbd51fcea3c6 |+| 0xb00ad8b16061b30 |+| 0xb2a7f410c4084ae |+| 0xb5450f7027de040 |+| 0xb7e22acf8be2de6 |+| 0xba7f462ef016da0 |+| 0xbd1c618e5479f6e |+| 0xbfb97cedb90c350 |+| 0xc256984d1dcd946 |+| 0xc4f3b3ac82be150 |+| 0xc790cf0be7ddb6e |+| 0xca2dea6b4d2c7a0 |+| 0xcccb05cab2aa5e6 |+| 0xcf68212a1857640 |+| 0xd2053c897e338ae |+| 0xd4a257e8e43ed30 |+| 0xd73f73484a793c6 |+| 0xd9dc8ea7b0e2c70 |+| 0xdc79aa07177b72e |+| 0xdf16c5667e43400 |+| 0xe1b3e0c5e53a2e6 |+| 0xe450fc254c603e0 |+| 0xe6ee1784b3b56ee |+| 0xe98b32e41b39c10 |+| 0xec284e4382ed346 |+| 0xeec569a2eacfc90 |+| 0xf162850252e17ee |+| done
private theorem cost_3_0 : Band 3 35 3 0 :=
  0x951b23aa83403c9 |+| 0x94e07ad5a1dfce2 |+| 0x94a5d200c0ae80f |+| 0x946b292bdfac550 |+| 0x94308056fed94a5 |+| 0x93f5d7821e3560e |+| 0x93bb2ead3dc098b |+| 0x938085d85d7af1c |+| 0x9345dd037d646c1 |+| 0x930b342e9d7d07a |+| 0x92d08b59bdc4c47 |+| 0x9295e284de3ba28 |+| 0x925b39affee1a1d |+| 0x922090db1fb6c26 |+| 0x91e5e80640bb043 |+| 0x91ab3f3161ee674 |+| 0x9170965c8350eb9 |+| 0x9135ed87a4e2912 |+| 0x90fb44b2c6a357f |+| 0x90c09bdde893400 |+| 0x9085f3090ab2495 |+| 0x904b4a342d0073e |+| 0x9010a15f4f7dbfb |+| 0x8fd5f88a722a2cc |+| 0x8f9b4fb59505bb1 |+| 0x8f60a6e0b8106aa |+| 0x8f25fe0bdb4a3b7 |+| 0x8eeb5536feb32d8 |+| 0x8eb0ac62224b40d |+| 0x8e76038d4612756 |+| 0x8e3b5ab86a08cb3 |+| 0x8e00b1e38e2e424 |+| done
private theorem cost_3_1 : Band 2 35 3 1 :=
  0xa5a5a55e083ac14 |+| 0xa56afc3846f6f98 |+| 0xb1d3082a5c82c96 |+| 0xbe3b141c723dba8 |+| 0xcaa3200e8827cce |+| 0xd70b2c009e41008 |+| 0xe37337f2b489556 |+| 0xefdb43e4cb00cb8 |+| 0xfc434fd6e1a762e |+| 0x108ab5bc8f87d1b8 |+| 0x1151367bb0f81f56 |+| 0x1217b73ad26b5f08 |+| 0x12de37f9f3e190ce |+| 0x13a4b8b9155ab4a8 |+| 0x146b397836d6ca96 |+| 0x1531ba375855d298 |+| 0x15f83af679d7ccae |+| 0x16bebbb59b5cb8d8 |+| 0x17853c74bce49716 |+| 0x184bbd33de6f6768 |+| 0x19123df2fffd29ce |+| 0x19d8beb2218dde48 |+| 0x1a9f3f71432184d6 |+| 0x1b65c03064b81d78 |+| 0x1c2c40ef8651a82e |+| 0x1cf2c1aea7ee24f8 |+| 0x1db9426dc98d93d6 |+| 0x1e7fc32ceb2ff4c8 |+| 0x1f4643ec0cd547ce |+| 0x200cc4ab2e7d8ce8 |+| 0x20d3456a5028c416 |+| 0x2199c62971d6ed58 |+| 0x226046e8938808ae |+| done
private theorem cost_4_0 : Band 4 33 4 0 :=
  0x93c93436814d3ba |+| 0x938e9b04a3c1e37 |+| 0x935401d2c665ac8 |+| 0x931968a0e93896d |+| 0x92decf6f0c3aa26 |+| 0x92a4363d2f6bcf3 |+| 0x92699d0b52cc1d4 |+| 0x922f03d9765b8c9 |+| 0x91f46aa79a1a1d2 |+| 0x91b9d175be07cef |+| 0x917f3843e224a20 |+| 0x91449f120670965 |+| 0x910a05e02aebabe |+| 0x90cf6cae4f95e2b |+| 0x9094d37c746f3ac |+| 0x905a3a4a9977b41 |+| 0x901fa118beaf4ea |+| 0x8fe507e6e4160a7 |+| 0x8faa6eb509abe78 |+| 0x8f6fd5832f70e5d |+| 0x8f353c515565056 |+| 0x8efaa31f7b88463 |+| 0x8ec009eda1daa84 |+| 0x8e8570bbc85c2b9 |+| 0x8e4ad789ef0cd02 |+| 0x8e103e5815ec95f |+| 0x8dd5a5263cfb7d0 |+| 0x8d9b0bf46439855 |+| 0x8d6072c28ba6aee |+| done
private theorem cost_4_1 : Band 3 33 4 1 :=
  0xbcf723b6148da2c |+| 0xbcbc899199d18e2 |+| 0xd340658faf85874 |+| 0xe9c4418dc568a1a |+| 0x100481d8bdb7add4 |+| 0x116cbf989f1bc3a2 |+| 0x12d4fd588082cb84 |+| 0x143d3b1861ecc57a |+| 0x15a578d84359b184 |+| 0x170db69824c98fa2 |+| 0x1875f458063c5fd4 |+| 0x19de3217e7b2221a |+| 0x1b466fd7c92ad674 |+| 0x1caead97aaa67ce2 |+| 0x1e16eb578c251564 |+| 0x1f7f29176da69ffa |+| 0x20e766d74f2b1ca4 |+| 0x224fa49730b28b62 |+| 0x23b7e257123cec34 |+| 0x25202016f3ca3f1a |+| 0x26885dd6d55a8414 |+| 0x27f09b96b6edbb22 |+| 0x2958d9569883e444 |+| 0x2ac117167a1cff7a |+| 0x2c2954d65bb90cc4 |+| 0x2d9192963d580c22 |+| 0x2ef9d0561ef9fd94 |+| 0x30620e16009ee11a |+| 0x31ca4bd5e246b6b4 |+| 0x33328995c3f17e62 |+| done
private theorem cost_4_2 : Band 2 33 4 2 :=
  0xd00856cf638a784 |+| 0xcfcdbe16d1afdb0 |+| 0xcf93255e3fecce6 |+| 0xf083a0edc4ece58 |+| 0x111741c7d4ad8a2e |+| 0x13264980cd1b0068 |+| 0x15355139c5973106 |+| 0x174458f2be221c08 |+| 0x195360abb6bbc16e |+| 0x1b626864af642138 |+| 0x1d71701da81b3b66 |+| 0x1f8077d6a0e10ff8 |+| 0x218f7f8f99b59eee |+| 0x239e87489298e848 |+| 0x25ad8f018b8aec06 |+| 0x27bc96ba848baa28 |+| 0x29cb9e737d9b22ae |+| 0x2bdaa62c76b95598 |+| 0x2de9ade56fe642e6 |+| 0x2ff8b59e6921ea98 |+| 0x3207bd57626c4cae |+| 0x3416c5105bc56928 |+| 0x3625ccc9552d4006 |+| 0x3834d4824ea3d148 |+| 0x3a43dc3b48291cee |+| 0x3c52e3f441bd22f8 |+| 0x3e61ebad3b5fe366 |+| 0x4070f36635115e38 |+| 0x427ffb1f2ed1936e |+| 0x448f02d828a08308 |+| 0x469e0a91227e2d06 |+| done
private theorem cost_5_0 : Band 5 31 5 0 :=
  0x927862cd4cc00b7 |+| 0x923dd7d28a10c18 |+| 0x92034cd7c79098d |+| 0x91c8c1dd053f916 |+| 0x918e36e2431dab3 |+| 0x9153abe7812ae64 |+| 0x911920ecbf67429 |+| 0x90de95f1fdd2c02 |+| 0x90a40af73c6d5ef |+| 0x90697ffc7b371f0 |+| 0x902ef501ba30005 |+| 0x8ff46a06f95802e |+| 0x8fb9df0c38af26b |+| 0x8f7f541178356bc |+| 0x8f44c916b7ead21 |+| 0x8f0a3e1bf7cf59a |+| 0x8ecfb32137e3027 |+| 0x8e9528267825cc8 |+| 0x8e5a9d2bb897b7d |+| 0x8e201230f938c46 |+| 0x8de587363a08f23 |+| 0x8daafc3b7b08414 |+| 0x8d707140bc36b19 |+| 0x8d35e645fd94432 |+| 0x8cfb5b4b3f20f5f |+| 0x8cc0d05080dcca0 |+| done
private theorem cost_5_1 : Band 4 31 5 1 :=
  0xde65d61d65b4128 |+| 0xde2b498e4886a90 |+| 0xfecaf42c7569c36 |+| 0x11f6a9ecaa27bff0 |+| 0x1400a4968cfbd5be |+| 0x160a9f406fd2dda0 |+| 0x181499ea52acd796 |+| 0x1a1e94943589c3a0 |+| 0x1c288f3e1869a1be |+| 0x1e3289e7fb4c71f0 |+| 0x203c8491de323436 |+| 0x22467f3bc11ae890 |+| 0x245079e5a4068efe |+| 0x265a748f86f52780 |+| 0x28646f3969e6b216 |+| 0x2a6e69e34cdb2ec0 |+| 0x2c78648d2fd29d7e |+| 0x2e825f3712ccfe50 |+| 0x308c59e0f5ca5136 |+| 0x3296548ad8ca9630 |+| 0x34a04f34bbcdcd3e |+| 0x36aa49de9ed3f660 |+| 0x38b4448881dd1196 |+| 0x3abe3f3264e91ee0 |+| 0x3cc839dc47f81e3e |+| 0x3ed234862b0a0fb0 |+| 0x40dc2f300e1ef336 |+| done
private theorem cost_5_2 : Band 3 31 5 2 :=
  0x119446a1311ab8f2 |+| 0x11909deefdd5f9d0 |+| 0x118cf53cca92b3b8 |+| 0x152b45feaa293dbe |+| 0x18c996c089ce8228 |+| 0x1c67e782698280f6 |+| 0x2006384449453a28 |+| 0x23a489062916adbe |+| 0x2742d9c808f6dbb8 |+| 0x2ae12a89e8e5c416 |+| 0x2e7f7b4bc8e366d8 |+| 0x321dcc0da8efc3fe |+| 0x35bc1ccf890adb88 |+| 0x395a6d916934ad76 |+| 0x3cf8be53496d39c8 |+| 0x40970f1529b4807e |+| 0x44355fd70a0a8198 |+| 0x47d3b098ea6f3d16 |+| 0x4b72015acae2b2f8 |+| 0x4f10521cab64e33e |+| 0x52aea2de8bf5cde8 |+| 0x564cf3a06c9572f6 |+| 0x59eb44624d43d268 |+| 0x5d8995242e00ec3e |+| 0x6127e5e60eccc078 |+| 0x64c636a7efa74f16 |+| 0x68648769d0909818 |+| 0x6c02d82bb1889b7e |+| done
private theorem cost_6_0 : Band 6 29 6 0 :=
  0x9109a4ccd707318 |+| 0x90cf2ae1012605d |+| 0x9094b0f52b73fb6 |+| 0x905a370955f1123 |+| 0x901fbd1d809d4a4 |+| 0x8fe54331ab78a39 |+| 0x8faac945d6831e2 |+| 0x8f704f5a01bcb9f |+| 0x8f35d56e2d25770 |+| 0x8efb5b8258bd555 |+| 0x8ec0e196848454e |+| 0x8e8667aab07a75b |+| 0x8e4bedbedc9fb7c |+| 0x8e1173d308f41b1 |+| 0x8dd6f9e735779fa |+| 0x8d9c7ffb622a457 |+| 0x8d62060f8f0c0c8 |+| 0x8d278c23bc1cf4d |+| 0x8ced1237e95cfe6 |+| 0x8cb2984c16cc293 |+| 0x8c781e60446a754 |+| 0x8c3da4747237e29 |+| 0x8c032a88a034712 |+| done
private theorem cost_6_1 : Band 5 29 6 1 :=
  0x109ef721ed90d364 |+| 0x109b4f49102677fe |+| 0x134706f3b2f72c38 |+| 0x15f2be9e55cad286 |+| 0x189e7648f8a16ae8 |+| 0x1b4a2df39b7af55e |+| 0x1df5e59e3e5771e8 |+| 0x20a19d48e136e086 |+| 0x234d54f384194138 |+| 0x25f90c9e26fe93fe |+| 0x28a4c448c9e6d8d8 |+| 0x2b507bf36cd20fc6 |+| 0x2dfc339e0fc038c8 |+| 0x30a7eb48b2b153de |+| 0x3353a2f355a56108 |+| 0x35ff5a9df89c6046 |+| 0x38ab12489b965198 |+| 0x3b56c9f33e9334fe |+| 0x3e02819de1930a78 |+| 0x40ae39488495d206 |+| 0x4359f0f3279b8ba8 |+| 0x4605a89dcaa4375e |+| 0x48b160486dafd528 |+| 0x4b5d17f310be6506 |+| done
private theorem cost_6_2 : Band 4 29 6 2 :=
  0x17c666d6bef03518 |+| 0x17c2bf14a013f128 |+| 0x17bf175281392642 |+| 0x1cf1bf14dcdfe53c |+| 0x222466d738955e9a |+| 0x27570e999459925c |+| 0x2c89b65bf02c8082 |+| 0x31bc5e1e4c0e290c |+| 0x36ef05e0a7fe8bfa |+| 0x3c21ada303fda94c |+| 0x41545565600b8102 |+| 0x4686fd27bc28131c |+| 0x4bb9a4ea18535f9a |+| 0x50ec4cac748d667c |+| 0x561ef46ed0d627c2 |+| 0x5b519c312d2da36c |+| 0x608443f38993d97a |+| 0x65b6ebb5e608c9ec |+| 0x6ae99378428c74c2 |+| 0x701c3b3a9f1ed9fc |+| 0x754ee2fcfbbff99a |+| 0x7a818abf586fd39c |+| 0x7fb43281b52e6802 |+| 0x84e6da4411fbb6cc |+| 0x8a1982066ed7bffa |+| done
private theorem cost_6_3 : Band 3 29 6 3 :=
  0x199e449e1b83900f |+| 0x199a9cf2bb356395 |+| 0x1996f5475ae8b025 |+| 0x19934d9bfa9d75bf |+| 0x1f6cc035d1a830df |+| 0x254632cfa8d93703 |+| 0x2b1fa5698030882b |+| 0x30f9180357ae2457 |+| 0x36d28a9d2f520b87 |+| 0x3cabfd37071c3dbb |+| 0x42856fd0df0cbaf3 |+| 0x485ee26ab723832f |+| 0x4e3855048f60966f |+| 0x5411c79e67c3f4b3 |+| 0x59eb3a38404d9dfb |+| 0x5fc4acd218fd9247 |+| 0x659e1f6bf1d3d197 |+| 0x6b779205cad05beb |+| 0x7151049fa3f33143 |+| 0x772a77397d3c519f |+| 0x7d03e9d356abbcff |+| 0x82dd5c6d30417363 |+| 0x88b6cf0709fd74cb |+| 0x8e9041a0e3dfc137 |+| 0x9469b43abde858a7 |+| 0x9a4326d498173b1b |+| done
private theorem cost_7_0 : Band 7 25 7 0 :=
  0x8fb9456d534cc85 |+| 0x8f7ed9b89847aae |+| 0x8f446e03dd71aeb |+| 0x8f0a024f22cad3c |+| 0x8ecf969a68531a1 |+| 0x8e952ae5ae0a81a |+| 0x8e5abf30f3f10a7 |+| 0x8e20537c3a06b48 |+| 0x8de5e7c7804b7fd |+| 0x8dab7c12c6bf6c6 |+| 0x8d71105e0d627a3 |+| 0x8d36a4a95434a94 |+| 0x8cfc38f49b35f99 |+| 0x8cc1cd3fe2666b2 |+| 0x8c87618b29c5fdf |+| 0x8c4cf5d67154b20 |+| 0x8c128a21b912875 |+| 0x8bd81e6d00ff7de |+| done
private theorem cost_7_1 : Band 6 25 7 1 :=
  0x13f95ec94161f3dc |+| 0x13f5b7c9b9d08328 |+| 0x17432c5e5e142976 |+| 0x1a90a0f3025ac1d8 |+| 0x1dde1587a6a44c4e |+| 0x212b8a1c4af0c8d8 |+| 0x2478feb0ef403776 |+| 0x27c6734593929828 |+| 0x2b13e7da37e7eaee |+| 0x2e615c6edc402fc8 |+| 0x31aed103809b66b6 |+| 0x34fc459824f98fb8 |+| 0x3849ba2cc95aaace |+| 0x3b972ec16dbeb7f8 |+| 0x3ee4a3561225b736 |+| 0x423217eab68fa888 |+| 0x457f8c7f5afc8bee |+| 0x48cd0113ff6c6168 |+| 0x4c1a75a8a3df28f6 |+| done
private theorem cost_7_2 : Band 5 25 7 2 :=
  0x1f8cf44cfd209c82 |+| 0x1f894d64341d4344 |+| 0x1f85a67b6b1b6310 |+| 0x264ca5278442c67e |+| 0x2d13a3d39d78e450 |+| 0x33daa27fb6bdbc86 |+| 0x3aa1a12bd0114f20 |+| 0x41689fd7e9739c1e |+| 0x482f9e8402e4a380 |+| 0x4ef69d301c646546 |+| 0x55bd9bdc35f2e170 |+| 0x5c849a884f9017fe |+| 0x634b9934693c08f0 |+| 0x6a1297e082f6b446 |+| 0x70d9968c9cc01a00 |+| 0x77a09538b6983a1e |+| 0x7e6793e4d07f14a0 |+| 0x852e9290ea74a986 |+| 0x8bf5913d0478f8d0 |+| 0x92bc8fe91e8c027e |+| done
private theorem cost_7_3 : Band 4 25 7 3 :=
  0x24cf35cb42c3da09 |+| 0x24cb8ef9384e9841 |+| 0x24c7e8272ddacf83 |+| 0x24c4415523687fcf |+| 0x2d1f97487c6e2773 |+| 0x357aed3bd59a1a1b |+| 0x3dd6432f2eec57c7 |+| 0x463199228864e077 |+| 0x4e8cef15e203b42b |+| 0x56e845093bc8d2e3 |+| 0x5f439afc95b43c9f |+| 0x679ef0efefc5f15f |+| 0x6ffa46e349fdf123 |+| 0x78559cd6a45c3beb |+| 0x80b0f2c9fee0d1b7 |+| 0x890c48bd598bb287 |+| 0x91679eb0b45cde5b |+| 0x99c2f4a40f545533 |+| 0xa21e4a976a72170f |+| 0xaa79a08ac5b623ef |+| 0xb2d4f67e21207bd3 |+| done
private theorem cost_8_0 : Band 8 20 8 0 :=
  0x8e4afc4e6058c56 |+| 0x8e10a1a89221c63 |+| 0x8dd64702c419e84 |+| 0x8d9bec5cf6412b9 |+| 0x8d6191b72897902 |+| 0x8d2737115b1d15f |+| 0x8cecdc6b8dd1bd0 |+| 0x8cb281c5c0b5855 |+| 0x8c78271ff3c86ee |+| 0x8c3dcc7a270a79b |+| 0x8c0371d45a7ba5c |+| 0x8bc9172e8e1bf31 |+| done
private theorem cost_8_1 : Band 7 20 8 1 :=
  0x17f3a3adb0e58ae8 |+| 0x17effdb4fc4c25e6 |+| 0x1bdf2f611f21df48 |+| 0x1fce610d41fa8abe |+| 0x23bd92b964d62848 |+| 0x27acc46587b4b7e6 |+| 0x2b9bf611aa963998 |+| 0x2f8b27bdcd7aad5e |+| 0x337a5969f0621338 |+| 0x37698b16134c6b26 |+| 0x3b58bcc23639b528 |+| 0x3f47ee6e5929f13e |+| 0x4337201a7c1d1f68 |+| done
private theorem cost_8_2 : Band 6 20 8 2 :=
  0x28e7ca5c9981e18c |+| 0x28e42463e4e70380 |+| 0x28e07e6b304d9e7e |+| 0x313bd417c58536e0 |+| 0x399729c45acb89a6 |+| 0x41f27f70f02096d0 |+| 0x4a4dd51d85845e5e |+| 0x52a92aca1af6e050 |+| 0x5b048076b0781ca6 |+| 0x635fd62346081360 |+| 0x6bbb2bcfdba6c47e |+| 0x7416817c71543000 |+| 0x7c71d729071055e6 |+| 0x84cd2cd59cdb3630 |+| done
private theorem cost_8_3 : Band 5 20 8 3 :=
  0x32962e2b2de60e8b |+| 0x3292884937d947f5 |+| 0x328ee26741cdfa69 |+| 0x328b3c854bc425e7 |+| 0x3d6d83c9bb8e666f |+| 0x484fcb0e2b7ef1fb |+| 0x533212529b95c88b |+| 0x5e1459970bd2ea1f |+| 0x68f6a0db7c3656b7 |+| 0x73d8e81fecc00e53 |+| 0x7ebb2f645d7010f3 |+| 0x899d76a8ce465e97 |+| 0x947fbded3f42f73f |+| 0x9f620531b065daeb |+| 0xaa444c7621af099b |+| done
private theorem cost_8_4 : Band 4 20 8 4 :=
  0x3514d93f4bb0ac3a |+| 0x351133741431fd1a |+| 0x350d8da8dcb4c704 |+| 0x3509e7dda53909f8 |+| 0x350642126dbec5f6 |+| 0x408f5549646c6798 |+| 0x4c1868805b63ad2e |+| 0x57a17bb752a496b8 |+| 0x632a8eee4a2f2436 |+| 0x6eb3a225420355a8 |+| 0x7a3cb55c3a212b0e |+| 0x85c5c8933288a468 |+| 0x914edbca2b39c1b6 |+| 0x9cd7ef01243482f8 |+| 0xa86102381d78e82e |+| 0xb3ea156f1706f158 |+| done

private theorem cost_9_0 : Band 9 12 9 0 :=
  0x8cfb0ef88d71233 |+| 0x8cc0c289da16324 |+| 0x8c86761b26ea629 |+| done
private theorem cost_9_1 : Band 8 12 9 1 :=
  0x1c918a82bf4e3a30 |+| 0x1c8de563608dbfe0 |+| 0x211ed3f984d66b56 |+| 0x25afc28fa92208e0 |+| done
private theorem cost_9_2 : Band 7 12 9 2 :=
  0x33d708532e8c6732 |+| 0x33d36333cfca73d8 |+| 0x33cfbe147109f988 |+| 0x3dbf6aaac3c2365e |+| 0x47af174116892d98 |+| done
private theorem cost_9_3 : Band 6 12 9 3 :=
  0x42e42e1c64179241 |+| 0x42e08913c3e3b65d |+| 0x42dce40b23b15383 |+| 0x42d93f02838069b3 |+| 0x504277814b7fb29f |+| 0x5dabb00013a5468f |+| done
private theorem cost_9_4 : Band 5 12 9 4 :=
  0x49bacb509efe3054 |+| 0x49b7265ebd586be6 |+| 0x49b3816cdbb42082 |+| 0x49afdc7afa114e28 |+| 0x49ac3789186ff4d8 |+| 0x58a9c8bb0a73987e |+| 0x67a759ecfcc0e018 |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 9) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 12964198044211278168 := by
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
