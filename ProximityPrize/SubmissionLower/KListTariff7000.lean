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
    (hv : 48340 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

private theorem cutoff_0 : (gap A + 2) * Gq ⟨36, 0, 0⟩ < donorMargin := by
  refine excluded (n := 173) (v := 370797483024) (cofactor_zero 36) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨35, 1, 0⟩ < donorMargin := by
  refine excluded (n := 178) (v := 366679523494) (cofactor_index 35 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨33, 2, 0⟩ < donorMargin := by
  refine excluded (n := 189) (v := 371395079946) (cofactor_index 33 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨31, 3, 0⟩ < donorMargin := by
  refine excluded (n := 201) (v := 374249877922) (cofactor_index 31 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨29, 4, 0⟩ < donorMargin := by
  refine excluded (n := 215) (v := 374427020341) (cofactor_index 29 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨27, 5, 0⟩ < donorMargin := by
  refine excluded (n := 231) (v := 370873567838) (cofactor_index 27 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨24, 6, 0⟩ < donorMargin := by
  refine excluded (n := 260) (v := 370509739293) (cofactor_index 24 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨19, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 373351165390) (cofactor_index 19 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨12, 8, 0⟩ < donorMargin := by
  refine excluded (n := 244) (v := 373128407540) (cofactor_index 12 8 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_9 : (gap A + 2) * Gq ⟨5, 9, 0⟩ < donorMargin := by
  refine excluded (n := 217) (v := 363718271920) (cofactor_index 5 9 (by decide)) ?_ (by decide)
  decide +kernel

private def cutoff : ℕ → ℕ
  | 0 => 36
  | 1 => 35
  | 2 => 33
  | 3 => 31
  | 4 => 29
  | 5 => 27
  | 6 => 24
  | 7 => 19
  | _ => 12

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
    chartCaps = ⟨36961318, 10878688, 4849536⟩ := by
  have ha : a₀ small = 36961318 := rfl
  have hd : D small = 10878688 := rfl
  have he : e small = 4849536 := by
    have hx : t * (small.C - 1) + k - 2 = 4849536 := rfl
    have hy : D small / 2 = 5439344 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 167996775846575617 := by decide +kernel

private def fee (r n : ℕ) := 82735 * r + 48338 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨36961318, 10878688, 4849536⟩) (componentCap a) + 167996775846575617

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82735 := rfl
  have hgap : gap A = 48338 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 9067096672037711870

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 9067096672037711870)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 36 0 0 :=
  0x6ba4c10d883934d |+| 0x6b718ec9228e61d |+| 0x6b3e5c84bcfb291 |+| 0x6b0b2b5b1f975d3 |+| 0x6ad7fa318262c5d |+| 0x6aa4c907e55d62f |+| 0x6a7197de4887349 |+| 0x6a3e66b4abe03ab |+| 0x6a0b358b0f68755 |+| 0x69d80461731fe47 |+| 0x69a4d337d706881 |+| 0x6971a20e3b1c603 |+| 0x693e70e49f616cd |+| 0x690b3fbb03d5adf |+| 0x68d80e916879239 |+| 0x68a4dd67cd4bcdb |+| 0x6871ac3e324dac5 |+| 0x683e7b14977ebf7 |+| 0x680b49eafcdf071 |+| 0x67d818c1626e833 |+| 0x67a4e797c82d33d |+| 0x6771b66e2e1b18f |+| 0x673e85449438329 |+| 0x670b541afa8480b |+| 0x66d822f16100035 |+| 0x66a4f1c7c7aaba7 |+| 0x6671c09e2e84a61 |+| 0x663e8f74958dc63 |+| 0x660b5e4afcc61ad |+| 0x65d82d21642da3f |+| 0x65a4fbf7cbc4619 |+| 0x6571cace338a53b |+| 0x653e99a49b7f7a5 |+| 0x650b687b03a3d57 |+| 0x64d837516bf7651 |+| 0x64a50627d47a293 |+| done
private theorem cost_1_0 : Band 1 35 1 0 :=
  0x6a7c40e552f6841 |+| 0x6a491a4e4bf05b5 |+| 0x6a15f4d20d199f7 |+| 0x69e2cf55ce72181 |+| 0x69afa9d98ff9c53 |+| 0x697c845d51b0a6d |+| 0x69495ee11396bcf |+| 0x69163964d5ac079 |+| 0x68e313e897f086b |+| 0x68afee6c5a643a5 |+| 0x687cc8f01d07227 |+| 0x6849a373dfd93f1 |+| 0x68167df7a2da903 |+| 0x67e3587b660b15d |+| 0x67b032ff296acff |+| 0x677d0d82ecf9be9 |+| 0x6749e806b0b7e1b |+| 0x6716c28a74a5395 |+| 0x66e39d0e38c1c57 |+| 0x66b07791fd0d861 |+| 0x667d5215c1887b3 |+| 0x664a2c998632a4d |+| 0x6617071d4b0c02f |+| 0x65e3e1a11014959 |+| 0x65b0bc24d54c5cb |+| 0x657d96a89ab3585 |+| 0x654a712c6049887 |+| 0x65174bb0260eed1 |+| 0x64e42633ec03863 |+| 0x64b100b7b22753d |+| 0x647ddb3b787a55f |+| 0x644ab5bf3efc8c9 |+| 0x6417904305adf7b |+| 0x63e46ac6cc8e975 |+| done
private theorem cost_2_0 : Band 2 33 2 0 :=
  0x6952b0d953fffab |+| 0x691f9876060ff0d |+| 0x68ec8012b84f1b7 |+| 0x68b967af6abd7a9 |+| 0x68864f4c1d5b0e3 |+| 0x685336e8d027d65 |+| 0x68201e858323d2f |+| 0x67ed0622364f041 |+| 0x67b9edbee9a969b |+| 0x6786d55b9d3303d |+| 0x6753bcf850ebd27 |+| 0x6720a49504d3d59 |+| 0x66ed8c31b8eb0d3 |+| 0x66ba73ce6d31795 |+| 0x66875b6b21a719f |+| 0x66544307d64bef1 |+| 0x66212aa48b1ff8b |+| 0x65ee1241402336d |+| 0x65baf9ddf555a97 |+| 0x6587e17aaab7509 |+| 0x6554c91760482c3 |+| 0x6521b0b416083c5 |+| 0x64ee9850cbf780f |+| 0x64bb7fed8215fa1 |+| 0x6488678a3863a7b |+| 0x64554f26eee089d |+| 0x642236c3a58ca07 |+| 0x63ef1e605c67eb9 |+| 0x63bc05fd13726b3 |+| 0x6388ed99caac1f5 |+| 0x6355d536821507f |+| done
private theorem cost_2_1 : Band 1 33 2 1 :=
  0x6b9df34fec7f96b |+| 0x6b6adb3d68b9c1f |+| 0x6e0ee8069024b97 |+| 0x70b2f4cfb7bee57 |+| 0x73570198df8845f |+| 0x75fb0e620780daf |+| 0x789f1b2b2fa8a47 |+| 0x7b4327f457ffa27 |+| 0x7de734bd8085d4f |+| 0x808b4186a93b3bf |+| 0x832f4e4fd21fd77 |+| 0x85d35b18fb33a77 |+| 0x887767e22476abf |+| 0x8b1b74ab4de8e4f |+| 0x8dbf8174778a527 |+| 0x90638e3da15af47 |+| 0x93079b06cb5acaf |+| 0x95aba7cff589d5f |+| 0x984fb4991fe8157 |+| 0x9af3c1624a75897 |+| 0x9d97ce2b753231f |+| 0xa03bdaf4a01e0ef |+| 0xa2dfe7bdcb39207 |+| 0xa583f486f683667 |+| 0xa828015021fce0f |+| 0xaacc0e194da58ff |+| 0xad701ae2797d737 |+| 0xb01427aba5848b7 |+| 0xb2b83474d1bad7f |+| 0xb55c413dfe2058f |+| 0xb8004e072ab50e7 |+| 0xbaa45ad05778f87 |+| done
private theorem cost_3_0 : Band 3 31 3 0 :=
  0x682a6ff8456f1fe |+| 0x67f763e3ecf15d2 |+| 0x67c457cf94a2cee |+| 0x67914bbb3c83752 |+| 0x675e3fa6e4934fe |+| 0x672b33928cd25f2 |+| 0x66f8277e3540a2e |+| 0x66c51b69ddde1b2 |+| 0x66920f5586aac7e |+| 0x665f03412fa6a92 |+| 0x662bf72cd8d1bee |+| 0x65f8eb18822c092 |+| 0x65c5df042bb587e |+| 0x6592d2efd56e3b2 |+| 0x655fc6db7f5622e |+| 0x652cbac7296d3f2 |+| 0x64f9aeb2d3b38fe |+| 0x64c6a29e7e29152 |+| 0x6493968a28cdcee |+| 0x64608a75d3a1bd2 |+| 0x642d7e617ea4dfe |+| 0x63fa724d29d7372 |+| 0x63c76638d538c2e |+| 0x63945a2480c9832 |+| 0x63614e102c8977e |+| 0x632e41fbd878a12 |+| 0x62fb35e78496fee |+| 0x62c829d330e4912 |+| done
private theorem cost_3_1 : Band 2 31 3 1 :=
  0x78a972edd19cbac |+| 0x78766688ac7b904 |+| 0x84e30d43ad44802 |+| 0x914fb3feae3ca48 |+| 0x9dbc5ab9af63fd6 |+| 0xaa290174b0ba8ac |+| 0xb695a82fb2404ca |+| 0xc3024eeab3f5430 |+| 0xcf6ef5a5b5d96de |+| 0xdbdb9c60b7eccd4 |+| 0xe848431bba2f612 |+| 0xf4b4e9d6bca1298 |+| 0x101219091bf42266 |+| 0x10d8e374cc21257c |+| 0x119fade07c511bda |+| 0x1266784c2c840580 |+| 0x132d42b7dcb9e26e |+| 0x13f40d238cf2b2a4 |+| 0x14bad78f3d2e7622 |+| 0x1581a1faed6d2ce8 |+| 0x16486c669daed6f6 |+| 0x170f36d24df3744c |+| 0x17d6013dfe3b04ea |+| 0x189ccba9ae8588d0 |+| 0x196396155ed2fffe |+| 0x1a2a60810f236a74 |+| 0x1af12aecbf76c832 |+| 0x1bb7f5586fcd1938 |+| 0x1c7ebfc420265d86 |+| done
private theorem cost_4_0 : Band 4 29 4 0 :=
  0x67016d277b52989 |+| 0x66ce6ecdaaa0bef |+| 0x669b7073da1e19d |+| 0x6668721a09caa93 |+| 0x663573c039a66d1 |+| 0x6602756669b1657 |+| 0x65cf770c99eb925 |+| 0x659c78b2ca54f3b |+| 0x65697a58faed899 |+| 0x65367bff2bb553f |+| 0x65037da55cac52d |+| 0x64d07f4b8dd2863 |+| 0x649d80f1bf27ee1 |+| 0x646a8297f0ac8a7 |+| 0x6437843e22605b5 |+| 0x640485e4544360b |+| 0x63d1878a86559a9 |+| 0x639e8930b89708f |+| 0x636b8ad6eb07abd |+| 0x63388c7d1da7833 |+| 0x63058e2350768f1 |+| 0x62d28fc98374cf7 |+| 0x629f916fb6a2445 |+| 0x626c9315e9feedb |+| 0x623994bc1d8acb9 |+| done
private theorem cost_4_1 : Band 3 29 4 1 :=
  0x901e0687a282835 |+| 0x8feb073b6e5fa51 |+| 0xa67114217841c6d |+| 0xbcf7210782531d1 |+| 0xd37d2ded8c93a7d |+| 0xea033ad39703671 |+| 0x1008947b9a1a25ad |+| 0x1170f549fac70831 |+| 0x12d956185b76ddfd |+| 0x1441b6e6bc29a711 |+| 0x15aa17b51cdf636d |+| 0x171278837d981311 |+| 0x187ad951de53b5fd |+| 0x19e33a203f124c31 |+| 0x1b4b9aee9fd3d5ad |+| 0x1cb3fbbd00985271 |+| 0x1e1c5c8b615fc27d |+| 0x1f84bd59c22a25d1 |+| 0x20ed1e2822f77c6d |+| 0x22557ef683c7c651 |+| 0x23bddfc4e49b037d |+| 0x25264093457133f1 |+| 0x268ea161a64a57ad |+| 0x27f7023007266eb1 |+| 0x295f62fe680578fd |+| 0x2ac7c3ccc8e77691 |+| done
private theorem cost_4_2 : Band 2 29 4 2 :=
  0xa32326f2dbb825d |+| 0xa2f0291239d74f5 |+| 0xa2bd2b31980e131 |+| 0xc3ad5c708c97229 |+| 0xe49d8daf820c389 |+| 0x1058dbeee786d551 |+| 0x1267df02d6fba781 |+| 0x1476e216c67f3a19 |+| 0x1685e52ab6118d19 |+| 0x1894e83ea5b2a081 |+| 0x1aa3eb5295627451 |+| 0x1cb2ee6685210889 |+| 0x1ec1f17a74ee5d29 |+| 0x20d0f48e64ca7231 |+| 0x22dff7a254b547a1 |+| 0x24eefab644aedd79 |+| 0x26fdfdca34b733b9 |+| 0x290d00de24ce4a61 |+| 0x2b1c03f214f42171 |+| 0x2d2b07060528b8e9 |+| 0x2f3a0a19f56c10c9 |+| 0x31490d2de5be2911 |+| 0x33581041d61f01c1 |+| 0x35671355c68e9ad9 |+| 0x37761669b70cf459 |+| 0x3985197da79a0e41 |+| 0x3b941c919835e891 |+| done
private theorem cost_5_0 : Band 5 27 5 0 :=
  0x65d96b8d935393a |+| 0x65a67982b814012 |+| 0x65738777dd03a32 |+| 0x6540956d022279a |+| 0x650da362277084a |+| 0x64dab1574cedc42 |+| 0x64a7bf4c729a382 |+| 0x6474cd419875e0a |+| 0x6441db36be80bda |+| 0x640ee92be4bacf2 |+| 0x63dbf7210b24152 |+| 0x63a9051631bc8fa |+| 0x6376130b58843ea |+| 0x634321007f7b222 |+| 0x63102ef5a6a13a2 |+| 0x62dd3ceacdf686a |+| 0x62aa4adff57b07a |+| 0x627758d51d2ebd2 |+| 0x624466ca4511a72 |+| 0x621174bf6d23c5a |+| 0x61de82b4956518a |+| 0x61ab90a9bdd5a02 |+| done
private theorem cost_5_1 : Band 4 27 5 1 :=
  0xb1ad411b4e2da64 |+| 0xb17a4d7c78af724 |+| 0xd219bf21f95123e |+| 0xf2b930c77a220a0 |+| 0x11358a26cfb2224a |+| 0x133f814127c5173c |+| 0x1549785b7fdaff76 |+| 0x17536f75d7f3daf8 |+| 0x195d6690300fa9c2 |+| 0x1b675daa882e6bd4 |+| 0x1d7154c4e050212e |+| 0x1f7b4bdf3874c9d0 |+| 0x218542f9909c65ba |+| 0x238f3a13e8c6f4ec |+| 0x2599312e40f47766 |+| 0x27a328489924ed28 |+| 0x29ad1f62f1585632 |+| 0x2bb7167d498eb284 |+| 0x2dc10d97a1c8021e |+| 0x2fcb04b1fa044500 |+| 0x31d4fbcc52437b2a |+| 0x33def2e6aa85a49c |+| 0x35e8ea0102cac156 |+| done
private theorem cost_5_2 : Band 3 27 5 2 :=
  0xec7646c4754f5fa |+| 0xec4354913213336 |+| 0xec10625deeeea16 |+| 0x125ef3195eba78f8 |+| 0x15fce00cde94c842 |+| 0x199acd005e7dd7f4 |+| 0x1d38b9f3de75a80e |+| 0x20d6a6e75e7c3890 |+| 0x247493dade91897a |+| 0x281280ce5eb59acc |+| 0x2bb06dc1dee86c86 |+| 0x2f4e5ab55f29fea8 |+| 0x32ec47a8df7a5132 |+| 0x368a349c5fd96424 |+| 0x3a28218fe047377e |+| 0x3dc60e8360c3cb40 |+| 0x4163fb76e14f1f6a |+| 0x4501e86a61e933fc |+| 0x489fd55de29208f6 |+| 0x4c3dc25163499e58 |+| 0x4fdbaf44e40ff422 |+| 0x53799c3864e50a54 |+| 0x5717892be5c8e0ee |+| 0x5ab5761f66bb77f0 |+| done
private theorem cost_6_0 : Band 6 24 6 0 :=
  0x6493950d8efc81d |+| 0x6460b228cde27a7 |+| 0x642dcf440cf7a79 |+| 0x63faec5f4c3c093 |+| 0x63c8097a8baf9f5 |+| 0x63952695cb5269f |+| 0x636243b10b24691 |+| 0x632f60cc4b259cb |+| 0x62fc7de78b5604d |+| 0x62c99b02cbb5a17 |+| 0x6296b81e0c44729 |+| 0x6263d5394d02783 |+| 0x6230f2548defb25 |+| 0x61fe0f6fcf0c20f |+| 0x61cb2c8b1057c41 |+| 0x619849a651d29bb |+| 0x616566c1937ca7d |+| 0x613283dcd555e87 |+| done
private theorem cost_6_1 : Band 5 24 6 1 :=
  0xdd55122fbf9a657 |+| 0xdd222ba9db1a7db |+| 0x107db037a64d5613 |+| 0x13293db4aeebf793 |+| 0x15d4cb31b78d8c5b |+| 0x188058aec032146b |+| 0x1b2be62bc8d98fc3 |+| 0x1dd773a8d183fe63 |+| 0x20830125da31604b |+| 0x232e8ea2e2e1b57b |+| 0x25da1c1feb94fdf3 |+| 0x2885a99cf44b39b3 |+| 0x2b313719fd0468bb |+| 0x2ddcc49705c08b0b |+| 0x308852140e7fa0a3 |+| 0x3333df911741a983 |+| 0x35df6d0e2006a5ab |+| 0x388afa8b28ce951b |+| 0x3b368808319977d3 |+| done
private theorem cost_6_2 : Band 4 24 6 2 :=
  0x14fa94966c6e2bbb |+| 0x14f76644c74a4dbb |+| 0x14f437f32227e95f |+| 0x1a261b89c57229c3 |+| 0x1f57ff2068cb2a8f |+| 0x2489e2b70c32ebc3 |+| 0x29bbc64dafa96d5f |+| 0x2eeda9e4532eaf63 |+| 0x341f8d7af6c2b1cf |+| 0x395171119a6574a3 |+| 0x3e8354a83e16f7df |+| 0x43b5383ee1d73b83 |+| 0x48e71bd585a63f8f |+| 0x4e18ff6c29840403 |+| 0x534ae302cd7088df |+| 0x587cc699716bce23 |+| 0x5daeaa301575d3cf |+| 0x62e08dc6b98e99e3 |+| 0x6812715d5db6205f |+| 0x6d4454f401ec6743 |+| done
private theorem cost_6_3 : Band 3 24 6 3 :=
  0x16d189bbd274d541 |+| 0x16ce5b80e67517bd |+| 0x16cb2d45fa76d3dd |+| 0x16c7ff0b0e7a09a1 |+| 0x1ca085c56fee5199 |+| 0x22790c7fd188f439 |+| 0x2851933a3349f181 |+| 0x2e2a19f495314971 |+| 0x3402a0aef73efc09 |+| 0x39db276959730949 |+| 0x3fb3ae23bbcd7131 |+| 0x458c34de1e4e33c1 |+| 0x4b64bb9880f550f9 |+| 0x513d4252e3c2c8d9 |+| 0x5715c90d46b69b61 |+| 0x5cee4fc7a9d0c891 |+| 0x62c6d6820d115069 |+| 0x689f5d3c707832e9 |+| 0x6e77e3f6d4057011 |+| 0x74506ab137b907e1 |+| 0x7a28f16b9b92fa59 |+| done
private theorem cost_7_0 : Band 7 19 7 0 :=
  0x636bf964093c9a6 |+| 0x633922ce3d94da2 |+| 0x63064c38721c4e6 |+| 0x62d375a2a6d2f72 |+| 0x62a09f0cdbb8d46 |+| 0x626dc87710cde62 |+| 0x623af1e146122c6 |+| 0x62081b4b7b85a72 |+| 0x61d544b5b128566 |+| 0x61a26e1fe6fa3a2 |+| 0x616f978a1cfb526 |+| 0x613cc0f4532b9f2 |+| done
private theorem cost_7_1 : Band 6 19 7 1 :=
  0x113173ceb9471efc |+| 0x112e462130e96b24 |+| 0x147b69ea30f1125a |+| 0x17c88db330fbacd8 |+| 0x1b15b17c31093a9e |+| 0x1e62d5453119bbac |+| 0x21aff90e312d3002 |+| 0x24fd1cd7314397a0 |+| 0x284a40a0315cf286 |+| 0x2b976469317940b4 |+| 0x2ee488323198822a |+| 0x3231abfb31bab6e8 |+| 0x357ecfc431dfdeee |+| done
private theorem cost_7_2 : Band 5 19 7 2 :=
  0x1cc1cf70a220d586 |+| 0x1cbea1d9d2e7422a |+| 0x1cbb744303af2872 |+| 0x23814e6611528038 |+| 0x2a4728891f049866 |+| 0x310d02ac2cc570fc |+| 0x37d2dccf3a9509fa |+| 0x3e98b6f248736360 |+| 0x455e911556607d2e |+| 0x4c246b38645c5764 |+| 0x52ea455b7266f202 |+| 0x59b01f7e80804d08 |+| 0x6075f9a18ea86876 |+| 0x673bd3c49cdf444c |+| done
private theorem cost_7_3 : Band 4 19 7 3 :=
  0x220258075fb273c8 |+| 0x21ff2a87499d00e8 |+| 0x21fbfd07338907ac |+| 0x21f8cf871d768814 |+| 0x2a52a0b24dc1baca |+| 0x32ac71dd7e334828 |+| 0x3b064308aecb302e |+| 0x43601433df8972dc |+| 0x4bb9e55f106e1032 |+| 0x5413b68a41790830 |+| 0x5c6d87b572aa5ad6 |+| 0x64c758e0a4020824 |+| 0x6d212a0bd580101a |+| 0x757afb37072472b8 |+| 0x7dd4cc6238ef2ffe |+| done
private theorem cost_8_0 : Band 8 12 8 0 :=
  0x62268bab8bd7ea1 |+| 0x61f3c43bda55b4f |+| 0x61c0fccc2902b45 |+| 0x618e355c77dee83 |+| done
private theorem cost_8_1 : Band 7 12 8 1 :=
  0x152d4eb31ce3eb5f |+| 0x152a21eddcbbb66b |+| 0x1918dc30467a8adf |+| 0x1d079672b03c529b |+| 0x20f650b51a010d9f |+| done
private theorem cost_8_2 : Band 6 12 8 2 :=
  0x261cf3f3571cb779 |+| 0x2619c72e16f308e1 |+| 0x26169a68d6cad3ed |+| 0x2e706b2f07ecdd35 |+| 0x36ca3bf5391da6e5 |+| 0x3f240cbb6a5d30fd |+| done
private theorem cost_8_3 : Band 5 12 8 3 :=
  0x2fc891be1099dabf |+| 0x2fc5650f89944ca3 |+| 0x2fc238610290382b |+| 0x2fbf0bb27b8d9d57 |+| 0x3a9f34120dab6e63 |+| 0x457f5c719fef9a17 |+| 0x505f84d1325a2073 |+| done
private theorem cost_8_4 : Band 4 12 8 4 :=
  0x32462cb87d3a92ed |+| 0x32430020af59254d |+| 0x323fd388e1793151 |+| 0x323ca6f1139ab6f9 |+| 0x32397a5945bdb645 |+| 0x3dc046f75e256fc5 |+| 0x4947139576d6eb4d |+| 0x54cde0338fd228dd |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 8) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 9067096672037711870 := by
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
