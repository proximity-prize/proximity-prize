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
    (hv : 47981 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

private theorem cutoff_0 : (gap A + 2) * Gq ⟨66, 0, 0⟩ < donorMargin := by
  refine excluded (n := 94) (v := 201104869441) (cofactor_zero 66) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨64, 1, 0⟩ < donorMargin := by
  refine excluded (n := 97) (v := 203052243772) (cofactor_index 64 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨63, 2, 0⟩ < donorMargin := by
  refine excluded (n := 99) (v := 201673306096) (cofactor_index 63 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨61, 3, 0⟩ < donorMargin := by
  refine excluded (n := 102) (v := 203171016502) (cofactor_index 61 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨60, 4, 0⟩ < donorMargin := by
  refine excluded (n := 104) (v := 201290411231) (cofactor_index 60 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨58, 5, 0⟩ < donorMargin := by
  refine excluded (n := 107) (v := 202176412788) (cofactor_index 58 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨56, 6, 0⟩ < donorMargin := by
  refine excluded (n := 111) (v := 202673882541) (cofactor_index 56 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨54, 7, 0⟩ < donorMargin := by
  refine excluded (n := 115) (v := 202701146907) (cofactor_index 54 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨52, 8, 0⟩ < donorMargin := by
  refine excluded (n := 120) (v := 202164544464) (cofactor_index 52 8 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_9 : (gap A + 2) * Gq ⟨50, 9, 0⟩ < donorMargin := by
  refine excluded (n := 125) (v := 200960565171) (cofactor_index 50 9 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_10 : (gap A + 2) * Gq ⟨47, 10, 0⟩ < donorMargin := by
  refine excluded (n := 133) (v := 201614120496) (cofactor_index 47 10 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_11 : (gap A + 2) * Gq ⟨43, 11, 0⟩ < donorMargin := by
  refine excluded (n := 145) (v := 203401472489) (cofactor_index 43 11 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_12 : (gap A + 2) * Gq ⟨39, 12, 0⟩ < donorMargin := by
  refine excluded (n := 160) (v := 202983720394) (cofactor_index 39 12 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_13 : (gap A + 2) * Gq ⟨34, 13, 0⟩ < donorMargin := by
  refine excluded (n := 150) (v := 202214846750) (cofactor_index 34 13 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_14 : (gap A + 2) * Gq ⟨27, 14, 0⟩ < donorMargin := by
  refine excluded (n := 139) (v := 202704214300) (cofactor_index 27 14 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_15 : (gap A + 2) * Gq ⟨19, 15, 0⟩ < donorMargin := by
  refine excluded (n := 130) (v := 202616770850) (cofactor_index 19 15 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_16 : (gap A + 2) * Gq ⟨9, 16, 0⟩ < donorMargin := by
  refine excluded (n := 122) (v := 203353684804) (cofactor_index 9 16 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_17 : (gap A + 2) * Gq ⟨9, 17, 0⟩ < donorMargin := by
  refine excluded (n := 115) (v := 191843133157) (cofactor_index 9 17 (by decide)) ?_ (by decide)
  decide +kernel

private def cutoff : ℕ → ℕ
  | 0 => 66
  | 1 => 64
  | 2 => 63
  | 3 => 61
  | 4 => 60
  | 5 => 58
  | 6 => 56
  | 7 => 54
  | 8 => 52
  | 9 => 50
  | 10 => 47
  | 11 => 43
  | 12 => 39
  | 13 => 34
  | 14 => 27
  | 15 => 19
  | _ => 9

private theorem reject {a : Jn}
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (dNb hp hB hJ (Nat.zero_le a.C))))

private theorem limits {b j c : ℕ}
    (capacity : 0 < b → donorMargin ≤ (gap A + 2) * Gq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 16 ∧ b < cutoff j := by
  have hj : j ≤ 16 := by
    by_contra! h
    exact reject (a := ⟨b, j, c⟩) capacity (by decide : 0 < 9)
      (show 9 ≤ b by omega) (show 17 ≤ j by omega) cutoff_17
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
    · exact cutoff_12
    · exact cutoff_13
    · exact cutoff_14
    · exact cutoff_15
    · exact cutoff_16
  have hp : 0 < cutoff j := by interval_cases j <;> decide
  exact ⟨hj, Nat.lt_of_not_ge fun hb => reject (a := ⟨b, j, c⟩) capacity hp hb le_rfl hc⟩

def lowFee (s : Source) : ℕ := errors A * R₁ s + gap A * H s ^ 2
def regularFee (s : Source) : ℕ := errors A * (2 * R₂ s) + gap A * s.B
def commonFee (a : Jn) : ℕ :=
  lowFee (tariffShape a) + if a.C = 0 then 0 else regularFee (tariffShape a)

def offCommonFee (a : Jn) : ℕ :=
  errors A * properDegree a + gap A * componentCap a

private theorem exact_chart :
    chartCaps = ⟨79689649, 25296223, 11140824⟩ := by
  have ha : a₀ small = 79689649 := rfl
  have hd : D small = 25296223 := rfl
  have he : e small = 11140824 := by
    have hx : t * (small.C - 1) + k - 2 = 11140824 := rfl
    have hy : D small / 2 = 12648111 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 4390667676483476592 := by decide +kernel

private def fee (r n : ℕ) := 83094 * r + 47979 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨79689649, 25296223, 11140824⟩) (componentCap a) + 4390667676483476592

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 83094 := rfl
  have hgap : gap A = 47979 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 71611150019076899037

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 71611150019076899037)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 66 0 0 :=
  0x5317a6f71cd54dcf |+| 0x530ffa3c79200b0a |+| 0x53084d81d56c3f1b |+| 0x5300a0d8f1dd49b9 |+| 0x52f8f4300e514203 |+| 0x52f147872ac827f9 |+| 0x52e99ade4741fb9b |+| 0x52e1ee3563bebce9 |+| 0x52da418c803e6be3 |+| 0x52d294e39cc10889 |+| 0x52cae83ab94692db |+| 0x52c33b91d5cf0ad9 |+| 0x52bb8ee8f25a7083 |+| 0x52b3e2400ee8c3d9 |+| 0x52ac35972b7a04db |+| 0x52a488ee480e3389 |+| 0x529cdc4564a54fe3 |+| 0x52952f9c813f59e9 |+| 0x528d82f39ddc519b |+| 0x5285d64aba7c36f9 |+| 0x527e29a1d71f0a03 |+| 0x52767cf8f3c4cab9 |+| 0x526ed050106d791b |+| 0x526723a72d191529 |+| 0x525f76fe49c79ee3 |+| 0x5257ca5566791649 |+| 0x52501dac832d7b5b |+| 0x524871039fe4ce19 |+| 0x5240c45abc9f0e83 |+| 0x523917b1d95c3c99 |+| 0x52316b08f61c585b |+| 0x5229be6012df61c9 |+| 0x522211b72fa558e3 |+| 0x521a650e4c6e3da9 |+| 0x5212b865693a101b |+| 0x520b0bbc8608d039 |+| 0x52035f13a2da7e03 |+| 0x51fbb26abfaf1979 |+| 0x51f405c1dc86a29b |+| 0x51ec5918f9611969 |+| 0x51e4ac70163e7de3 |+| 0x51dcffc7331ed009 |+| 0x51d5531e50020fdb |+| 0x51cda6756ce83d59 |+| 0x51c5f9cc89d15883 |+| 0x51be4d23a6bd6159 |+| 0x51b6a07ac3ac57db |+| 0x51aef3d1e09e3c09 |+| 0x51a74728fd930de3 |+| 0x519f9a801a8acd69 |+| 0x5197edd737857a9b |+| 0x5190412e54831579 |+| 0x5188948571839e03 |+| 0x5180e7dc8e871439 |+| 0x51793b33ab8d781b |+| 0x51718e8ac896c9a9 |+| 0x5169e1e1e5a308e3 |+| 0x5162353902b235c9 |+| 0x515a88901fc4505b |+| 0x5152dbe73cd95899 |+| 0x514b2f3e59f14e83 |+| 0x51438295770c3219 |+| 0x513bd5ec942a035b |+| 0x51342943b14ac249 |+| 0x512c7c9ace6e6ee3 |+| 0x5124cff1eb950929 |+| done
private theorem cost_1_0 : Band 1 64 1 0 :=
  0x52ed6985ee468222 |+| 0x52e5be7a5edc1b53 |+| 0x52de13808f968b11 |+| 0x52d66886c053e87b |+| 0x52cebd8cf1143391 |+| 0x52c7129321d76c53 |+| 0x52bf6799529d92c1 |+| 0x52b7bc9f8366a6db |+| 0x52b011a5b432a8a1 |+| 0x52a866abe5019813 |+| 0x52a0bbb215d37531 |+| 0x529910b846a83ffb |+| 0x529165be777ff871 |+| 0x5289bac4a85a9e93 |+| 0x52820fcad9383261 |+| 0x527a64d10a18b3db |+| 0x5272b9d73afc2301 |+| 0x526b0edd6be27fd3 |+| 0x526363e39ccbca51 |+| 0x525bb8e9cdb8027b |+| 0x52540deffea72851 |+| 0x524c62f62f993bd3 |+| 0x5244b7fc608e3d01 |+| 0x523d0d0291862bdb |+| 0x52356208c2810861 |+| 0x522db70ef37ed293 |+| 0x52260c15247f8a71 |+| 0x521e611b55832ffb |+| 0x5216b6218689c331 |+| 0x520f0b27b7934413 |+| 0x5207602de89fb2a1 |+| 0x51ffb53419af0edb |+| 0x51f80a3a4ac158c1 |+| 0x51f05f407bd69053 |+| 0x51e8b446aceeb591 |+| 0x51e1094cde09c87b |+| 0x51d95e530f27c911 |+| 0x51d1b3594048b753 |+| 0x51ca085f716c9341 |+| 0x51c25d65a2935cdb |+| 0x51bab26bd3bd1421 |+| 0x51b3077204e9b913 |+| 0x51ab5c7836194bb1 |+| 0x51a3b17e674bcbfb |+| 0x519c0684988139f1 |+| 0x51945b8ac9b99593 |+| 0x518cb090faf4dee1 |+| 0x518505972c3315db |+| 0x517d5a9d5d743a81 |+| 0x5175afa38eb84cd3 |+| 0x516e04a9bfff4cd1 |+| 0x516659aff1493a7b |+| 0x515eaeb6229615d1 |+| 0x515703bc53e5ded3 |+| 0x514f58c285389581 |+| 0x5147adc8b68e39db |+| 0x514002cee7e6cbe1 |+| 0x513857d519424b93 |+| 0x5130acdb4aa0b8f1 |+| 0x512901e17c0213fb |+| 0x512156e7ad665cb1 |+| 0x5119abeddecd9313 |+| 0x511200f41037b721 |+| done
private theorem cost_2_0 : Band 2 63 2 0 :=
  0x52c2c1012fcd542b |+| 0x52bb17f0c75e7593 |+| 0x52b36ee05ef284a7 |+| 0x52abc5cff6898167 |+| 0x52a41cbf8e236bd3 |+| 0x529c73af25c043eb |+| 0x5294ca9ebd6009af |+| 0x528d218e5502bd1f |+| 0x5285787deca85e3b |+| 0x527dcf6d8450ed03 |+| 0x5276265d1bfc6977 |+| 0x526e7d4cb3aad397 |+| 0x5266d43c4b5c2b63 |+| 0x525f2b2be31070db |+| 0x5257821b7ac7a3ff |+| 0x524fd90b1281c4cf |+| 0x52482ffaaa3ed34b |+| 0x524086ea41fecf73 |+| 0x5238ddd9d9c1b947 |+| 0x523134c9718790c7 |+| 0x52298bb9095055f3 |+| 0x5221e2a8a11c08cb |+| 0x521a399838eaa94f |+| 0x52129087d0bc377f |+| 0x520ae7776890b35b |+| 0x52033e6700681ce3 |+| 0x51fb955698427417 |+| 0x51f3ec46301fb8f7 |+| 0x51ec4335c7ffeb83 |+| 0x51e49a255fe30bbb |+| 0x51dcf114f7c9199f |+| 0x51d548048fb2152f |+| 0x51cd9ef4279dfe6b |+| 0x51c5f5e3bf8cd553 |+| 0x51be4cd3577e99e7 |+| 0x51b6a3c2ef734c27 |+| 0x51aefab2876aec13 |+| 0x51a751a21f6579ab |+| 0x519fa891b762f4ef |+| 0x5197ff814f635ddf |+| 0x51905670e766b47b |+| 0x5188ad607f6cf8c3 |+| 0x5181045017762ab7 |+| 0x51795b3faf824a57 |+| 0x5171b22f479157a3 |+| 0x516a091edfa3529b |+| 0x5162600e77b83b3f |+| 0x515ab6fe0fd0118f |+| 0x51530deda7ead58b |+| 0x514b64dd40088733 |+| 0x5143bbccd8292687 |+| 0x513c12bc704cb387 |+| 0x513469ac08732e33 |+| 0x512cc09ba09c968b |+| 0x5125178b38c8ec8f |+| 0x511d6e7ad0f8303f |+| 0x5115c56a692a619b |+| 0x510e1c5a015f80a3 |+| 0x5106734999978d57 |+| 0x50feca3931d287b7 |+| 0x50f72128ca106fc3 |+| done
private theorem cost_2_1 : Band 1 63 2 1 :=
  0x52e934375631047e |+| 0x52e18b4f802a9be3 |+| 0x530787310de545a8 |+| 0x532d83129ba2dd19 |+| 0x53537ef429636236 |+| 0x53797ad5b726d4ff |+| 0x539f76b744ed3574 |+| 0x53c57298d2b68395 |+| 0x53eb6e7a6082bf62 |+| 0x54116a5bee51e8db |+| 0x5437663d7c240000 |+| 0x545d621f09f904d1 |+| 0x54835e0097d0f74e |+| 0x54a959e225abd777 |+| 0x54cf55c3b389a54c |+| 0x54f551a5416a60cd |+| 0x551b4d86cf4e09fa |+| 0x554149685d34a0d3 |+| 0x55674549eb1e2558 |+| 0x558d412b790a9789 |+| 0x55b33d0d06f9f766 |+| 0x55d938ee94ec44ef |+| 0x55ff34d022e18024 |+| 0x562530b1b0d9a905 |+| 0x564b2c933ed4bf92 |+| 0x56712874ccd2c3cb |+| 0x569724565ad3b5b0 |+| 0x56bd2037e8d79541 |+| 0x56e31c1976de627e |+| 0x570917fb04e81d67 |+| 0x572f13dc92f4c5fc |+| 0x57550fbe21045c3d |+| 0x577b0b9faf16e02a |+| 0x57a107813d2c51c3 |+| 0x57c70362cb44b108 |+| 0x57ecff44595ffdf9 |+| 0x5812fb25e77e3896 |+| 0x5838f707759f60df |+| 0x585ef2e903c376d4 |+| 0x5884eeca91ea7a75 |+| 0x58aaeaac20146bc2 |+| 0x58d0e68dae414abb |+| 0x58f6e26f3c711760 |+| 0x591cde50caa3d1b1 |+| 0x5942da3258d979ae |+| 0x5968d613e7120f57 |+| 0x598ed1f5754d92ac |+| 0x59b4cdd7038c03ad |+| 0x59dac9b891cd625a |+| 0x5a00c59a2011aeb3 |+| 0x5a26c17bae58e8b8 |+| 0x5a4cbd5d3ca31069 |+| 0x5a72b93ecaf025c6 |+| 0x5a98b520594028cf |+| 0x5abeb101e7931984 |+| 0x5ae4ace375e8f7e5 |+| 0x5b0aa8c50441c3f2 |+| 0x5b30a4a6929d7dab |+| 0x5b56a08820fc2510 |+| 0x5b7c9c69af5dba21 |+| 0x5ba2984b3dc23cde |+| 0x5bc8942ccc29ad47 |+| done
private theorem cost_3_0 : Band 3 61 3 0 :=
  0x52988c30a6f24585 |+| 0x5290e4d977730bdd |+| 0x52893d8247f6bfe1 |+| 0x5281962b187d6191 |+| 0x5279eed3e906f0ed |+| 0x5272477cb9936df5 |+| 0x526aa0258a22d8a9 |+| 0x5262f8ce5ab53109 |+| 0x525b51772b4a7715 |+| 0x5253aa1ffbe2aacd |+| 0x524c02c8cc7dcc31 |+| 0x52445b719d1bdb41 |+| 0x523cb41a6dbcd7fd |+| 0x52350cc33e60c265 |+| 0x522d656c0f079a79 |+| 0x5225be14dfb16039 |+| 0x521e16bdb05e13a5 |+| 0x52166f66810db4bd |+| 0x520ec80f51c04381 |+| 0x520720b82275bff1 |+| 0x51ff7960f32e2a0d |+| 0x51f7d209c3e981d5 |+| 0x51f02ab294a7c749 |+| 0x51e8835b6568fa69 |+| 0x51e0dc04362d1b35 |+| 0x51d934ad06f429ad |+| 0x51d18d55d7be25d1 |+| 0x51c9e5fea88b0fa1 |+| 0x51c23ea7795ae71d |+| 0x51ba97504a2dac45 |+| 0x51b2eff91b035f19 |+| 0x51ab48a1ebdbff99 |+| 0x51a3a14abcb78dc5 |+| 0x519bf9f38d96099d |+| 0x5194529c5e777321 |+| 0x518cab452f5bca51 |+| 0x518503ee00430f2d |+| 0x517d5c96d12d41b5 |+| 0x5175b53fa21a61e9 |+| 0x516e0de8730a6fc9 |+| 0x5166669143fd6b55 |+| 0x515ebf3a14f3548d |+| 0x515717e2e5ec2b71 |+| 0x514f708bb6e7f001 |+| 0x5147c93487e6a23d |+| 0x514021dd58e84225 |+| 0x51387a8629eccfb9 |+| 0x5130d32efaf44af9 |+| 0x51292bd7cbfeb3e5 |+| 0x512184809d0c0a7d |+| 0x5119dd296e1c4ec1 |+| 0x511235d23f2f80b1 |+| 0x510a8e7b1045a04d |+| 0x5102e723e15ead95 |+| 0x50fb3fccb27aa889 |+| 0x50f3987583999129 |+| 0x50ebf11e54bb6775 |+| 0x50e449c725e02b6d |+| done
private theorem cost_3_1 : Band 2 61 3 1 :=
  0x53a339a71dce20af |+| 0x539b926e5c12940a |+| 0x545ec6c530e14287 |+| 0x5521fb1c05b2deb0 |+| 0x55e52f72da876885 |+| 0x56a863c9af5ee006 |+| 0x576b982084394533 |+| 0x582ecc775916980c |+| 0x58f200ce2df6d891 |+| 0x59b5352502da06c2 |+| 0x5a78697bd7c0229f |+| 0x5b3b9dd2aca92c28 |+| 0x5bfed2298195235d |+| 0x5cc206805684083e |+| 0x5d853ad72b75dacb |+| 0x5e486f2e006a9b04 |+| 0x5f0ba384d56248e9 |+| 0x5fced7dbaa5ce47a |+| 0x60920c327f5a6db7 |+| 0x61554089545ae4a0 |+| 0x621874e0295e4935 |+| 0x62dba936fe649b76 |+| 0x639edd8dd36ddb63 |+| 0x646211e4a87a08fc |+| 0x6525463b7d892441 |+| 0x65e87a92529b2d32 |+| 0x66abaee927b023cf |+| 0x676ee33ffcc80818 |+| 0x68321796d1e2da0d |+| 0x68f54beda70099ae |+| 0x69b880447c2146fb |+| 0x6a7bb49b5144e1f4 |+| 0x6b3ee8f2266b6a99 |+| 0x6c021d48fb94e0ea |+| 0x6cc5519fd0c144e7 |+| 0x6d8885f6a5f09690 |+| 0x6e4bba4d7b22d5e5 |+| 0x6f0eeea4505802e6 |+| 0x6fd222fb25901d93 |+| 0x70955751facb25ec |+| 0x71588ba8d0091bf1 |+| 0x721bbfffa549ffa2 |+| 0x72def4567a8dd0ff |+| 0x73a228ad4fd49008 |+| 0x74655d04251e3cbd |+| 0x7528915afa6ad71e |+| 0x75ebc5b1cfba5f2b |+| 0x76aefa08a50cd4e4 |+| 0x77722e5f7a623849 |+| 0x783562b64fba895a |+| 0x78f8970d2515c817 |+| 0x79bbcb63fa73f480 |+| 0x7a7effbacfd50e95 |+| 0x7b423411a5391656 |+| 0x7c0568687aa00bc3 |+| 0x7cc89cbf5009eedc |+| 0x7d8bd1162576bfa1 |+| 0x7e4f056cfae67e12 |+| 0x7f1239c3d0592a2f |+| done
private theorem cost_4_0 : Band 4 60 4 0 :=
  0x526df6b31a7683db |+| 0x5266514f76743bad |+| 0x525eabebd274e12b |+| 0x525706882e787455 |+| 0x524f61248a7ef52b |+| 0x5247bbc0e68863ad |+| 0x5240165d4294bfdb |+| 0x523870f99ea409b5 |+| 0x5230cb95fab6413b |+| 0x5229263256cb666d |+| 0x522180ceb2e3794b |+| 0x5219db6b0efe79d5 |+| 0x521236076b1c680b |+| 0x520a90a3c73d43ed |+| 0x5202eb4023610d7b |+| 0x51fb45dc7f87c4b5 |+| 0x51f3a078dbb1699b |+| 0x51ebfb1537ddfc2d |+| 0x51e455b1940d7c6b |+| 0x51dcb04df03fea55 |+| 0x51d50aea4c7545eb |+| 0x51cd6586a8ad8f2d |+| 0x51c5c02304e8c61b |+| 0x51be1abf6126eab5 |+| 0x51b6755bbd67fcfb |+| 0x51aecff819abfced |+| 0x51a72a9475f2ea8b |+| 0x519f8530d23cc5d5 |+| 0x5197dfcd2e898ecb |+| 0x51903a698ad9456d |+| 0x51889505e72be9bb |+| 0x5180efa243817bb5 |+| 0x51794a3e9fd9fb5b |+| 0x5171a4dafc3568ad |+| 0x5169ff775893c3ab |+| 0x51625a13b4f50c55 |+| 0x515ab4b0115942ab |+| 0x51530f4c6dc066ad |+| 0x514b69e8ca2a785b |+| 0x5143c485269777b5 |+| 0x513c1f21830764bb |+| 0x513479bddf7a3f6d |+| 0x512cd45a3bf007cb |+| 0x51252ef69868bdd5 |+| 0x511d8992f4e4618b |+| 0x5115e42f5162f2ed |+| 0x510e3ecbade471fb |+| 0x510699680a68deb5 |+| 0x50fef40466f0391b |+| 0x50f74ea0c37a812d |+| 0x50efa93d2007b6eb |+| 0x50e803d97c97da55 |+| 0x50e05e75d92aeb6b |+| 0x50d8b91235c0ea2d |+| 0x50d113ae9259d69b |+| 0x50c96e4aeef5b0b5 |+| done
private theorem cost_4_1 : Band 3 60 4 1 :=
  0x55042f5b1a4e4cb8 |+| 0x54fc8a0bbf6ae893 |+| 0x5662095af6dd0d02 |+| 0x57c788aa2e521f1d |+| 0x592d07f965ca1ee4 |+| 0x5a9287489d450c57 |+| 0x5bf80697d4c2e776 |+| 0x5d5d85e70c43b041 |+| 0x5ec3053643c766b8 |+| 0x602884857b4e0adb |+| 0x618e03d4b2d79caa |+| 0x62f38323ea641c25 |+| 0x6459027321f3894c |+| 0x65be81c25985e41f |+| 0x67240111911b2c9e |+| 0x68898060c8b362c9 |+| 0x69eeffb0004e86a0 |+| 0x6b547eff37ec9823 |+| 0x6cb9fe4e6f8d9752 |+| 0x6e1f7d9da731842d |+| 0x6f84fcecded85eb4 |+| 0x70ea7c3c168226e7 |+| 0x724ffb8b4e2edcc6 |+| 0x73b57ada85de8051 |+| 0x751afa29bd911188 |+| 0x76807978f546906b |+| 0x77e5f8c82cfefcfa |+| 0x794b781764ba5735 |+| 0x7ab0f7669c789f1c |+| 0x7c1676b5d439d4af |+| 0x7d7bf6050bfdf7ee |+| 0x7ee1755443c508d9 |+| 0x8046f4a37b8f0770 |+| 0x81ac73f2b35bf3b3 |+| 0x8311f341eb2bcda2 |+| 0x8477729122fe953d |+| 0x85dcf1e05ad44a84 |+| 0x8742712f92aced77 |+| 0x88a7f07eca887e16 |+| 0x8a0d6fce0266fc61 |+| 0x8b72ef1d3a486858 |+| 0x8cd86e6c722cc1fb |+| 0x8e3dedbbaa14094a |+| 0x8fa36d0ae1fe3e45 |+| 0x9108ec5a19eb60ec |+| 0x926e6ba951db713f |+| 0x93d3eaf889ce6f3e |+| 0x95396a47c1c45ae9 |+| 0x969ee996f9bd3440 |+| 0x980468e631b8fb43 |+| 0x9969e83569b7aff2 |+| 0x9acf6784a1b9524d |+| 0x9c34e6d3d9bde254 |+| 0x9d9a662311c56007 |+| 0x9effe57249cfcb66 |+| 0xa06564c181dd2471 |+| 0xa1cae410b9ed6b28 |+| done
private theorem cost_4_2 : Band 2 60 4 2 :=
  0x5637678910c3fdbb |+| 0x562fc274086c6f4a |+| 0x56281d5f001657af |+| 0x5834f831183c4d50 |+| 0x5a41d3033070e74d |+| 0x5c4eadd548b425a6 |+| 0x5e5b88a76106085b |+| 0x6068637979668f6c |+| 0x62753e4b91d5bad9 |+| 0x6482191daa538aa2 |+| 0x668ef3efc2dffec7 |+| 0x689bcec1db7b1748 |+| 0x6aa8a993f424d425 |+| 0x6cb584660cdd355e |+| 0x6ec25f3825a43af3 |+| 0x70cf3a0a3e79e4e4 |+| 0x72dc14dc575e3331 |+| 0x74e8efae705125da |+| 0x76f5ca808952bcdf |+| 0x7902a552a262f840 |+| 0x7b0f8024bb81d7fd |+| 0x7d1c5af6d4af5c16 |+| 0x7f2935c8edeb848b |+| 0x8136109b0736515c |+| 0x8342eb6d208fc289 |+| 0x854fc63f39f7d812 |+| 0x875ca111536e91f7 |+| 0x89697be36cf3f038 |+| 0x8b7656b58687f2d5 |+| 0x8d833187a02a99ce |+| 0x8f900c59b9dbe523 |+| 0x919ce72bd39bd4d4 |+| 0x93a9c1fded6a68e1 |+| 0x95b69cd00747a14a |+| 0x97c377a221337e0f |+| 0x99d052743b2dff30 |+| 0x9bdd2d46553724ad |+| 0x9dea08186f4eee86 |+| 0x9ff6e2ea89755cbb |+| 0xa203bdbca3aa6f4c |+| 0xa410988ebdee2639 |+| 0xa61d7360d8408182 |+| 0xa82a4e32f2a18127 |+| 0xaa3729050d112528 |+| 0xac4403d7278f6d85 |+| 0xae50dea9421c5a3e |+| 0xb05db97b5cb7eb53 |+| 0xb26a944d776220c4 |+| 0xb4776f1f921afa91 |+| 0xb68449f1ace278ba |+| 0xb89124c3c7b89b3f |+| 0xba9dff95e29d6220 |+| 0xbcaada67fd90cd5d |+| 0xbeb7b53a1892dcf6 |+| 0xc0c4900c33a390eb |+| 0xc2d16ade4ec2e93c |+| 0xc4de45b069f0e5e9 |+| 0xc6eb2082852d86f2 |+| done
private theorem cost_5_0 : Band 5 58 5 0 :=
  0x5243ca83374d323b |+| 0x523c26d8cc3a8efd |+| 0x5234832e612ad96b |+| 0x522cdf83f61e1185 |+| 0x52253bd98b14374b |+| 0x521d982f200d4abd |+| 0x5215f484b5094bdb |+| 0x520e50da4a083aa5 |+| 0x5206ad2fdf0a171b |+| 0x51ff0985740ee13d |+| 0x51f765db0916990b |+| 0x51efc2309e213e85 |+| 0x51e81e86332ed1ab |+| 0x51e07adbc83f527d |+| 0x51d8d7315d52c0fb |+| 0x51d13386f2691d25 |+| 0x51c98fdc878266fb |+| 0x51c1ec321c9e9e7d |+| 0x51ba4887b1bdc3ab |+| 0x51b2a4dd46dfd685 |+| 0x51ab0132dc04d70b |+| 0x51a35d88712cc53d |+| 0x519bb9de0657a11b |+| 0x519416339b856aa5 |+| 0x518c728930b621db |+| 0x5184cedec5e9c6bd |+| 0x517d2b345b20594b |+| 0x51758789f059d985 |+| 0x516de3df8596476b |+| 0x516640351ad5a2fd |+| 0x515e9c8ab017ec3b |+| 0x5156f8e0455d2325 |+| 0x514f5535daa547bb |+| 0x5147b18b6ff059fd |+| 0x51400de1053e59eb |+| 0x51386a369a8f4785 |+| 0x5130c68c2fe322cb |+| 0x512922e1c539ebbd |+| 0x51217f375a93a25b |+| 0x5119db8ceff046a5 |+| 0x511237e2854fd89b |+| 0x510a94381ab2583d |+| 0x5102f08db017c58b |+| 0x50fb4ce345802085 |+| 0x50f3a938daeb692b |+| 0x50ec058e70599f7d |+| 0x50e461e405cac37b |+| 0x50dcbe399b3ed525 |+| 0x50d51a8f30b5d47b |+| 0x50cd76e4c62fc17d |+| 0x50c5d33a5bac9c2b |+| 0x50be2f8ff12c6485 |+| 0x50b68be586af1a8b |+| done
private theorem cost_5_1 : Band 4 58 5 1 :=
  0x5707e1bdfeec538f |+| 0x57003e1db853cb60 |+| 0x5908082affdc1937 |+| 0x5b0fd238476754ba |+| 0x5d179c458ef57de9 |+| 0x5f1f6652d68694c4 |+| 0x612730601e1a994b |+| 0x632efa6d65b18b7e |+| 0x6536c47aad4b6b5d |+| 0x673e8e87f4e838e8 |+| 0x694658953c87f41f |+| 0x6b4e22a2842a9d02 |+| 0x6d55ecafcbd03391 |+| 0x6f5db6bd1378b7cc |+| 0x716580ca5b2429b3 |+| 0x736d4ad7a2d28946 |+| 0x757514e4ea83d685 |+| 0x777cdef232381170 |+| 0x7984a8ff79ef3a07 |+| 0x7b8c730cc1a9504a |+| 0x7d943d1a09665439 |+| 0x7f9c0727512645d4 |+| 0x81a3d13498e9251b |+| 0x83ab9b41e0aef20e |+| 0x85b3654f2877acad |+| 0x87bb2f5c704354f8 |+| 0x89c2f969b811eaef |+| 0x8bcac376ffe36e92 |+| 0x8dd28d8447b7dfe1 |+| 0x8fda57918f8f3edc |+| 0x91e2219ed7698b83 |+| 0x93e9ebac1f46c5d6 |+| 0x95f1b5b96726edd5 |+| 0x97f97fc6af0a0380 |+| 0x9a0149d3f6f006d7 |+| 0x9c0913e13ed8f7da |+| 0x9e10ddee86c4d689 |+| 0xa018a7fbceb3a2e4 |+| 0xa220720916a55ceb |+| 0xa4283c165e9a049e |+| 0xa6300623a69199fd |+| 0xa837d030ee8c1d08 |+| 0xaa3f9a3e36898dbf |+| 0xac47644b7e89ec22 |+| 0xae4f2e58c68d3831 |+| 0xb056f8660e9371ec |+| 0xb25ec273569c9953 |+| 0xb4668c809ea8ae66 |+| 0xb66e568de6b7b125 |+| 0xb876209b2ec9a190 |+| 0xba7deaa876de7fa7 |+| 0xbc85b4b5bef64b6a |+| 0xbe8d7ec3071104d9 |+| 0xc09548d04f2eabf4 |+| done
private theorem cost_5_2 : Band 3 58 5 2 :=
  0x5aba1cce723ef802 |+| 0x5ab279687e324587 |+| 0x5aaad6028a2709e2 |+| 0x5e4856c707b0d493 |+| 0x61e5d78b854943a0 |+| 0x6583585002f05709 |+| 0x6920d91480a60ece |+| 0x6cbe59d8fe6a6aef |+| 0x705bda9d7c3d6b6c |+| 0x73f95b61fa1f1045 |+| 0x7796dc26780f597a |+| 0x7b345ceaf60e470b |+| 0x7ed1ddaf741bd8f8 |+| 0x826f5e73f2380f41 |+| 0x860cdf387062e9e6 |+| 0x89aa5ffcee9c68e7 |+| 0x8d47e0c16ce48c44 |+| 0x90e56185eb3b53fd |+| 0x9482e24a69a0c012 |+| 0x9820630ee814d083 |+| 0x9bbde3d366978550 |+| 0x9f5b6497e528de79 |+| 0xa2f8e55c63c8dbfe |+| 0xa6966620e2777ddf |+| 0xaa33e6e56134c41c |+| 0xadd167a9e000aeb5 |+| 0xb16ee86e5edb3daa |+| 0xb50c6932ddc470fb |+| 0xb8a9e9f75cbc48a8 |+| 0xbc476abbdbc2c4b1 |+| 0xbfe4eb805ad7e516 |+| 0xc3826c44d9fba9d7 |+| 0xc71fed09592e12f4 |+| 0xcabd6dcdd86f206d |+| 0xce5aee9257bed242 |+| 0xd1f86f56d71d2873 |+| 0xd595f01b568a2300 |+| 0xd93370dfd605c1e9 |+| 0xdcd0f1a45590052e |+| 0xe06e7268d528eccf |+| 0xe40bf32d54d078cc |+| 0xe7a973f1d486a925 |+| 0xeb46f4b6544b7dda |+| 0xeee4757ad41ef6eb |+| 0xf281f63f54011458 |+| 0xf61f7703d3f1d621 |+| 0xf9bcf7c853f13c46 |+| 0xfd5a788cd3ff46c7 |+| 0x100f7f951541bf5a4 |+| 0x104957a15d44748dd |+| 0x10832fada54814072 |+| 0x10bd07b9ed4c9dc63 |+| 0x10f6dfc6355211cb0 |+| 0x1130b7d27d5870159 |+| 0x116a8fdec55fb8a5e |+| done
private theorem cost_6_0 : Band 6 56 6 0 :=
  0x52194802b82813e3 |+| 0x5211a64bd892621f |+| 0x520a0494f8ff9e07 |+| 0x520262de196fc79b |+| 0x51fac12739e2dedb |+| 0x51f31f705a58e3c7 |+| 0x51eb7db97ad1d65f |+| 0x51e3dc029b4db6a3 |+| 0x51dc3a4bbbcc8493 |+| 0x51d49894dc4e402f |+| 0x51ccf6ddfcd2e977 |+| 0x51c555271d5a806b |+| 0x51bdb3703de5050b |+| 0x51b611b95e727757 |+| 0x51ae70027f02d74f |+| 0x51a6ce4b9f9624f3 |+| 0x519f2c94c02c6043 |+| 0x51978adde0c5893f |+| 0x518fe92701619fe7 |+| 0x518847702200a43b |+| 0x5180a5b942a2963b |+| 0x51790402634775e7 |+| 0x5171624b83ef433f |+| 0x5169c094a499fe43 |+| 0x51621eddc547a6f3 |+| 0x515a7d26e5f83d4f |+| 0x5152db7006abc157 |+| 0x514b39b92762330b |+| 0x51439802481b926b |+| 0x513bf64b68d7df77 |+| 0x5134549489971a2f |+| 0x512cb2ddaa594293 |+| 0x51251126cb1e58a3 |+| 0x511d6f6febe65c5f |+| 0x5115cdb90cb14dc7 |+| 0x510e2c022d7f2cdb |+| 0x51068a4b4e4ff99b |+| 0x50fee8946f23b407 |+| 0x50f746dd8ffa5c1f |+| 0x50efa526b0d3f1e3 |+| 0x50e8036fd1b07553 |+| 0x50e061b8f28fe66f |+| 0x50d8c00213724537 |+| 0x50d11e4b345791ab |+| 0x50c97c94553fcbcb |+| 0x50c1dadd762af397 |+| 0x50ba39269719090f |+| 0x50b2976fb80a0c33 |+| 0x50aaf5b8d8fdfd03 |+| 0x50a35401f9f4db7f |+| done
private theorem cost_6_1 : Band 5 56 6 1 :=
  0x59ad7c78b7102bda |+| 0x59a5dac1d74fcc2b |+| 0x5c4fefc7817b8ff4 |+| 0x5efa04cd2baa4169 |+| 0x61a419d2d5dbe08a |+| 0x644e2ed880106d57 |+| 0x66f843de2a47e7d0 |+| 0x69a258e3d4824ff5 |+| 0x6c4c6de97ebfa5c6 |+| 0x6ef682ef28ffe943 |+| 0x71a097f4d3431a6c |+| 0x744aacfa7d893941 |+| 0x76f4c20027d245c2 |+| 0x799ed705d21e3fef |+| 0x7c48ec0b7c6d27c8 |+| 0x7ef3011126befd4d |+| 0x819d1616d113c07e |+| 0x84472b1c7b6b715b |+| 0x86f1402225c60fe4 |+| 0x899b5527d0239c19 |+| 0x8c456a2d7a8415fa |+| 0x8eef7f3324e77d87 |+| 0x91999438cf4dd2c0 |+| 0x9443a93e79b715a5 |+| 0x96edbe4424234636 |+| 0x9997d349ce926473 |+| 0x9c41e84f7904705c |+| 0x9eebfd55237969f1 |+| 0xa196125acdf15132 |+| 0xa4402760786c261f |+| 0xa6ea3c6622e9e8b8 |+| 0xa994516bcd6a98fd |+| 0xac3e667177ee36ee |+| 0xaee87b772274c28b |+| 0xb192907cccfe3bd4 |+| 0xb43ca582778aa2c9 |+| 0xb6e6ba882219f76a |+| 0xb990cf8dccac39b7 |+| 0xbc3ae493774169b0 |+| 0xbee4f99921d98755 |+| 0xc18f0e9ecc7492a6 |+| 0xc43923a477128ba3 |+| 0xc6e338aa21b3724c |+| 0xc98d4dafcc5746a1 |+| 0xcc3762b576fe08a2 |+| 0xcee177bb21a7b84f |+| 0xd18b8cc0cc5455a8 |+| 0xd435a1c67703e0ad |+| 0xd6dfb6cc21b6595e |+| 0xd989cbd1cc6bbfbb |+| 0xdc33e0d7772413c4 |+| done
private theorem cost_6_2 : Band 4 56 6 2 :=
  0x60dc421defeef729 |+| 0x60d4a0a162ba6d2e |+| 0x60ccff24d5875a09 |+| 0x6600385ed4046b04 |+| 0x6b337198d290205b |+| 0x7066aad2d12a7a0e |+| 0x7599e40ccfd3781d |+| 0x7acd1d46ce8b1a88 |+| 0x80005680cd51614f |+| 0x85338fbacc264c72 |+| 0x8a66c8f4cb09dbf1 |+| 0x8f9a022ec9fc0fcc |+| 0x94cd3b68c8fce803 |+| 0x9a0074a2c80c6496 |+| 0x9f33addcc72a8585 |+| 0xa466e716c6574ad0 |+| 0xa99a2050c592b477 |+| 0xaecd598ac4dcc27a |+| 0xb40092c4c43574d9 |+| 0xb933cbfec39ccb94 |+| 0xbe670538c312c6ab |+| 0xc39a3e72c297661e |+| 0xc8cd77acc22aa9ed |+| 0xce00b0e6c1cc9218 |+| 0xd333ea20c17d1e9f |+| 0xd867235ac13c4f82 |+| 0xdd9a5c94c10a24c1 |+| 0xe2cd95cec0e69e5c |+| 0xe800cf08c0d1bc53 |+| 0xed340842c0cb7ea6 |+| 0xf267417cc0d3e555 |+| 0xf79a7ab6c0eaf060 |+| 0xfccdb3f0c1109fc7 |+| 0x10200ed2ac144f38a |+| 0x107342664c187eba9 |+| 0x10c675f9ec1d98824 |+| 0x1119a98d8c239c8fb |+| 0x116cdd212c2a8ae2e |+| 0x11c010b4cc32637bd |+| 0x121344486c3b265a8 |+| 0x126677dc0c44d37ef |+| 0x12b9ab6fac4f6ae92 |+| 0x130cdf034c5aec991 |+| 0x13601296ec67588ec |+| 0x13b3462a8c74aeca3 |+| 0x140679be2c82ef4b6 |+| 0x1459ad51cc921a125 |+| 0x14ace0e56ca22f1f0 |+| 0x150014790cb32e717 |+| 0x1553480cacc51809a |+| 0x15a67ba04cd7ebe79 |+| 0x15f9af33ecebaa0b4 |+| done
private theorem cost_6_3 : Band 3 56 6 3 :=
  0x62b6d4577deab9e9 |+| 0x62af3315434205a2 |+| 0x62a791d3089ac831 |+| 0x629ff090cdf50196 |+| 0x687a862cd373c425 |+| 0x6e551bc8d9189870 |+| 0x742fb164dee37e77 |+| 0x7a0a4700e4d4763a |+| 0x7fe4dc9ceaeb7fb9 |+| 0x85bf7238f1289af4 |+| 0x8b9a07d4f78bc7eb |+| 0x91749d70fe15069e |+| 0x974f330d04c4570d |+| 0x9d29c8a90b99b938 |+| 0xa3045e4512952d1f |+| 0xa8def3e119b6b2c2 |+| 0xaeb9897d20fe4a21 |+| 0xb4941f19286bf33c |+| 0xba6eb4b52fffae13 |+| 0xc0494a5137b97aa6 |+| 0xc623dfed3f9958f5 |+| 0xcbfe7589479f4900 |+| 0xd1d90b254fcb4ac7 |+| 0xd7b3a0c1581d5e4a |+| 0xdd8e365d60958389 |+| 0xe368cbf96933ba84 |+| 0xe943619571f8033b |+| 0xef1df7317ae25dae |+| 0xf4f88ccd83f2c9dd |+| 0xfad322698d2947c8 |+| 0x100adb8059685d76f |+| 0x106884da1a00878d2 |+| 0x10c62e33da9b12bf1 |+| 0x1123d78d9b37ff0cc |+| 0x118180e75bd74c763 |+| 0x11df2a411c78fafb6 |+| 0x123cd39add1d0a9c5 |+| 0x129a7cf49dc37b590 |+| 0x12f8264e5e6c4d317 |+| 0x1355cfa81f178025a |+| 0x13b37901dfc514359 |+| 0x1411225ba07509614 |+| 0x146ecbb561275fa8b |+| 0x14cc750f21dc170be |+| 0x152a1e68e2932f8ad |+| 0x1587c7c2a34ca9258 |+| 0x15e5711c640883dbf |+| 0x16431a7624c6bfae2 |+| 0x16a0c3cfe5875c9c1 |+| 0x16fe6d29a64a5aa5c |+| 0x175c1683670fb9cb3 |+| 0x17b9bfdd27d77a0c6 |+| 0x18176936e8a19b695 |+| done
private theorem cost_7_0 : Band 7 54 7 0 :=
  0x51ef24737ab07f49 |+| 0x51e78475d40a7275 |+| 0x51dfe4782d67534d |+| 0x51d8447a86c721d1 |+| 0x51d0a47ce029de01 |+| 0x51c9047f398f87dd |+| 0x51c1648192f81f65 |+| 0x51b9c483ec63a499 |+| 0x51b2248645d21779 |+| 0x51aa84889f437805 |+| 0x51a2e48af8b7c63d |+| 0x519b448d522f0221 |+| 0x5193a48faba92bb1 |+| 0x518c0492052642ed |+| 0x518464945ea647d5 |+| 0x517cc496b8293a69 |+| 0x5175249911af1aa9 |+| 0x516d849b6b37e895 |+| 0x5165e49dc4c3a42d |+| 0x515e44a01e524d71 |+| 0x5156a4a277e3e461 |+| 0x514f04a4d17868fd |+| 0x514764a72b0fdb45 |+| 0x513fc4a984aa3b39 |+| 0x513824abde4788d9 |+| 0x513084ae37e7c425 |+| 0x5128e4b0918aed1d |+| 0x512144b2eb3103c1 |+| 0x5119a4b544da0811 |+| 0x511204b79e85fa0d |+| 0x510a64b9f834d9b5 |+| 0x5102c4bc51e6a709 |+| 0x50fb24beab9b6209 |+| 0x50f384c105530ab5 |+| 0x50ebe4c35f0da10d |+| 0x50e444c5b8cb2511 |+| 0x50dca4c8128b96c1 |+| 0x50d504ca6c4ef61d |+| 0x50cd64ccc6154325 |+| 0x50c5c4cf1fde7dd9 |+| 0x50be24d179aaa639 |+| 0x50b684d3d379bc45 |+| 0x50aee4d62d4bbffd |+| 0x50a744d88720b161 |+| 0x509fa4dae0f89071 |+| 0x509804dd3ad35d2d |+| 0x509064df94b11795 |+| done
private theorem cost_7_1 : Band 6 54 7 1 :=
  0x5cf5c985efacf8a7 |+| 0x5cee297e243774ee |+| 0x603a8941de79621f |+| 0x6386e90598be3cfc |+| 0x66d348c953060585 |+| 0x6a1fa88d0d50bbba |+| 0x6d6c0850c79e5f9b |+| 0x70b8681481eef128 |+| 0x7404c7d83c427061 |+| 0x7751279bf698dd46 |+| 0x7a9d875fb0f237d7 |+| 0x7de9e7236b4e8014 |+| 0x813646e725adb5fd |+| 0x8482a6aae00fd992 |+| 0x87cf066e9a74ead3 |+| 0x8b1b663254dce9c0 |+| 0x8e67c5f60f47d659 |+| 0x91b425b9c9b5b09e |+| 0x9500857d8426788f |+| 0x984ce5413e9a2e2c |+| 0x9b994504f910d175 |+| 0x9ee5a4c8b38a626a |+| 0xa232048c6e06e10b |+| 0xa57e645028864d58 |+| 0xa8cac413e308a751 |+| 0xac1723d79d8deef6 |+| 0xaf63839b58162447 |+| 0xb2afe35f12a14744 |+| 0xb5fc4322cd2f57ed |+| 0xb948a2e687c05642 |+| 0xbc9502aa42544243 |+| 0xbfe1626dfceb1bf0 |+| 0xc32dc231b784e349 |+| 0xc67a21f57221984e |+| 0xc9c681b92cc13aff |+| 0xcd12e17ce763cb5c |+| 0xd05f4140a2094965 |+| 0xd3aba1045cb1b51a |+| 0xd6f800c8175d0e7b |+| 0xda44608bd20b5588 |+| 0xdd90c04f8cbc8a41 |+| 0xe0dd20134770aca6 |+| 0xe4297fd70227bcb7 |+| 0xe775df9abce1ba74 |+| 0xeac23f5e779ea5dd |+| 0xee0e9f22325e7ef2 |+| 0xf15afee5ed2145b3 |+| 0xf4a75ea9a7e6fa20 |+| done
private theorem cost_7_2 : Band 5 54 7 2 :=
  0x68949199740ca176 |+| 0x688cf1cbfb22f371 |+| 0x688551fe823abc42 |+| 0x6f4e4373af1dc6fd |+| 0x761734e8dc0f7614 |+| 0x7ce0265e090fc987 |+| 0x83a917d3361ec156 |+| 0x8a720948633c5d81 |+| 0x913afabd90689e08 |+| 0x9803ec32bda382eb |+| 0x9eccdda7eaed0c2a |+| 0xa595cf1d184539c5 |+| 0xac5ec09245ac0bbc |+| 0xb327b2077321820f |+| 0xb9f0a37ca0a59cbe |+| 0xc0b994f1ce385bc9 |+| 0xc7828666fbd9bf30 |+| 0xce4b77dc2989c6f3 |+| 0xd514695157487312 |+| 0xdbdd5ac68515c38d |+| 0xe2a64c3bb2f1b864 |+| 0xe96f3db0e0dc5197 |+| 0xf0382f260ed58f26 |+| 0xf701209b3cdd7111 |+| 0xfdca12106af3f758 |+| 0x104930385991921fb |+| 0x10b5bf4fac74cf0fa |+| 0x11224e66ff58f6455 |+| 0x118edd7e523e07c0c |+| 0x11fb6c95a5240381f |+| 0x1267fbacf80ae988e |+| 0x12d48ac44af2b9d59 |+| 0x134119db9ddb74680 |+| 0x13ada8f2f0c519403 |+| 0x141a380a43afa85e2 |+| 0x1486c721969b21c1d |+| 0x14f35638e987856b4 |+| 0x155fe5503c74d35a7 |+| 0x15cc74678f630b8f6 |+| 0x1639037ee2522e0a1 |+| 0x16a5929635423aca8 |+| 0x171221ad883331d0b |+| 0x177eb0c4db25131ca |+| 0x17eb3fdc2e17deae5 |+| 0x1857cef3810b9485c |+| 0x18c45e0ad40034a2f |+| 0x1930ed2226f5bf05e |+| 0x199d7c3979ec33ae9 |+| 0x1a0a0b50cce3929d0 |+| done
private theorem cost_7_3 : Band 4 54 7 3 :=
  0x6ddc8375694da164 |+| 0x6dd4e3e242efc913 |+| 0x6dcd444f1c936798 |+| 0x6dc5a4bbf6387cf3 |+| 0x76244e18a4912cba |+| 0x7e82f775530fee3d |+| 0x86e1a0d201b4c17c |+| 0x8f404a2eb07fa677 |+| 0x979ef38b5f709d2e |+| 0x9ffd9ce80e87a5a1 |+| 0xa85c4644bdc4bfd0 |+| 0xb0baefa16d27ebbb |+| 0xb91998fe1cb12962 |+| 0xc178425acc6078c5 |+| 0xc9d6ebb77c35d9e4 |+| 0xd23595142c314cbf |+| 0xda943e70dc52d156 |+| 0xe2f2e7cd8c9a67a9 |+| 0xeb51912a3d080fb8 |+| 0xf3b03a86ed9bc983 |+| 0xfc0ee3e39e55950a |+| 0x1046d8d404f35724d |+| 0x10ccc369d003b614c |+| 0x1152adff9b1676207 |+| 0x11d89895662b9747e |+| 0x125e832b3143198b1 |+| 0x12e46dc0fc5cfcea0 |+| 0x136a5856c7794164b |+| 0x13f042ec9297e6fb2 |+| 0x14762d825db8edad5 |+| 0x14fc181828dc557b4 |+| 0x158202adf4021e64f |+| 0x1607ed43bf2a486a6 |+| 0x168dd7d98a54d38b9 |+| 0x1713c26f5581bfc88 |+| 0x1799ad0520b10d213 |+| 0x181f979aebe2bb95a |+| 0x18a58230b716cb25d |+| 0x192b6cc6824d3bd1c |+| 0x19b1575c4d860d997 |+| 0x1a3741f218c1407ce |+| 0x1abd2c87e3fed47c1 |+| 0x1b43171daf3ec9970 |+| 0x1bc901b37a811fcdb |+| 0x1c4eec4945c5d7202 |+| 0x1cd4d6df110cef8e5 |+| 0x1d5ac174dc5669184 |+| 0x1de0ac0aa7a243bdf |+| 0x1e6696a072f07f7f6 |+| 0x1eec81363e411c5c9 |+| done
private theorem cost_8_0 : Band 8 52 8 0 :=
  0x51c4b4f008e20443 |+| 0x51bd16e5edb8e8e9 |+| 0x51b578dbd292bb3b |+| 0x51addad1b76f7b39 |+| 0x51a63cc79c4f28e3 |+| 0x519e9ebd8131c439 |+| 0x519700b366174d3b |+| 0x518f62a94affc3e9 |+| 0x5187c49f2feb2843 |+| 0x5180269514d97a49 |+| 0x5178888af9cab9fb |+| 0x5170ea80debee759 |+| 0x51694c76c3b60263 |+| 0x5161ae6ca8b00b19 |+| 0x515a10628dad017b |+| 0x5152725872ace589 |+| 0x514ad44e57afb743 |+| 0x514336443cb576a9 |+| 0x513b983a21be23bb |+| 0x5133fa3006c9be79 |+| 0x512c5c25ebd846e3 |+| 0x5124be1bd0e9bcf9 |+| 0x511d2011b5fe20bb |+| 0x511582079b157229 |+| 0x510de3fd802fb143 |+| 0x510645f3654cde09 |+| 0x50fea7e94a6cf87b |+| 0x50f709df2f900099 |+| 0x50ef6bd514b5f663 |+| 0x50e7cdcaf9ded9d9 |+| 0x50e02fc0df0aaafb |+| 0x50d891b6c43969c9 |+| 0x50d0f3aca96b1643 |+| 0x50c955a28e9fb069 |+| 0x50c1b79873d7383b |+| 0x50ba198e5911adb9 |+| 0x50b27b843e4f10e3 |+| 0x50aadd7a238f61b9 |+| 0x50a33f7008d2a03b |+| 0x509ba165ee18cc69 |+| 0x5094035bd361e643 |+| 0x508c6551b8adedc9 |+| 0x5084c7479dfce2fb |+| 0x507d293d834ec5d9 |+| done
private theorem cost_8_1 : Band 7 52 8 1 :=
  0x60e0094763747d34 |+| 0x60d86b28fed721fb |+| 0x64c715e51bbc851e |+| 0x68b5c0a138a4d5ed |+| 0x6ca46b5d55901468 |+| 0x70931619727e408f |+| 0x7481c0d58f6f5a62 |+| 0x78706b91ac6361e1 |+| 0x7c5f164dc95a570c |+| 0x804dc109e65439e3 |+| 0x843c6bc603510a66 |+| 0x882b16822050c895 |+| 0x8c19c13e3d537470 |+| 0x90086bfa5a590df7 |+| 0x93f716b67761952a |+| 0x97e5c172946d0a09 |+| 0x9bd46c2eb17b6c94 |+| 0x9fc316eace8cbccb |+| 0xa3b1c1a6eba0faae |+| 0xa7a06c6308b8263d |+| 0xab8f171f25d23f78 |+| 0xaf7dc1db42ef465f |+| 0xb36c6c97600f3af2 |+| 0xb75b17537d321d31 |+| 0xbb49c20f9a57ed1c |+| 0xbf386ccbb780aab3 |+| 0xc3271787d4ac55f6 |+| 0xc715c243f1daeee5 |+| 0xcb046d000f0c7580 |+| 0xcef317bc2c40e9c7 |+| 0xd2e1c27849784bba |+| 0xd6d06d3466b29b59 |+| 0xdabf17f083efd8a4 |+| 0xdeadc2aca130039b |+| 0xe29c6d68be731c3e |+| 0xe68b1824dbb9228d |+| 0xea79c2e0f9021688 |+| 0xee686d9d164df82f |+| 0xf2571859339cc782 |+| 0xf645c31550ee8481 |+| 0xfa346dd16e432f2c |+| 0xfe23188d8b9ac783 |+| 0x10211c349a8f54d86 |+| 0x106006e05c652c135 |+| 0x109ef18c1e3b32290 |+| done
private theorem cost_8_2 : Band 6 52 8 2 :=
  0x71e236e9e9ffed8f |+| 0x71da9905d7ee680a |+| 0x71d2fb21c5de595b |+| 0x7a31a50c73b4aa60 |+| 0x82904ef721999fc1 |+| 0x8aeef8e1cf8d397e |+| 0x934da2cc7d8f7797 |+| 0x9bac4cb72ba05a0c |+| 0xa40af6a1d9bfe0dd |+| 0xac69a08c87ee0c0a |+| 0xb4c84a77362adb93 |+| 0xbd26f461e4764f78 |+| 0xc5859e4c92d067b9 |+| 0xcde4483741392456 |+| 0xd642f221efb0854f |+| 0xdea19c0c9e368aa4 |+| 0xe70045f74ccb3455 |+| 0xef5eefe1fb6e8262 |+| 0xf7bd99ccaa2074cb |+| 0x1001c43b758e10b90 |+| 0x1087aeda207b046b1 |+| 0x110d9978cb68e262e |+| 0x119384177657aaa07 |+| 0x12196eb621475d23c |+| 0x129f5954cc37f9ecd |+| 0x132543f3772980fba |+| 0x13ab2e92221bf2503 |+| 0x14311930cd0f4dea8 |+| 0x14b703cf780393ca9 |+| 0x153cee6e22f8c3f06 |+| 0x15c2d90ccdeede5bf |+| 0x1648c3ab78e5e30d4 |+| 0x16ceae4a23ddd2045 |+| 0x175498e8ced6ab412 |+| 0x17da838779d06ec3b |+| 0x18606e2624cb1c8c0 |+| 0x18e658c4cfc6b49a1 |+| 0x196c43637ac336ede |+| 0x19f22e0225c0a3877 |+| 0x1a7818a0d0befa66c |+| 0x1afe033f7bbe3b8bd |+| 0x1b83edde26be66f6a |+| 0x1c09d87cd1bf7ca73 |+| 0x1c8fc31b7cc17c9d8 |+| 0x1d15adba27c466d99 |+| 0x1d9b9858d2c83b5b6 |+| done
private theorem cost_8_3 : Band 5 52 8 3 :=
  0x7b9a22b47d5dca97 |+| 0x7b92850abdd81ac6 |+| 0x7b8ae760fe53e1cb |+| 0x7b8349b73ed11fa6 |+| 0x866b1957b1932ddf |+| 0x9152e8f8247b4dd4 |+| 0x9c3ab89897897f85 |+| 0xa72288390abdc2f2 |+| 0xb20a57d97e18181b |+| 0xbcf22779f1987f00 |+| 0xc7d9f71a653ef7a1 |+| 0xd2c1c6bad90b81fe |+| 0xdda9965b4cfe1e17 |+| 0xe89165fbc116cbec |+| 0xf379359c35558b7d |+| 0xfe61053ca9ba5cca |+| 0x10948d4dd1e453fd3 |+| 0x11430a47d92f63498 |+| 0x11f18741e07cd3b19 |+| 0x12a0043be7cca5356 |+| 0x134e8135ef1ed7d4f |+| 0x13fcfe2ff6736b904 |+| 0x14ab7b29fdca60675 |+| 0x1559f8240523b65a2 |+| 0x1608751e0c7f6d68b |+| 0x16b6f21813dd85930 |+| 0x17656f121b3dfed91 |+| 0x1813ec0c22a0d93ae |+| 0x18c269062a0614b87 |+| 0x1970e600316db151c |+| 0x1a1f62fa38d7af06d |+| 0x1acddff440440dd7a |+| 0x1b7c5cee47b2cdc43 |+| 0x1c2ad9e84f23eecc8 |+| 0x1cd956e2569770f09 |+| 0x1d87d3dc5e0d54306 |+| 0x1e3650d66585988bf |+| 0x1ee4cdd06d003e034 |+| 0x1f934aca747d44965 |+| 0x2041c7c47bfcac452 |+| 0x20f044be837e750fb |+| 0x219ec1b88b029ef60 |+| 0x224d3eb2928929f81 |+| 0x22fbbbac9a121615e |+| 0x23aa38a6a19d634f7 |+| 0x2458b5a0a92b11a4c |+| 0x2507329ab0bb2115d |+| done
private theorem cost_8_4 : Band 4 52 8 4 :=
  0x7e1c11b2fa4b854b |+| 0x7e1474438d51ab2e |+| 0x7e0cd6d4205947e7 |+| 0x7e053964b3625b76 |+| 0x7dfd9bf5466ce5db |+| 0x898cc913c26e44c4 |+| 0x951bf6323eb8d979 |+| 0xa0ab2350bb4ca3fa |+| 0xac3a506f3829a447 |+| 0xb7c97d8db54fda60 |+| 0xc358aaac32bf4645 |+| 0xcee7d7cab077e7f6 |+| 0xda7704e92e79bf73 |+| 0xe6063207acc4ccbc |+| 0xf1955f262b590fd1 |+| 0xfd248c44aa3688b2 |+| 0x108b3b963295d375f |+| 0x11442e681a8cd1bd8 |+| 0x11fd213a02886361d |+| 0x12b6140bea888862e |+| 0x136f06ddd28d40c0b |+| 0x1427f9afba968c7b4 |+| 0x14e0ec81a2a46b929 |+| 0x1599df538ab6de06a |+| 0x1652d22572cde3d77 |+| 0x170bc4f75ae97d050 |+| 0x17c4b7c94309a98f5 |+| 0x187daa9b2b2e69766 |+| 0x19369d6d1357bcba3 |+| 0x19ef903efb85a35ac |+| 0x1aa88310e3b81d581 |+| 0x1b6175e2cbef2ab22 |+| 0x1c1a68b4b42acb68f |+| 0x1cd35b869c6aff7c8 |+| 0x1d8c4e5884afc6ecd |+| 0x1e45412a6cf921b9e |+| 0x1efe33fc55470fe3b |+| 0x1fb726ce3d99916a4 |+| 0x207019a025f0a64d9 |+| 0x21290c720e4c4e8da |+| 0x21e1ff43f6ac8a2a7 |+| 0x229af215df1159240 |+| 0x2353e4e7c77abb7a5 |+| 0x240cd7b9afe8b12d6 |+| 0x24c5ca8b985b3a3d3 |+| 0x257ebd5d80d256a9c |+| 0x2637b02f694e06731 |+| 0x26f0a30151ce49992 |+| done
private theorem cost_9_0 : Band 9 50 9 0 :=
  0x519a9a01711c2caf |+| 0x5192fdb08ee2b645 |+| 0x518b615facac2d87 |+| 0x5183c50eca789275 |+| 0x517c28bde847e50f |+| 0x51748c6d061a2555 |+| 0x516cf01c23ef5347 |+| 0x516553cb41c76ee5 |+| 0x515db77a5fa2782f |+| 0x51561b297d806f25 |+| 0x514e7ed89b6153c7 |+| 0x5146e287b9452615 |+| 0x513f4636d72be60f |+| 0x5137a9e5f51593b5 |+| 0x51300d9513022f07 |+| 0x5128714430f1b805 |+| 0x5120d4f34ee42eaf |+| 0x511938a26cd99305 |+| 0x51119c518ad1e507 |+| 0x510a0000a8cd24b5 |+| 0x510263afc6cb520f |+| 0x50fac75ee4cc6d15 |+| 0x50f32b0e02d075c7 |+| 0x50eb8ebd20d76c25 |+| 0x50e3f26c3ee1502f |+| 0x50dc561b5cee21e5 |+| 0x50d4b9ca7afde147 |+| 0x50cd1d7999108e55 |+| 0x50c58128b726290f |+| 0x50bde4d7d53eb175 |+| 0x50b64886f35a2787 |+| 0x50aeac3611788b45 |+| 0x50a70fe52f99dcaf |+| 0x509f73944dbe1bc5 |+| 0x5097d7436be54887 |+| 0x50903af28a0f62f5 |+| 0x50889ea1a83c6b0f |+| 0x50810250c66c60d5 |+| 0x507965ffe49f4447 |+| 0x5071c9af02d51565 |+| 0x506a2d5e210dd42f |+| done
private theorem cost_9_1 : Band 8 50 9 1 :=
  0x656cf0fef0100ff7 |+| 0x6565548f9fbd90b4 |+| 0x69f64a09ccb91d3f |+| 0x6e873f83f9b79776 |+| 0x731834fe26b8ff59 |+| 0x77a92a7853bd54e8 |+| 0x7c3a1ff280c49823 |+| 0x80cb156cadcec90a |+| 0x855c0ae6dadbe79d |+| 0x89ed006107ebf3dc |+| 0x8e7df5db34feedc7 |+| 0x930eeb556214d55e |+| 0x979fe0cf8f2daaa1 |+| 0x9c30d649bc496d90 |+| 0xa0c1cbc3e9681e2b |+| 0xa552c13e1689bc72 |+| 0xa9e3b6b843ae4865 |+| 0xae74ac3270d5c204 |+| 0xb305a1ac9e00294f |+| 0xb7969726cb2d7e46 |+| 0xbc278ca0f85dc0e9 |+| 0xc0b8821b2590f138 |+| 0xc549779552c70f33 |+| 0xc9da6d0f80001ada |+| 0xce6b6289ad3c142d |+| 0xd2fc5803da7afb2c |+| 0xd78d4d7e07bccfd7 |+| 0xdc1e42f83501922e |+| 0xe0af387262494231 |+| 0xe5402dec8f93dfe0 |+| 0xe9d12366bce16b3b |+| 0xee6218e0ea31e442 |+| 0xf2f30e5b17854af5 |+| 0xf78403d544db9f54 |+| 0xfc14f94f7234e15f |+| 0x100a5eec99f911116 |+| 0x10536e443ccf02e79 |+| 0x109c7d9bdfa523988 |+| 0x10e58cf3827b73243 |+| 0x112e9c4b2551f18aa |+| 0x1177aba2c8289ecbd |+| 0x11c0bafa6aff7ae7c |+| done
private theorem cost_9_2 : Band 7 50 9 2 :=
  0x7cc5fc09febbfe82 |+| 0x7cbe5fd500f554f3 |+| 0x7cb6c3a00330223a |+| 0x86ab25c5df6c6cff |+| 0x909f87ebbbb75c20 |+| 0x9a93ea119810ef9d |+| 0xa4884c3774792776 |+| 0xae7cae5d50f003ab |+| 0xb87110832d75843c |+| 0xc26572a90a09a929 |+| 0xcc59d4cee6ac7272 |+| 0xd64e36f4c35de017 |+| 0xe042991aa01df218 |+| 0xea36fb407ceca875 |+| 0xf42b5d6659ca032e |+| 0xfe1fbf8c36b60243 |+| 0x1081421b213b0a5b4 |+| 0x1120883d7f0b9ed81 |+| 0x11bfce5fdcdd1d9aa |+| 0x125f14823aaf86a2f |+| 0x12fe5aa49882d9f10 |+| 0x139da0c6f6571784d |+| 0x143ce6e9542c3f5e6 |+| 0x14dc2d0bb202517db |+| 0x157b732e0fd94de2c |+| 0x161ab9506db1348d9 |+| 0x16b9ff72cb8a057e2 |+| 0x175945952963c0b47 |+| 0x17f88bb7873e66308 |+| 0x1897d1d9e519f5f25 |+| 0x193717fc42f66ff9e |+| 0x19d65e1ea0d3d4473 |+| 0x1a75a440feb222da4 |+| 0x1b14ea635c915bb31 |+| 0x1bb43085ba717ed1a |+| 0x1c5376a818528c35f |+| 0x1cf2bcca763483e00 |+| 0x1d9202ecd41765cfd |+| 0x1e31490f31fb32056 |+| 0x1ed08f318fdfe880b |+| 0x1f6fd553edc58941c |+| 0x200f1b764bac14489 |+| 0x20ae6198a99389952 |+| done
private theorem cost_9_3 : Band 6 50 9 3 :=
  0x8be159eddb51b718 |+| 0x8bd9bdf33016e33d |+| 0x8bd221f884dd8638 |+| 0x8bca85fdd9a5a009 |+| 0x993b7ba7be43c02a |+| 0xa6ac7151a307f207 |+| 0xb41d66fb87f235a0 |+| 0xc18e5ca56d028af5 |+| 0xceff524f5238f206 |+| 0xdc7047f937956ad3 |+| 0xe9e13da31d17f55c |+| 0xf752334d02c091a1 |+| 0x104c328f6e88f3fa2 |+| 0x112341ea0ce83ff5f |+| 0x11fa5144ab49ed0d8 |+| 0x12d1609f49adfb40d |+| 0x13a86ff9e8146a8fe |+| 0x147f7f54867d3afab |+| 0x15568eaf24e86c814 |+| 0x162d9e09c355ff239 |+| 0x1704ad6461c5f2e1a |+| 0x17dbbcbf003847bb7 |+| 0x18b2cc199eacfdb10 |+| 0x1989db743d2414c25 |+| 0x1a60eacedb9d8cef6 |+| 0x1b37fa297a1966383 |+| 0x1c0f09841897a09cc |+| 0x1ce618deb7183c1d1 |+| 0x1dbd2839559b38b92 |+| 0x1e943793f4209670f |+| 0x1f6b46ee92a855448 |+| 0x2042564931327533d |+| 0x211965a3cfbef63ee |+| 0x21f074fe6e4dd865b |+| 0x22c784590cdf1ba84 |+| 0x239e93b3ab72c0069 |+| 0x2475a30e4a08c580a |+| 0x254cb268e8a12c167 |+| 0x2623c1c3873bf3c80 |+| 0x26fad11e25d91c955 |+| 0x27d1e078c478a67e6 |+| 0x28a8efd3631a91833 |+| 0x297fff2e01bedda3c |+| 0x2a570e88a0658ae01 |+| done
private theorem cost_9_4 : Band 5 50 9 4 :=
  0x92bf060f6227e346 |+| 0x92b76a4f0978e51f |+| 0x92afce8eb0cb5dce |+| 0x92a832ce581f4d53 |+| 0x92a0970dff74b3ae |+| 0xa1a7460c8cec5fc7 |+| 0xb0adf50b1aad41ac |+| 0xbfb4a409a8b7595d |+| 0xcebb5308370aa6da |+| 0xddc20206c5a72a23 |+| 0xecc8b105548ce338 |+| 0xfbcf6003e3bbd219 |+| 0x10ad60f027333f6c6 |+| 0x119dcbe0102f5513f |+| 0x128e36cff92ffe184 |+| 0x137ea1bfe2353a795 |+| 0x146f0cafcb3f0a372 |+| 0x155f779fb44d6d51b |+| 0x164fe28f9d6063c90 |+| 0x17404d7f8677ed9d1 |+| 0x1830b86f6f940acde |+| 0x1921235f58b4bb5b7 |+| 0x1a118e4f41d9ff45c |+| 0x1b01f93f2b03d68cd |+| 0x1bf2642f14324130a |+| 0x1ce2cf1efd653f313 |+| 0x1dd33a0ee69cd08e8 |+| 0x1ec3a4fecfd8f5489 |+| 0x1fb40feeb919ad5f6 |+| 0x20a47adea25ef8d2f |+| 0x2194e5ce8ba8d7a34 |+| 0x228550be74f749d05 |+| 0x2375bbae5e4a4f5a2 |+| 0x2466269e47a1e840b |+| 0x2556918e30fe14840 |+| 0x2646fc7e1a5ed4241 |+| 0x2737676e03c42720e |+| 0x2827d25ded2e0d7a7 |+| 0x29183d4dd69c8730c |+| 0x2a08a83dc00f9443d |+| 0x2af9132da98734b3a |+| 0x2be97e1d930368803 |+| 0x2cd9e90d7c842fa98 |+| 0x2dca53fd66098a2f9 |+| 0x2ebabeed4f9378126 |+| done
private theorem cost_10_0 : Band 10 47 10 0 :=
  0x51703d7b0ca454fb |+| 0x5168a31db5e7d00b |+| 0x516108c05f2e38c7 |+| 0x51596e6308778f2f |+| 0x5151d405b1c3d343 |+| 0x514a39a85b130503 |+| 0x51429f4b0465246f |+| 0x513b04edadba3187 |+| 0x51336a9057122c4b |+| 0x512bd033006d14bb |+| 0x512435d5a9caead7 |+| 0x511c9b78532bae9f |+| 0x5115011afc8f6013 |+| 0x510d66bda5f5ff33 |+| 0x5105cc604f5f8bff |+| 0x50fe3202f8cc0677 |+| 0x50f697a5a23b6e9b |+| 0x50eefd484badc46b |+| 0x50e762eaf52307e7 |+| 0x50dfc88d9e9b390f |+| 0x50d82e30481657e3 |+| 0x50d093d2f1946463 |+| 0x50c8f9759b155e8f |+| 0x50c15f1844994667 |+| 0x50b9c4baee201beb |+| 0x50b22a5d97a9df1b |+| 0x50aa900041368ff7 |+| 0x50a2f5a2eac62e7f |+| 0x509b5b459458bab3 |+| 0x5093c0e83dee3493 |+| 0x508c268ae7869c1f |+| 0x50848c2d9121f157 |+| 0x507cf1d03ac0343b |+| 0x50755772e46164cb |+| 0x506dbd158e058307 |+| 0x506622b837ac8eef |+| 0x505e885ae1568883 |+| done
private theorem cost_10_1 : Band 9 47 10 1 :=
  0x6a9bd5c71f7b40c6 |+| 0x6a943b413600ea03 |+| 0x6fc77bb3c59fec80 |+| 0x74fabc265541dca9 |+| 0x7a2dfc98e4e6ba7e |+| 0x7f613d0b748e85ff |+| 0x84947d7e04393f2c |+| 0x89c7bdf093e6e605 |+| 0x8efafe6323977a8a |+| 0x942e3ed5b34afcbb |+| 0x99617f4843016c98 |+| 0x9e94bfbad2baca21 |+| 0xa3c8002d62771556 |+| 0xa8fb409ff2364e37 |+| 0xae2e811281f874c4 |+| 0xb361c18511bd88fd |+| 0xb89501f7a1858ae2 |+| 0xbdc8426a31507a73 |+| 0xc2fb82dcc11e57b0 |+| 0xc82ec34f50ef2299 |+| 0xcd6203c1e0c2db2e |+| 0xd29544347099816f |+| 0xd7c884a70073155c |+| 0xdcfbc519904f96f5 |+| 0xe22f058c202f063a |+| 0xe76245feb011632b |+| 0xec9586713ff6adc8 |+| 0xf1c8c6e3cfdee611 |+| 0xf6fc07565fca0c06 |+| 0xfc2f47c8efb81fa7 |+| 0x10162883b7fa920f4 |+| 0x10695c8ae0f9d0fed |+| 0x10bc909209f93ec92 |+| 0x110fc49932f8db6e3 |+| 0x1162f8a05bf8a6ee0 |+| 0x11b62ca784f8a1489 |+| 0x120960aeadf8ca7de |+| 0x125c94b5d6f9228df |+| done
private theorem cost_10_2 : Band 8 47 10 2 :=
  0x893f215b6cf2978d |+| 0x8937870fd604167e |+| 0x892fecc43f170c45 |+| 0x94ba075f9c469d54 |+| 0xa04421faf984d2bf |+| 0xabce3c9656d1ac86 |+| 0xb7585731b42d2aa9 |+| 0xc2e271cd11974d28 |+| 0xce6c8c686f101403 |+| 0xd9f6a703cc977f3a |+| 0xe580c19f2a2d8ecd |+| 0xf10adc3a87d242bc |+| 0xfc94f6d5e5859b07 |+| 0x1081f1171434797ae |+| 0x113a92c0ca11838b1 |+| 0x11f3346a7fef77e10 |+| 0x12abd61435ce567cb |+| 0x136477bdebae1f5e2 |+| 0x141d1967a18ed2855 |+| 0x14d5bb1157706ff24 |+| 0x158e5cbb0d52f7a4f |+| 0x1646fe64c336699d6 |+| 0x16ffa00e791ac5db9 |+| 0x17b841b82f000c5f8 |+| 0x1870e361e4e63d293 |+| 0x1929850b9acd5838a |+| 0x19e226b550b55d8dd |+| 0x1a9ac85f069e4d28c |+| 0x1b536a08bc8827097 |+| 0x1c0c0bb27272eb2fe |+| 0x1cc4ad5c285e999c1 |+| 0x1d7d4f05de4b324e0 |+| 0x1e35f0af9438b545b |+| 0x1eee92594a2722832 |+| 0x1fa7340300167a065 |+| 0x205fd5acb606bbcf4 |+| 0x211877566bf7e7ddf |+| 0x21d1190021e9fe326 |+| 0x2289baa9d7dcfecc9 |+| done
private theorem cost_10_3 : Band 7 47 10 3 :=
  0x9eb154ca6e915d8d |+| 0x9ea9bab92a2eb232 |+| 0x9ea220a7e5cd7dad |+| 0x9e9a8696a16dbffe |+| 0xae94a2844a753e91 |+| 0xbe8ebe71f3a2cee0 |+| 0xce88da5f9cf670eb |+| 0xde82f64d467024b2 |+| 0xee7d123af00fea35 |+| 0xfe772e2899d5c174 |+| 0x10e714a1643c1aa6f |+| 0x11e6b6603edd3a526 |+| 0x12e6581f1980bb199 |+| 0x13e5f9ddf4269cfc8 |+| 0x14e59b9ccecedffb3 |+| 0x15e53d5ba9798415a |+| 0x16e4df1a8426894bd |+| 0x17e480d95ed5ef9dc |+| 0x18e422983987b70b7 |+| 0x19e3c457143bdf94e |+| 0x1ae36615eef2693a1 |+| 0x1be307d4c9ab53fb0 |+| 0x1ce2a993a4669fd7b |+| 0x1de24b527f244cd02 |+| 0x1ee1ed1159e45ae45 |+| 0x1fe18ed034a6ca144 |+| 0x20e1308f0f6b9a5ff |+| 0x21e0d24dea32cbc76 |+| 0x22e0740cc4fc5e4a9 |+| 0x23e015cb9fc851e98 |+| 0x24dfb78a7a96a6a43 |+| 0x25df594955675c7aa |+| 0x26defb08303a736cd |+| 0x27de9cc70b0feb7ac |+| 0x28de3e85e5e7c4a47 |+| 0x29dde044c0c1fee9e |+| 0x2add82039b9e9a4b1 |+| 0x2bdd23c2767d96c80 |+| 0x2cdcc581515ef460b |+| 0x2ddc67402c42b3152 |+| done
private theorem cost_10_4 : Band 6 47 10 4 :=
  0xaaf26af5245007a1 |+| 0xaaead11e327931fa |+| 0xaae3374740a3d329 |+| 0xaadb9d704ecfeb2e |+| 0xaad403995cfd7a09 |+| 0xbd5746fb177ae48c |+| 0xcfda8a5cd24184db |+| 0xe25dcdbe8d515af6 |+| 0xf4e1112048aa66dd |+| 0x107645482044ca890 |+| 0x119e797e3c038200f |+| 0x12c6adb457c6ccd5a |+| 0x13eee1ea738eab071 |+| 0x151716208f5b1c954 |+| 0x163f4a56ab2c21803 |+| 0x17677e8cc701b9c7e |+| 0x188fb2c2e2dbe56c5 |+| 0x19b7e6f8febaa46d8 |+| 0x1ae01b2f1a9df6cb7 |+| 0x1c084f653685dc862 |+| 0x1d30839b5272559d9 |+| 0x1e58b7d16e636211c |+| 0x1f80ec078a5901e2b |+| 0x20a9203da65335106 |+| 0x21d15473c251fb9ad |+| 0x22f988a9de5555820 |+| 0x2421bcdffa5d42c5f |+| 0x2549f1161669c366a |+| 0x2672254c327ad7641 |+| 0x279a59824e907ebe4 |+| 0x28c28db86aaab9753 |+| 0x29eac1ee86c98788e |+| 0x2b12f624a2ece8f95 |+| 0x2c3b2a5abf14ddc68 |+| 0x2d635e90db4165f07 |+| 0x2e8b92c6f77281772 |+| 0x2fb3c6fd13a8305a9 |+| 0x30dbfb332fe2729ac |+| 0x32042f694c214837b |+| 0x332c639f6864b1316 |+| 0x345497d584acad87d |+| done
private theorem cost_10_5 : Band 5 47 10 5 :=
  0xae1bba864e389725 |+| 0xae1420e9aeed9732 |+| 0xae0c874d0fa40e15 |+| 0xae04edb0705bfbce |+| 0xadfd5413d115605d |+| 0xadf5ba7731d03bc2 |+| 0xc1205cc41d026fe9 |+| 0xd44aff1108acb49c |+| 0xe775a15df4cf09db |+| 0xfaa043aae1696fa6 |+| 0x10dcae5f7ce7be5fd |+| 0x120f58844bc066ce0 |+| 0x134202a91aa09044f |+| 0x1474accde9883ac4a |+| 0x15a756f2b877664d1 |+| 0x16da0117876e12de4 |+| 0x180cab3c566c40783 |+| 0x193f55612571ef1ae |+| 0x1a71ff85f47f1ec65 |+| 0x1ba4a9aac393cf7a8 |+| 0x1cd753cf92b001377 |+| 0x1e09fdf461d3b3fd2 |+| 0x1f3ca81930fee7cb9 |+| 0x206f523e00319ca2c |+| 0x21a1fc62cf6bd282b |+| 0x22d4a6879ead896b6 |+| 0x240750ac6df6c15cd |+| 0x2539fad13d477a570 |+| 0x266ca4f60c9fb459f |+| 0x279f4f1adbff6f65a |+| 0x28d1f93fab66ab7a1 |+| 0x2a04a3647ad568974 |+| 0x2b374d894a4ba6bd3 |+| 0x2c69f7ae19c965ebe |+| 0x2d9ca1d2e94ea6235 |+| 0x2ecf4bf7b8db67638 |+| 0x3001f61c886fa9ac7 |+| 0x3134a041580b6cfe2 |+| 0x32674a6627aeb1589 |+| 0x3399f48af75976bbc |+| 0x34cc9eafc70bbd27b |+| 0x35ff48d496c5849c6 |+| done
private theorem cost_11_0 : Band 11 43 11 0 :=
  0x51462b2d1a903a6d |+| 0x513e9288fcc35a6d |+| 0x5136f9e4def96819 |+| 0x512f6140c1326371 |+| 0x5127c89ca36e4c75 |+| 0x51202ff885ad2325 |+| 0x5118975467eee781 |+| 0x5110feb04a339989 |+| 0x5109660c2c7b393d |+| 0x5101cd680ec5c69d |+| 0x50fa34c3f11341a9 |+| 0x50f29c1fd363aa61 |+| 0x50eb037bb5b700c5 |+| 0x50e36ad7980d44d5 |+| 0x50dbd2337a667691 |+| 0x50d4398f5cc295f9 |+| 0x50cca0eb3f21a30d |+| 0x50c5084721839dcd |+| 0x50bd6fa303e88639 |+| 0x50b5d6fee6505c51 |+| 0x50ae3e5ac8bb2015 |+| 0x50a6a5b6ab28d185 |+| 0x509f0d128d9970a1 |+| 0x5097746e700cfd69 |+| 0x508fdbca528377dd |+| 0x5088432634fcdffd |+| 0x5080aa82177935c9 |+| 0x507911ddf9f87941 |+| 0x50717939dc7aaa65 |+| 0x5069e095beffc935 |+| 0x506247f1a187d5b1 |+| 0x505aaf4d8412cfd9 |+| done
private theorem cost_11_1 : Band 10 43 11 1 :=
  0x706d58290015997f |+| 0x7065bf522ae61eb2 |+| 0x763b4a82ca9b4a97 |+| 0x7c10d5b36a536428 |+| 0x81e660e40a0e6b65 |+| 0x87bbec14a9cc604e |+| 0x8d917745498d42e3 |+| 0x93670275e9511324 |+| 0x993c8da68917d111 |+| 0x9f1218d728e17caa |+| 0xa4e7a407c8ae15ef |+| 0xaabd2f38687d9ce0 |+| 0xb092ba690850117d |+| 0xb6684599a82573c6 |+| 0xbc3dd0ca47fdc3bb |+| 0xc2135bfae7d9015c |+| 0xc7e8e72b87b72ca9 |+| 0xcdbe725c279845a2 |+| 0xd393fd8cc77c4c47 |+| 0xd96988bd67634098 |+| 0xdf3f13ee074d2295 |+| 0xe5149f1ea739f23e |+| 0xeaea2a4f4729af93 |+| 0xf0bfb57fe71c5a94 |+| 0xf69540b08711f341 |+| 0xfc6acbe1270a799a |+| 0x102405711c705ed9f |+| 0x10815e24267044f50 |+| 0x10deb6d7307059ead |+| 0x113c0f8a3a709dbb6 |+| 0x1199683d44711066b |+| 0x11f6c0f04e71b1ecc |+| 0x125419a35872824d9 |+| done
private theorem cost_11_2 : Band 9 43 11 2 :=
  0x974e5c20124d0f26 |+| 0x9746c3838fa96a0d |+| 0x973f2ae70d073bca |+| 0xa45efdbd989cc699 |+| 0xb17ed0942440f5c4 |+| 0xbe9ea36aaff3c94b |+| 0xcbbe76413bb5412e |+| 0xd8de4917c7855d6d |+| 0xe5fe1bee53641e08 |+| 0xf31deec4df5182ff |+| 0x1003dc19b6b4d8c52 |+| 0x10d5d9471f7583a01 |+| 0x11a7d674883718c0c |+| 0x1279d3a1f0f998273 |+| 0x134bd0cf59bd01d36 |+| 0x141dcdfcc28155c55 |+| 0x14efcb2a2b4693fd0 |+| 0x15c1c857940cbc7a7 |+| 0x1693c584fcd3cf3da |+| 0x1765c2b2659bcc469 |+| 0x1837bfdfce64b3954 |+| 0x1909bd0d372e8529b |+| 0x19dbba3a9ff94103e |+| 0x1aadb76808c4e723d |+| 0x1b7fb495719177898 |+| 0x1c51b1c2da5ef234f |+| 0x1d23aef0432d57262 |+| 0x1df5ac1dabfca65d1 |+| 0x1ec7a94b14ccdfd9c |+| 0x1f99a6787d9e039c3 |+| 0x206ba3a5e67011a46 |+| 0x213da0d34f4309f25 |+| 0x220f9e00b816ec860 |+| 0x22e19b2e20ebb95f7 |+| done
private theorem cost_11_3 : Band 8 43 11 3 :=
  0xb40add44e40fe104 |+| 0xb40344e2b3f8119f |+| 0xb3fbac8083e1b910 |+| 0xb3f4141e53ccd757 |+| 0xc67756156eb067d2 |+| 0xd8fa980c89ba0a09 |+| 0xeb7dda03a4e9bdfc |+| 0xfe011bfac03f83ab |+| 0x110845df1dbbb5b16 |+| 0x123079fe8f75d443d |+| 0x1358ae1e013253f20 |+| 0x1480e23d72f134bbf |+| 0x15a9165ce4b276a1a |+| 0x16d14a7c567619a31 |+| 0x17f97e9bc83c1dc04 |+| 0x1921b2bb3a0482f93 |+| 0x1a49e6daabcf494de |+| 0x1b721afa1d9c70be5 |+| 0x1c9a4f198f6bf94a8 |+| 0x1dc28339013de2f27 |+| 0x1eeab75873122db62 |+| 0x2012eb77e4e8d9959 |+| 0x213b1f9756c1e690c |+| 0x226353b6c89d54a7b |+| 0x238b87d63a7b23da6 |+| 0x24b3bbf5ac5b5428d |+| 0x25dbf0151e3de5930 |+| 0x270424349022d818f |+| 0x282c5854020a2bbaa |+| 0x29548c7373f3e0781 |+| 0x2a7cc092e5dff6514 |+| 0x2ba4f4b257ce6d463 |+| 0x2ccd28d1c9bf4556e |+| 0x2df55cf13bb27e835 |+| 0x2f1d9110ada818cb8 |+| done
private theorem cost_11_4 : Band 7 43 11 4 :=
  0xc6a2d5f498f84f42 |+| 0xc69b3dccbb6c5591 |+| 0xc693a5a4dde1d2b6 |+| 0xc68c0d7d0058c6b1 |+| 0xc684755522d13182 |+| 0xdc844cdfb7c70de5 |+| 0xf284246a4d062014 |+| 0x10883fbf4e28e680f |+| 0x11e83d37f785fe5d6 |+| 0x13483ab0a0e7a9969 |+| 0x14a838294a4de82c8 |+| 0x160835a1f3b8ba1f3 |+| 0x1768331a9d281f6ea |+| 0x18c83093469c181ad |+| 0x1a282e0bf014a423c |+| 0x1b882b849991c3897 |+| 0x1ce828fd4313764be |+| 0x1e482675ec99bc6b1 |+| 0x1fa823ee962495e70 |+| 0x210821673fb402bfb |+| 0x22681edfe94802f52 |+| 0x23c81c5892e096875 |+| 0x252819d13c7dbd764 |+| 0x26881749e61f77c1f |+| 0x27e814c28fc5c56a6 |+| 0x2948123b3970a66f9 |+| 0x2aa80fb3e3201ad18 |+| 0x2c080d2c8cd422903 |+| 0x2d680aa5368cbdaba |+| 0x2ec8081de049ec23d |+| 0x302805968a0badf8c |+| 0x3188030f33d2032a7 |+| 0x32e80087dd9cebb8e |+| 0x3447fe00876c67a41 |+| 0x35a7fb79314076ec0 |+| 0x3707f8f1db191990b |+| done
private theorem cost_11_5 : Band 6 43 11 5 :=
  0xcf1640f44c4c3814 |+| 0xcf0ea906c14c1417 |+| 0xcf071119364d66f0 |+| 0xceff792bab50309f |+| 0xcef7e13e20547124 |+| 0xcef04950955a287f |+| 0xe685dbee1fc5519e |+| 0xfe1b6e8baaa88b49 |+| 0x115b101293603d580 |+| 0x12d4693c6c1d73043 |+| 0x144dc26644e229b92 |+| 0x15c71b901dae6176d |+| 0x174074b9f6821a3d4 |+| 0x18b9cde3cf5d540c7 |+| 0x1a33270da8400ee46 |+| 0x1bac8037812a4ac51 |+| 0x1d25d9615a1c07ae8 |+| 0x1e9f328b331545a0b |+| 0x20188bb50c16049ba |+| 0x2191e4dee51e449f5 |+| 0x230b3e08be2e05abc |+| 0x24849732974547c0f |+| 0x25fdf05c70640adee |+| 0x27774986498a4f059 |+| 0x28f0a2b022b814350 |+| 0x2a69fbd9fbed5a6d3 |+| 0x2be35503d52a21ae2 |+| 0x2d5cae2dae6e69f7d |+| 0x2ed6075787ba334a4 |+| 0x304f6081610d7da57 |+| 0x31c8b9ab3a6849096 |+| 0x334212d513ca95761 |+| 0x34bb6bfeed3462eb8 |+| 0x3634c528c6a5b169b |+| 0x37ae1e52a01e80f0a |+| 0x3927777c799ed1805 |+| 0x3aa0d0a65326a318c |+| done
private theorem cost_12_0 : Band 12 39 12 0 :=
  0x511be1a3c36f060b |+| 0x51144af3311f1785 |+| 0x510cb4429ed216ab |+| 0x51051d920c88037d |+| 0x50fd86e17a40ddfb |+| 0x50f5f030e7fca625 |+| 0x50ee598055bb5bfb |+| 0x50e6c2cfc37cff7d |+| 0x50df2c1f314190ab |+| 0x50d7956e9f090f85 |+| 0x50cffebe0cd37c0b |+| 0x50c8680d7aa0d63d |+| 0x50c0d15ce8711e1b |+| 0x50b93aac564453a5 |+| 0x50b1a3fbc41a76db |+| 0x50aa0d4b31f387bd |+| 0x50a2769a9fcf864b |+| 0x509adfea0dae7285 |+| 0x509349397b904c6b |+| 0x508bb288e97513fd |+| 0x50841bd8575cc93b |+| 0x507c8527c5476c25 |+| 0x5074ee773334fcbb |+| 0x506d57c6a1257afd |+| 0x5065c1160f18e6eb |+| 0x505e2a657d0f4085 |+| 0x505693b4eb0887cb |+| done
private theorem cost_12_1 : Band 11 39 12 1 :=
  0x76e0e1f7eb247690 |+| 0x76d94b0a7ccd2443 |+| 0x7d5121337f25c61a |+| 0x83c8f75c8181559d |+| 0x8a40cd8583dfd2cc |+| 0x90b8a3ae86413da7 |+| 0x973079d788a5962e |+| 0x9da850008b0cdc61 |+| 0xa42026298d771040 |+| 0xaa97fc528fe431cb |+| 0xb10fd27b92544102 |+| 0xb787a8a494c73de5 |+| 0xbdff7ecd973d2874 |+| 0xc47754f699b600af |+| 0xcaef2b1f9c31c696 |+| 0xd16701489eb07a29 |+| 0xd7ded771a1321b68 |+| 0xde56ad9aa3b6aa53 |+| 0xe4ce83c3a63e26ea |+| 0xeb4659eca8c8912d |+| 0xf1be3015ab55e91c |+| 0xf836063eade62eb7 |+| 0xfeaddc67b07961fe |+| 0x10525b290b30f82f1 |+| 0x10b9d88b9b5a89190 |+| 0x112155ee2b8448ddb |+| 0x1188d350bbae377d2 |+| 0x11f050b34bd854f75 |+| done
private theorem cost_12_2 : Band 10 39 12 2 :=
  0xa6f3017278c6f523 |+| 0xa6eb6abf5cfb788a |+| 0xa6e3d40c413172c7 |+| 0xb5995f584dba43e0 |+| 0xc44eeaa45a51b955 |+| 0xd30475f066f7d326 |+| 0xe1ba013c73ac9153 |+| 0xf06f8c88806ff3dc |+| 0xff2517d48d41fac1 |+| 0x10ddaa3209a22a602 |+| 0x11c902e6ca711f59f |+| 0x12b45b9b8b40fe998 |+| 0x139fb4504c11c81ed |+| 0x148b0d050ce37be9e |+| 0x157665b9cdb619fab |+| 0x1661be6e8e89a2514 |+| 0x174d17234f5e14ed9 |+| 0x18386fd8103371cfa |+| 0x1923c88cd109b8f77 |+| 0x1a0f214191e0ea650 |+| 0x1afa79f652b906185 |+| 0x1be5d2ab13920c116 |+| 0x1cd12b5fd46bfc503 |+| 0x1dbc84149546d6d4c |+| 0x1ea7dcc956229b9f1 |+| 0x1f93357e16ff4aaf2 |+| 0x207e8e32d7dce404f |+| 0x2169e6e798bb67a08 |+| 0x22553f9c599ad581d |+| done
private theorem cost_12_3 : Band 9 39 12 3 :=
  0xcbed33bef67f04bb |+| 0xcbe59d462d3f5dd6 |+| 0xcbde06cd64012dc7 |+| 0xcbd670549ac4748e |+| 0xe0e2d88f7a11637b |+| 0xf5ef40ca59846424 |+| 0x10afba905391d7689 |+| 0x12008114018dc9aaa |+| 0x13514797af8c1d087 |+| 0x14a20e1b5d8cd1820 |+| 0x15f2d49f0b8fe7175 |+| 0x17439b22b9955dc86 |+| 0x189461a6679d35953 |+| 0x19e5282a15a76e7dc |+| 0x1b35eeadc3b408821 |+| 0x1c86b53171c303a22 |+| 0x1dd77bb51fd45fddf |+| 0x1f284238cde81d358 |+| 0x207908bc7bfe3ba8d |+| 0x21c9cf402a16bb37e |+| 0x231a95c3d8319be2b |+| 0x246b5c47864edda94 |+| 0x25bc22cb346e808b9 |+| 0x270ce94ee2908489a |+| 0x285dafd290b4e9a37 |+| 0x29ae76563edbafd90 |+| 0x2aff3cd9ed04d72a5 |+| 0x2c50035d9b305f976 |+| 0x2da0c9e1495e49203 |+| 0x2ef19064f78e93c4c |+| done
private theorem cost_12_4 : Band 8 39 12 4 :=
  0xe5cf72b6ab88b0cf |+| 0xe5c7dc7834d4df9e |+| 0xe5c04639be228543 |+| 0xe5b8affb4771a1be |+| 0xe5b119bcd0c2350f |+| 0xff2d85aa92bdcfdc |+| 0x118a9f1985502a075 |+| 0x132265d861790a6da |+| 0x14ba2c973da67e30b |+| 0x1651f35619d885508 |+| 0x17e9ba14f60f1fcd1 |+| 0x198180d3d24a4da66 |+| 0x1b194792ae8a0edc7 |+| 0x1cb10e518ace636f4 |+| 0x1e48d51067174b5ed |+| 0x1fe09bcf4364c6ab2 |+| 0x2178628e1fb6d5543 |+| 0x2310294cfc0d775a0 |+| 0x24a7f00bd868acbc9 |+| 0x263fb6cab4c8757be |+| 0x27d77d89912cd197f |+| 0x296f44486d95c110c |+| 0x2b070b074a0343e65 |+| 0x2c9ed1c626755a18a |+| 0x2e36988502ec03a7b |+| 0x2fce5f43df6740938 |+| 0x31662602bbe710dc1 |+| 0x32fdecc1986b74816 |+| 0x3495b38074f46b837 |+| 0x362d7a3f5181f5e24 |+| 0x37c540fe2e14139dd |+| done
private theorem cost_12_5 : Band 7 39 12 5 :=
  0xf499b8a4fb706bdb |+| 0xf49222a0d748705e |+| 0xf48a8c9cb321ebb7 |+| 0xf482f6988efcdde6 |+| 0xf47b60946ad946eb |+| 0xf473ca9046b726c6 |+| 0x1107960018beab617 |+| 0x12c7ef572d19655f4 |+| 0x148848ae417ba065d |+| 0x1648a20555e55c752 |+| 0x1808fb5c6a56998d3 |+| 0x19c954b37ecf57ae0 |+| 0x1b89ae0a934f96d79 |+| 0x1d4a0761a7d75709e |+| 0x1f0a60b8bc669844f |+| 0x20caba0fd0fd5a88c |+| 0x228b1366e59b9dd55 |+| 0x244b6cbdfa41622aa |+| 0x260bc6150eeea788b |+| 0x27cc1f6c23a36def8 |+| 0x298c78c3385fb55f1 |+| 0x2b4cd21a4d237dd76 |+| 0x2d0d2b7161eec7587 |+| 0x2ecd84c876c191e24 |+| 0x308dde1f8b9bdd74d |+| 0x324e3776a07daa102 |+| 0x340e90cdb566f7b43 |+| 0x35ceea24ca57c6610 |+| 0x378f437bdf5016169 |+| 0x394f9cd2f44fe6d4e |+| 0x3b0ff62a0957389bf |+| 0x3cd04f811e660b6bc |+| done
private theorem cost_12_6 : Band 6 39 12 6 :=
  0xf86a6d89ffe11683 |+| 0xf862d7c02e44f0ba |+| 0xf85b41f65caa41c7 |+| 0xf853ac2c8b1109aa |+| 0xf84c1662b9794863 |+| 0xf8448098e7e2fdf2 |+| 0xf83ceacf164e2a57 |+| 0x114e9e0e9d8e3d618 |+| 0x13196d7049c2c23d5 |+| 0x14e43cd1f6027138e |+| 0x16af0c33a24d4a543 |+| 0x1879db954ea34d8f4 |+| 0x1a44aaf6fb047aea1 |+| 0x1c0f7a58a770d264a |+| 0x1dda49ba53e853fef |+| 0x1fa5191c006affb90 |+| 0x216fe87dacf8d592d |+| 0x233ab7df5991d58c6 |+| 0x250587410635ffa5b |+| 0x26d056a2b2e553dec |+| 0x289b26045f9fd2379 |+| 0x2a65f5660c657ab02 |+| 0x2c30c4c7b9364d487 |+| 0x2dfb942966124a008 |+| 0x2fc6638b12f970d85 |+| 0x319132ecbfebc1cfe |+| 0x335c024e6ce93ce73 |+| 0x3526d1b019f1e21e4 |+| 0x36f1a111c705b1751 |+| 0x38bc70737424aaeba |+| 0x3a873fd5214ece81f |+| 0x3c520f36ce841c380 |+| 0x3e1cde987bc4940dd |+| done
private theorem cost_13_0 : Band 13 34 13 0 :=
  0x50ed287aab098659 |+| 0x50e593bda436894d |+| 0x50ddff009d6679ed |+| 0x50d66a4396995839 |+| 0x50ced5868fcf2431 |+| 0x50c740c98907ddd5 |+| 0x50bfac0c82438525 |+| 0x50b8174f7b821a21 |+| 0x50b0829274c39cc9 |+| 0x50a8edd56e080d1d |+| 0x50a15918674f6b1d |+| 0x5099c45b6099b6c9 |+| 0x50922f9e59e6f021 |+| 0x508a9ae153371725 |+| 0x508306244c8a2bd5 |+| 0x507b716745e02e31 |+| 0x5073dcaa3f391e39 |+| 0x506c47ed3894fbed |+| 0x5064b33031f3c74d |+| 0x505d1e732b558059 |+| 0x505589b624ba2711 |+| done
private theorem cost_13_1 : Band 12 34 13 1 :=
  0x7df6ff041fbd953f |+| 0x7def69c5c5b11ee8 |+| 0x85098aacd81fea27 |+| 0x8c23ab93ea91a312 |+| 0x933dcc7afd0649a9 |+| 0x9a57ed620f7dddec |+| 0xa1720e4921f85fdb |+| 0xa88c2f303475cf76 |+| 0xafa6501746f62cbd |+| 0xb6c070fe597977b0 |+| 0xbdda91e56bffb04f |+| 0xc4f4b2cc7e88d69a |+| 0xcc0ed3b39114ea91 |+| 0xd328f49aa3a3ec34 |+| 0xda431581b635db83 |+| 0xe15d3668c8cab87e |+| 0xe877574fdb628325 |+| 0xef917836edfd3b78 |+| 0xf6ab991e009ae177 |+| 0xfdc5ba05133b7522 |+| 0x104dfdaec25def679 |+| 0x10bf9fbd33885657c |+| done
private theorem cost_13_2 : Band 11 34 13 2 :=
  0xb82db1dbaebfd362 |+| 0xb8261cd7a73f32bf |+| 0xb81e87d39fc008f2 |+| 0xc869cb5adaaed3cb |+| 0xd8b50ee215ac4300 |+| 0xe900526950b85691 |+| 0xf94b95f08bd30e7e |+| 0x10996d977c6fc6ac7 |+| 0x119e21cff02346b6c |+| 0x12a2d60863d7b106d |+| 0x13a78a40d78d059ca |+| 0x14ac3e794b4344783 |+| 0x15b0f2b1befa6d998 |+| 0x16b5a6ea32b281009 |+| 0x17ba5b22a66b7ead6 |+| 0x18bf0f5b1a25669ff |+| 0x19c3c3938de038d84 |+| 0x1ac877cc019bf5565 |+| 0x1bcd2c0475589c1a2 |+| 0x1cd1e03ce9162d23b |+| 0x1dd694755cd4a8730 |+| 0x1edb48add0940e081 |+| 0x1fdffce644545de2e |+| done
private theorem cost_13_3 : Band 10 34 13 3 :=
  0xe6590d7a83881f28 |+| 0xe65178b0ce935439 |+| 0xe649e3e719a00020 |+| 0xe6424f1d64ae22dd |+| 0xfdd7dd61b5d723b2 |+| 0x1156d6ba607263643 |+| 0x12d02f9ea589b5a90 |+| 0x14498882eaa369099 |+| 0x15c2e1672fbf7d85e |+| 0x173c3a4b74ddf31df |+| 0x18b5932fb9fec9d1c |+| 0x1a2eec13ff2201a15 |+| 0x1ba844f844479a8ca |+| 0x1d219ddc896f9493b |+| 0x1e9af6c0ce99efb68 |+| 0x20144fa513c6abf51 |+| 0x218da88958f5c94f6 |+| 0x2307016d9e2747c57 |+| 0x24805a51e35b27574 |+| 0x25f9b33628916804d |+| 0x27730c1a6dca09ce2 |+| 0x28ec64feb3050cb33 |+| 0x2a65bde2f84270b40 |+| 0x2bdf16c73d8235d09 |+| done
private theorem cost_13_4 : Band 9 34 13 4 :=
  0x108790b3608f44f56 |+| 0x1087176a6a68b5a1b |+| 0x10869e2174423dbb6 |+| 0x108624d87e1bdd427 |+| 0x1085ab8f87f59436e |+| 0x12553b90f1bcd501b |+| 0x1424cb925b88a9294 |+| 0x15f45b93c55910ad9 |+| 0x17c3eb952f2e0b8ea |+| 0x19937b96990799cc7 |+| 0x1b630b9802e5bb670 |+| 0x1d329b996cc8705e5 |+| 0x1f022b9ad6afb8b26 |+| 0x20d1bb9c409b94633 |+| 0x22a14b9daa8c0370c |+| 0x2470db9f148105db1 |+| 0x26406ba07e7a9ba22 |+| 0x280ffba1e878c4c5f |+| 0x29df8ba3527b81468 |+| 0x2baf1ba4bc82d123d |+| 0x2d7eaba6268eb45de |+| 0x2f4e3ba7909f2af4b |+| 0x311dcba8fab434e84 |+| 0x32ed5baa64cdd2389 |+| 0x34bcebabceec02e5a |+| done
private theorem cost_13_5 : Band 8 34 13 5 :=
  0x11e8da4dfead76ab0 |+| 0x11e86108adafa4b29 |+| 0x11e7e7c35cb1ea278 |+| 0x11e76e7e0bb44709d |+| 0x11e6f538bab6bb598 |+| 0x11e67bf369b947169 |+| 0x13edd574149031a62 |+| 0x15f52ef4bf6e9d3e7 |+| 0x17fc88756a5489df8 |+| 0x1a03e1f61541f7895 |+| 0x1c0b3b76c036e63be |+| 0x1e1294f76b3355f73 |+| 0x2019ee78163746bb4 |+| 0x222147f8c142b8881 |+| 0x2428a1796c55ab5da |+| 0x262ffafa17701f3bf |+| 0x2837547ac29214230 |+| 0x2a3eadfb6dbb8a12d |+| 0x2c46077c18ec810b6 |+| 0x2e4d60fcc424f90cb |+| 0x3054ba7d6f64f216c |+| 0x325c13fe1aac6c299 |+| 0x34636d7ec5fb67452 |+| 0x366ac6ff7151e3697 |+| 0x387220801cafe0968 |+| 0x3a797a00c8155ecc5 |+| done
private theorem cost_13_6 : Band 7 34 13 6 :=
  0x12896d449d5160a02 |+| 0x1288f402f17c4c02f |+| 0x12887ac145a74ed32 |+| 0x1288017f99d26910b |+| 0x1287883dedfd9abba |+| 0x12870efc4228e3d3f |+| 0x128695ba96544459a |+| 0x14a74b0d679fbd5eb |+| 0x16c8006038f660838 |+| 0x18e8b5b30a582dc81 |+| 0x1b096b05dbc5252c6 |+| 0x1d2a2058ad3d46b07 |+| 0x1f4ad5ab7ec092544 |+| 0x216b8afe504f0817d |+| 0x238c405121e8a7fb2 |+| 0x25acf5a3f38d71fe3 |+| 0x27cdaaf6c53d66210 |+| 0x29ee604996f884639 |+| 0x2c0f159c68beccc5e |+| 0x2e2fcaef3a903f47f |+| 0x305080420c6cdbe9c |+| 0x32713594de54a2ab5 |+| 0x3491eae7b047938ca |+| 0x36b2a03a8245ae8db |+| 0x38d3558d544ef3ae8 |+| 0x3af40ae0266362ef1 |+| 0x3d14c032f882fc4f6 |+| done
private theorem cost_14_0 : Band 14 27 14 0 :=
  0x50c2ecfa7ff9cead |+| 0x50bb5a3104a3c31b |+| 0x50b3c7678950a535 |+| 0x50ac349e0e0074fb |+| 0x50a4a1d492b3326d |+| 0x509d0f0b1768dd8b |+| 0x50957c419c217655 |+| 0x508de97820dcfccb |+| 0x508656aea59b70ed |+| 0x507ec3e52a5cd2bb |+| 0x5077311baf212235 |+| 0x506f9e5233e85f5b |+| 0x50680b88b8b28a2d |+| done
private theorem cost_14_1 : Band 13 27 14 1 :=
  0x85af2dd9c6701e92 |+| 0x85a79a84d33bd0bb |+| 0x8d640664484e11ec |+| 0x95207243bd6340c9 |+| 0x9cdcde23327b5d52 |+| 0xa4994a02a7966787 |+| 0xac55b5e21cb45f68 |+| 0xb41221c191d544f5 |+| 0xbbce8da106f9182e |+| 0xc38af9807c1fd913 |+| 0xcb47655ff14987a4 |+| 0xd303d13f667623e1 |+| 0xdac03d1edba5adca |+| 0xe27ca8fe50d8255f |+| done
private theorem cost_14_2 : Band 12 27 14 2 :=
  0xcafdd72f0d7d0651 |+| 0xcaf644146cd48e2e |+| 0xcaeeb0f9cc2d8ce1 |+| 0xdccfacf6880f9e04 |+| 0xeeb0a8f344005383 |+| 0x10091a4efffffad5e |+| 0x11272a0ecbc0dab95 |+| 0x124539ce9782a4e28 |+| 0x1363498e634559517 |+| 0x1481594e2f08f8062 |+| 0x159f690dfacd81009 |+| 0x16bd78cdc692f440c |+| 0x17db888d925951c6b |+| 0x18f9984d5e2099926 |+| 0x1a17a80d29e8cba3d |+| done
private theorem cost_14_3 : Band 11 27 14 3 :=
  0x1034dbf921526c021 |+| 0x103462cb1c70a1db2 |+| 0x1033e99d178eef219 |+| 0x1033706f12ad53d56 |+| 0x11d55bb7940679c9d |+| 0x13774700156200da0 |+| 0x1519324896bfe905f |+| 0x16bb1d911820324da |+| 0x185d08d99982dcb11 |+| 0x19fef4221ae7e8304 |+| 0x1ba0df6a9c4f54cb3 |+| 0x1d42cab31db92281e |+| 0x1ee4b5fb9f2551545 |+| 0x2086a1442093e1428 |+| 0x22288c8ca204d24c7 |+| 0x23ca77d5237824722 |+| done
private theorem cost_14_4 : Band 10 27 14 4 :=
  0x12e9edfd46becee15 |+| 0x12e974d2e705c215a |+| 0x12e8fba8874cccb75 |+| 0x12e8827e2793eec66 |+| 0x12e80953c7db2842d |+| 0x14ef629b6472c4f44 |+| 0x16f6bbe3010ef5027 |+| 0x18fe152a9dafb86d6 |+| 0x1b056e723a550f351 |+| 0x1d0cc7b9d6fef9598 |+| 0x1f14210173ad76dab |+| 0x211b7a49106087b8a |+| 0x2322d390ad182bf35 |+| 0x252a2cd849d4638ac |+| 0x2731861fe6952e7ef |+| 0x2938df67835a8ccfe |+| 0x2b4038af20247e7d9 |+| done
private theorem cost_14_5 : Band 9 27 14 5 :=
  0x14cf1314e05e92b39 |+| 0x14ce99ee25ce43432 |+| 0x14ce20c76b3e0b401 |+| 0x14cda7a0b0adeaaa6 |+| 0x14cd2e79f61de1821 |+| 0x14ccb5533b8defc72 |+| 0x171b0f01221160b9d |+| 0x196968af089c52b54 |+| 0x1bb7c25cef2ec5b97 |+| 0x1e061c0ad5c8b9c66 |+| 0x205475b8bc6a2edc1 |+| 0x22a2cf66a31324fa8 |+| 0x24f1291489c39c21b |+| 0x273f82c2707b9451a |+| 0x298ddc70573b0d8a5 |+| 0x2bdc361e3e0207cbc |+| 0x2e2a8fcc24d08315f |+| 0x3078e97a0ba67f68e |+| done
private theorem cost_14_6 : Band 8 27 14 6 :=
  0x15e44ad56d746a4a1 |+| 0x15e3d1b2580cd834e |+| 0x15e3588f42a55d8d1 |+| 0x15e2df6c2d3dfa52a |+| 0x15e2664917d6ae859 |+| 0x15e1ed26026f7a25e |+| 0x15e17402ed085d339 |+| 0x1858606f152eeb954 |+| 0x1acf4cdb3d60a416b |+| 0x1d463947659d86b7e |+| 0x1fbd25b38de59378d |+| 0x2234121fb638ca598 |+| 0x24aafe8bde972b59f |+| 0x2721eaf80700b67a2 |+| 0x2998d7642f756bba1 |+| 0x2c0fc3d057f54b19c |+| 0x2e86b03c808054993 |+| 0x30fd9ca8a91688386 |+| 0x33748914d1b7e5f75 |+| done
private theorem cost_14_7 : Band 7 27 14 7 :=
  0x162bccd4453511a39 |+| 0x162b53b4d4f63ce9a |+| 0x162ada9564b77f9d1 |+| 0x162a6175f478d9bde |+| 0x1629e856843a4b4c1 |+| 0x16296f3713fbd447a |+| 0x1628f617a3bd74b09 |+| 0x16287cf8337f2c86e |+| 0x18a9df8fea9a2f79d |+| 0x1b2b4227a1c4c10e8 |+| 0x1daca4bf58fee144f |+| 0x202e07571048901d2 |+| 0x22af69eec7a1cd971 |+| 0x2530cc867f0a99b2c |+| 0x27b22f1e3682f4703 |+| 0x2a3391b5ee0addcf6 |+| 0x2cb4f44da5a255d05 |+| 0x2f3656e55d495c730 |+| 0x31b7b97d14fff1b77 |+| 0x34391c14ccc6159da |+| done
private theorem cost_15_0 : Band 15 19 15 0 :=
  0x509441da93a5cbb1 |+| 0x508cb104a3ccb199 |+| 0x5085202eb3f6852d |+| 0x507d8f58c423466d |+| done
private theorem cost_15_1 : Band 14 19 15 1 :=
  0x8e0536148304e10d |+| 0x8dfda4a8f6a8bbb6 |+| 0x965c5b80ce5e72d9 |+| 0x9ebb1258a61717a8 |+| 0xa719c9307dd2aa23 |+| done
private theorem cost_15_2 : Band 13 19 15 2 :=
  0xdf63fd3cd4144b36 |+| 0xdf5c6bd147b6af09 |+| 0xdf54da65bb5a89b2 |+| 0xf2cb8e9da5a29495 |+| 0x1064242d58ff943d4 |+| 0x119b8f70d7a5e976f |+| done
private theorem cost_15_3 : Band 12 19 15 3 :=
  0x122cbea8eb9ba7184 |+| 0x122c4595d7fe8ab0b |+| 0x122bcc82c46185b68 |+| 0x122b536fb0c49829b |+| 0x13f5d118c93b7f3ca |+| 0x15c04ec1e1b4c76b5 |+| 0x178acc6afa3070b5c |+| done
private theorem cost_15_4 : Band 11 19 15 4 :=
  0x15841a5d3b21be382 |+| 0x1583a14dccad5f2bd |+| 0x1583283e5e39178ce |+| 0x1582af2eefc4e75b5 |+| 0x1582361f8150ce972 |+| 0x17c158a9ab8ff2669 |+| 0x1a007b33d5d3a992c |+| 0x1c3f9dbe001bf41bb |+| done
private theorem cost_15_5 : Band 10 19 15 5 :=
  0x17fc527e9f998d084 |+| 0x17fbd972d64deb573 |+| 0x17fb60670d0261138 |+| 0x17fae75b43b6ee3d3 |+| 0x17fa6e4f7a6b92d44 |+| 0x17f9f543b1204ed8b |+| 0x1a8f4f1b2e277165e |+| 0x1d24a8f2ab3614fbd |+| 0x1fba02ca284c399a8 |+| done
private theorem cost_15_6 : Band 9 19 15 6 :=
  0x1995669afcca2f9e6 |+| 0x1994ed92d8a74b489 |+| 0x1994748ab4847e602 |+| 0x1993fb829061c8e51 |+| 0x1993827a6c3f2ad76 |+| 0x19930972481ca4371 |+| 0x1992906a23fa35042 |+| 0x1c5fb3ebfdd303f9d |+| 0x1f2cd76dd7b6fd0f4 |+| 0x21f9faefb1a620447 |+| done
private theorem cost_15_7 : Band 8 19 15 7 :=
  0x1a4f5640367bdb30c |+| 0x1a4edd3bb781b4363 |+| 0x1a4e64373887a4a90 |+| 0x1a4deb32b98dac893 |+| 0x1a4d722e3a93cbd6c |+| 0x1a4cf929bb9a0291b |+| 0x1a4c80253ca050ba0 |+| 0x1a4c0720bda6b64fb |+| 0x1d32869ac764cb022 |+| 0x20190614d1326e565 |+| 0x22ff858edb0fa04c4 |+| done
private theorem cost_16_0 : Band 16 9 16 0 :=
  fun _ h1 h2 => by omega
private theorem cost_16_1 : Band 15 9 16 1 :=
  fun _ h1 h2 => by omega
private theorem cost_16_2 : Band 14 9 16 2 :=
  fun _ h1 h2 => by omega
private theorem cost_16_3 : Band 13 9 16 3 :=
  fun _ h1 h2 => by omega
private theorem cost_16_4 : Band 12 9 16 4 :=
  fun _ h1 h2 => by omega
private theorem cost_16_5 : Band 11 9 16 5 :=
  fun _ h1 h2 => by omega
private theorem cost_16_6 : Band 10 9 16 6 :=
  fun _ h1 h2 => by omega
private theorem cost_16_7 : Band 9 9 16 7 :=
  done
private theorem cost_16_8 : Band 8 9 16 8 :=
  0x1f2c780094a71a8e3 |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 16) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 71611150019076899037 := by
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
  · exact cost_11_0 b (by omega) hb
  · exact cost_11_1 b (by omega) hb
  · exact cost_11_2 b (by omega) hb
  · exact cost_11_3 b (by omega) hb
  · exact cost_11_4 b (by omega) hb
  · exact cost_11_5 b (by omega) hb
  · exact cost_12_0 b (by omega) hb
  · exact cost_12_1 b (by omega) hb
  · exact cost_12_2 b (by omega) hb
  · exact cost_12_3 b (by omega) hb
  · exact cost_12_4 b (by omega) hb
  · exact cost_12_5 b (by omega) hb
  · exact cost_12_6 b (by omega) hb
  · exact cost_13_0 b (by omega) hb
  · exact cost_13_1 b (by omega) hb
  · exact cost_13_2 b (by omega) hb
  · exact cost_13_3 b (by omega) hb
  · exact cost_13_4 b (by omega) hb
  · exact cost_13_5 b (by omega) hb
  · exact cost_13_6 b (by omega) hb
  · exact cost_14_0 b (by omega) hb
  · exact cost_14_1 b (by omega) hb
  · exact cost_14_2 b (by omega) hb
  · exact cost_14_3 b (by omega) hb
  · exact cost_14_4 b (by omega) hb
  · exact cost_14_5 b (by omega) hb
  · exact cost_14_6 b (by omega) hb
  · exact cost_14_7 b (by omega) hb
  · exact cost_15_0 b (by omega) hb
  · exact cost_15_1 b (by omega) hb
  · exact cost_15_2 b (by omega) hb
  · exact cost_15_3 b (by omega) hb
  · exact cost_15_4 b (by omega) hb
  · exact cost_15_5 b (by omega) hb
  · exact cost_15_6 b (by omega) hb
  · exact cost_15_7 b (by omega) hb
  · exact cost_16_0 b (by omega) hb
  · exact cost_16_1 b (by omega) hb
  · exact cost_16_2 b (by omega) hb
  · exact cost_16_3 b (by omega) hb
  · exact cost_16_4 b (by omega) hb
  · exact cost_16_5 b (by omega) hb
  · exact cost_16_6 b (by omega) hb
  · exact cost_16_7 b (by omega) hb
  · exact cost_16_8 b (by omega) hb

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
