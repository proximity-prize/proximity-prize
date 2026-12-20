import ProximityPrize.SubmissionLower.KListCompanion7000

open Koala7000.WiderDonor (wider widerShape wideCaps wideGq wideMonotone wideCofactorIndex wideCofactorZero wideCofactor wideCapRow wideRows mem_wideRows wideLayerBound wideLayerCost wideTelescope wideLayer wider_prefix wider_moments)

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option Elab.async false

section Z7000KListTariff
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000

namespace Koala7000.ProfileList

open i4 Finset
open P5_8 (Jn   tariffShape tW)
open P5_8_6 (   emptySum extendSum )
open scoped BigOperators

private theorem excluded {b j n v : ℕ}
    (h : wideGq ⟨b, j, 0⟩ = ∑ i ∈ range n, wideCapRow b j i)
    (hs : (∑ i ∈ range n, wideCapRow b j i) = v)
    (hv : 47933 * v < donorMargin) : (gap A + 2) * wideGq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

private theorem cutoff_0 : (gap A + 2) * wideGq ⟨70, 0, 0⟩ < donorMargin := by
  refine excluded (n := 101) (v := 330049000751) (wideCofactorZero 70) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * wideGq ⟨68, 1, 0⟩ < donorMargin := by
  refine excluded (n := 104) (v := 333379051028) (wideCofactorIndex 68 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * wideGq ⟨67, 2, 0⟩ < donorMargin := by
  refine excluded (n := 105) (v := 331603902740) (wideCofactorIndex 67 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * wideGq ⟨66, 3, 0⟩ < donorMargin := by
  refine excluded (n := 107) (v := 329543581719) (wideCofactorIndex 66 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * wideGq ⟨64, 4, 0⟩ < donorMargin := by
  refine excluded (n := 110) (v := 331894465905) (wideCofactorIndex 64 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * wideGq ⟨62, 5, 0⟩ < donorMargin := by
  refine excluded (n := 114) (v := 333841233269) (wideCofactorIndex 62 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * wideGq ⟨61, 6, 0⟩ < donorMargin := by
  refine excluded (n := 116) (v := 330550377230) (wideCofactorIndex 61 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * wideGq ⟨59, 7, 0⟩ < donorMargin := by
  refine excluded (n := 120) (v := 331436711067) (wideCofactorIndex 59 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * wideGq ⟨57, 8, 0⟩ < donorMargin := by
  refine excluded (n := 124) (v := 331642760774) (wideCofactorIndex 57 8 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_9 : (gap A + 2) * wideGq ⟨55, 9, 0⟩ < donorMargin := by
  refine excluded (n := 128) (v := 331039418824) (wideCofactorIndex 55 9 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_10 : (gap A + 2) * wideGq ⟨52, 10, 0⟩ < donorMargin := by
  refine excluded (n := 136) (v := 333810051721) (wideCofactorIndex 52 10 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_11 : (gap A + 2) * wideGq ⟨50, 11, 0⟩ < donorMargin := by
  refine excluded (n := 141) (v := 330900701594) (wideCofactorIndex 50 11 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_12 : (gap A + 2) * wideGq ⟨47, 12, 0⟩ < donorMargin := by
  refine excluded (n := 150) (v := 330468539940) (wideCofactorIndex 47 12 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_13 : (gap A + 2) * wideGq ⟨43, 13, 0⟩ < donorMargin := by
  refine excluded (n := 164) (v := 331209273599) (wideCofactorIndex 43 13 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_14 : (gap A + 2) * wideGq ⟨38, 14, 0⟩ < donorMargin := by
  refine excluded (n := 163) (v := 331680738591) (wideCofactorIndex 38 14 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_15 : (gap A + 2) * wideGq ⟨32, 15, 0⟩ < donorMargin := by
  refine excluded (n := 152) (v := 331614982394) (wideCofactorIndex 32 15 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_16 : (gap A + 2) * wideGq ⟨24, 16, 0⟩ < donorMargin := by
  refine excluded (n := 143) (v := 333442562739) (wideCofactorIndex 24 16 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_17 : (gap A + 2) * wideGq ⟨16, 17, 0⟩ < donorMargin := by
  refine excluded (n := 134) (v := 332530975228) (wideCofactorIndex 16 17 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_18 : (gap A + 2) * wideGq ⟨9, 18, 0⟩ < donorMargin := by
  refine excluded (n := 127) (v := 327956265219) (wideCofactorIndex 9 18 (by decide)) ?_ (by decide)
  decide +kernel

private def cutoff : ℕ → ℕ
  | 0 => 70
  | 1 => 68
  | 2 => 67
  | 3 => 66
  | 4 => 64
  | 5 => 62
  | 6 => 61
  | 7 => 59
  | 8 => 57
  | 9 => 55
  | 10 => 52
  | 11 => 50
  | 12 => 47
  | 13 => 43
  | 14 => 38
  | 15 => 32
  | 16 => 24
  | _ => 16

private theorem reject {a : Jn}
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * wideGq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A + 2) * wideGq ⟨b, j, 0⟩ < donorMargin) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (wideMonotone hp hB hJ (Nat.zero_le a.C))))

private theorem limits {b j c : ℕ}
    (capacity : 0 < b → donorMargin ≤ (gap A + 2) * wideGq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 17 ∧ b < cutoff j := by
  have hj : j ≤ 17 := by
    by_contra! h
    exact reject (a := ⟨b, j, c⟩) capacity (by decide : 0 < 9)
      (show 9 ≤ b by omega) (show 18 ≤ j by omega) cutoff_18
  have hc : (gap A + 2) * wideGq ⟨cutoff j, j, 0⟩ < donorMargin := by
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
    · exact cutoff_17
  have hp : 0 < cutoff j := by interval_cases j <;> decide
  exact ⟨hj, Nat.lt_of_not_ge fun hb => reject (a := ⟨b, j, c⟩) capacity hp hb le_rfl hc⟩

def lowFee (s : Source) : ℕ := errors A * R₁ s + gap A * H s ^ 2
def regularFee (s : Source) : ℕ := errors A * (2 * R₂ s) + gap A * s.B
def commonFee (a : Jn) : ℕ :=
  lowFee (tariffShape a) + if a.C = 0 then 0 else regularFee (tariffShape a)

def offCommonFee (a : Jn) : ℕ :=
  errors A * properDegree a + gap A * componentCap a

private theorem exact_chart :
    chartCaps = ⟨87815896, 27655456, 12713646⟩ := by
  have ha : a₀ small = 87815896 := rfl
  have hd : D small = 27655456 := rfl
  have he : e small = 12713646 := by
    have hx : t * (small.C - 1) + k - 2 = 12713646 := rfl
    have hy : D small / 2 = 13827728 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 6661167720716605065 := by decide +kernel

private def fee (r n : ℕ) := 83142 * r + 47931 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (wideCaps.wD a).repair
      ⟨87815896, 27655456, 12713646⟩) (componentCap a) + 6661167720716605065

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 83142 := rfl
  have hgap : gap A = 47931 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 95388062438735355993

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 95388062438735355993)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 70 0 0 :=
  0x7b4f88bf6506a671 |+| 0x7b45be34f8a246ee |+| 0x7b3bf3aa8c3f5de1 |+| 0x7b322931e2a14711 |+| 0x7b285eb939061d2d |+| 0x7b1e94408f6de035 |+| 0x7b14c9c7e5d89029 |+| 0x7b0aff4f3c462d09 |+| 0x7b0134d692b6b6d5 |+| 0x7af76a5de92a2d8d |+| 0x7aed9fe53fa09131 |+| 0x7ae3d56c9619e1c1 |+| 0x7ada0af3ec961f3d |+| 0x7ad0407b431549a5 |+| 0x7ac67602999760f9 |+| 0x7abcab89f01c6539 |+| 0x7ab2e11146a45665 |+| 0x7aa916989d2f347d |+| 0x7a9f4c1ff3bcff81 |+| 0x7a9581a74a4db771 |+| 0x7a8bb72ea0e15c4d |+| 0x7a81ecb5f777ee15 |+| 0x7a78223d4e116cc9 |+| 0x7a6e57c4a4add869 |+| 0x7a648d4bfb4d30f5 |+| 0x7a5ac2d351ef766d |+| 0x7a50f85aa894a8d1 |+| 0x7a472de1ff3cc821 |+| 0x7a3d636955e7d45d |+| 0x7a3398f0ac95cd85 |+| 0x7a29ce780346b399 |+| 0x7a2003ff59fa8699 |+| 0x7a163986b0b14685 |+| 0x7a0c6f0e076af35d |+| 0x7a02a4955e278d21 |+| 0x79f8da1cb4e713d1 |+| 0x79ef0fa40ba9876d |+| 0x79e5452b626ee7f5 |+| 0x79db7ab2b9373569 |+| 0x79d1b03a10026fc9 |+| 0x79c7e5c166d09715 |+| 0x79be1b48bda1ab4d |+| 0x79b450d01475ac71 |+| 0x79aa86576b4c9a81 |+| 0x79a0bbdec226757d |+| 0x7996f16619033d65 |+| 0x798d26ed6fe2f239 |+| 0x79835c74c6c593f9 |+| 0x797991fc1dab22a5 |+| 0x796fc78374939e3d |+| 0x7965fd0acb7f06c1 |+| 0x795c3292226d5c31 |+| 0x79526819795e9e8d |+| 0x79489da0d052cdd5 |+| 0x793ed3282749ea09 |+| 0x793508af7e43f329 |+| 0x792b3e36d540e935 |+| 0x792173be2c40cc2d |+| 0x7917a94583439c11 |+| 0x790ddeccda4958e1 |+| 0x790414543152029d |+| 0x78fa49db885d9945 |+| 0x78f07f62df6c1cd9 |+| 0x78e6b4ea367d8d59 |+| 0x78dcea718d91eac5 |+| 0x78d31ff8e4a9351d |+| 0x78c955803bc36c61 |+| 0x78bf8b0792e09091 |+| 0x78b5c08eea00a1ad |+| 0x78abf61641239fb5 |+| done
private theorem cost_1_0 : Band 1 68 1 0 :=
  0x7b1929d1af36134a |+| 0x7b0f61337b918f65 |+| 0x7b0598a70ab1ddbd |+| 0x7afbd01a99d51901 |+| 0x7af2078e28fb4131 |+| 0x7ae83f01b824564d |+| 0x7ade767547505855 |+| 0x7ad4ade8d67f4749 |+| 0x7acae55c65b12329 |+| 0x7ac11ccff4e5ebf5 |+| 0x7ab75443841da1ad |+| 0x7aad8bb713584451 |+| 0x7aa3c32aa295d3e1 |+| 0x7a99fa9e31d6505d |+| 0x7a903211c119b9c5 |+| 0x7a86698550601019 |+| 0x7a7ca0f8dfa95359 |+| 0x7a72d86c6ef58385 |+| 0x7a690fdffe44a09d |+| 0x7a5f47538d96aaa1 |+| 0x7a557ec71ceba191 |+| 0x7a4bb63aac43856d |+| 0x7a41edae3b9e5635 |+| 0x7a382521cafc13e9 |+| 0x7a2e5c955a5cbe89 |+| 0x7a249408e9c05615 |+| 0x7a1acb7c7926da8d |+| 0x7a1102f008904bf1 |+| 0x7a073a6397fcaa41 |+| 0x79fd71d7276bf57d |+| 0x79f3a94ab6de2da5 |+| 0x79e9e0be465352b9 |+| 0x79e01831d5cb64b9 |+| 0x79d64fa5654663a5 |+| 0x79cc8718f4c44f7d |+| 0x79c2be8c84452841 |+| 0x79b8f60013c8edf1 |+| 0x79af2d73a34fa08d |+| 0x79a564e732d94015 |+| 0x799b9c5ac265cc89 |+| 0x7991d3ce51f545e9 |+| 0x79880b41e187ac35 |+| 0x797e42b5711cff6d |+| 0x79747a2900b53f91 |+| 0x796ab19c90506ca1 |+| 0x7960e9101fee869d |+| 0x79572083af8f8d85 |+| 0x794d57f73f338159 |+| 0x79438f6aceda6219 |+| 0x7939c6de5e842fc5 |+| 0x792ffe51ee30ea5d |+| 0x792635c57de091e1 |+| 0x791c6d390d932651 |+| 0x7912a4ac9d48a7ad |+| 0x7908dc202d0115f5 |+| 0x78ff1393bcbc7129 |+| 0x78f54b074c7ab949 |+| 0x78eb827adc3bee55 |+| 0x78e1b9ee6c00104d |+| 0x78d7f161fbc71f31 |+| 0x78ce28d58b911b01 |+| 0x78c460491b5e03bd |+| 0x78ba97bcab2dd965 |+| 0x78b0cf303b009bf9 |+| 0x78a706a3cad64b79 |+| 0x789d3e175aaee7e5 |+| 0x7893758aea8a713d |+| done
private theorem cost_2_0 : Band 2 67 2 0 :=
  0x7ae276387758b54d |+| 0x7ad8afc361374a65 |+| 0x7acee94e4b18cc69 |+| 0x7ac522d934fd3b59 |+| 0x7abb5c641ee49735 |+| 0x7ab195ef08cedffd |+| 0x7aa7cf79f2bc15b1 |+| 0x7a9e0904dcac3851 |+| 0x7a94428fc69f47dd |+| 0x7a8a7c1ab0954455 |+| 0x7a80b5a59a8e2db9 |+| 0x7a76ef30848a0409 |+| 0x7a6d28bb6e88c745 |+| 0x7a636246588a776d |+| 0x7a599bd1428f1481 |+| 0x7a4fd55c2c969e81 |+| 0x7a460ee716a1156d |+| 0x7a3c487200ae7945 |+| 0x7a3281fceabeca09 |+| 0x7a28bb87d4d207b9 |+| 0x7a1ef512bee83255 |+| 0x7a152e9da90149dd |+| 0x7a0b6828931d4e51 |+| 0x7a01a1b37d3c3fb1 |+| 0x79f7db3e675e1dfd |+| 0x79ee14c95182e935 |+| 0x79e44e543baaa159 |+| 0x79da87df25d54669 |+| 0x79d0c16a1002d865 |+| 0x79c6faf4fa33574d |+| 0x79bd347fe466c321 |+| 0x79b36e0ace9d1be1 |+| 0x79a9a795b8d6618d |+| 0x799fe120a3129425 |+| 0x79961aab8d51b3a9 |+| 0x798c54367793c019 |+| 0x79828dc161d8b975 |+| 0x7978c74c4c209fbd |+| 0x796f00d7366b72f1 |+| 0x79653a6220b93311 |+| 0x795b73ed0b09e01d |+| 0x7951ad77f55d7a15 |+| 0x7947e702dfb400f9 |+| 0x793e208dca0d74c9 |+| 0x79345a18b469d585 |+| 0x792a93a39ec9232d |+| 0x7920cd2e892b5dc1 |+| 0x791706b973908541 |+| 0x790d40445df899ad |+| 0x790379cf48639b05 |+| 0x78f9b35a32d18949 |+| 0x78efece51d426479 |+| 0x78e6267007b62c95 |+| 0x78dc5ffaf22ce19d |+| 0x78d29985dca68391 |+| 0x78c8d310c7231271 |+| 0x78bf0c9bb1a28e3d |+| 0x78b546269c24f6f5 |+| 0x78ab7fb186aa4c99 |+| 0x78a1b93c71328f29 |+| 0x7897f2c75bbdbea5 |+| 0x788e2c52464bdb0d |+| 0x788465dd30dce461 |+| 0x787a9f681b70daa1 |+| 0x7870d8f30607bdcd |+| done
private theorem cost_2_1 : Band 1 67 2 1 :=
  0x7b0bd2eff04b3830 |+| 0x7b020c943964dca3 |+| 0x7b25f1c1da9f9436 |+| 0x7b49d6ef7bdd38b5 |+| 0x7b6dbc1d1d1dca20 |+| 0x7b91a14abe614877 |+| 0x7bb586785fa7b3ba |+| 0x7bd96ba600f10be9 |+| 0x7bfd50d3a23d5104 |+| 0x7c213601438c830b |+| 0x7c451b2ee4dea1fe |+| 0x7c69005c8633addd |+| 0x7c8ce58a278ba6a8 |+| 0x7cb0cab7c8e68c5f |+| 0x7cd4afe56a445f02 |+| 0x7cf895130ba51e91 |+| 0x7d1c7a40ad08cb0c |+| 0x7d405f6e4e6f6473 |+| 0x7d64449befd8eac6 |+| 0x7d8829c991455e05 |+| 0x7dac0ef732b4be30 |+| 0x7dcff424d4270b47 |+| 0x7df3d952759c454a |+| 0x7e17be8017146c39 |+| 0x7e3ba3adb88f8014 |+| 0x7e5f88db5a0d80db |+| 0x7e836e08fb8e6e8e |+| 0x7ea753369d12492d |+| 0x7ecb38643e9910b8 |+| 0x7eef1d91e022c52f |+| 0x7f1302bf81af6692 |+| 0x7f36e7ed233ef4e1 |+| 0x7f5acd1ac4d1701c |+| 0x7f7eb2486666d843 |+| 0x7fa2977607ff2d56 |+| 0x7fc67ca3a99a6f55 |+| 0x7fea61d14b389e40 |+| 0x800e46feecd9ba17 |+| 0x80322c2c8e7dc2da |+| 0x8056115a3024b889 |+| 0x8079f687d1ce9b24 |+| 0x809ddbb5737b6aab |+| 0x80c1c0e3152b271e |+| 0x80e5a610b6ddd07d |+| 0x81098b3e589366c8 |+| 0x812d706bfa4be9ff |+| 0x815155999c075a22 |+| 0x81753ac73dc5b731 |+| 0x81991ff4df87012c |+| 0x81bd0522814b3813 |+| 0x81e0ea5023125be6 |+| 0x8204cf7dc4dc6ca5 |+| 0x8228b4ab66a96a50 |+| 0x824c99d9087954e7 |+| 0x82707f06aa4c2c6a |+| 0x829464344c21f0d9 |+| 0x82b84961edfaa234 |+| 0x82dc2e8f8fd6407b |+| 0x830013bd31b4cbae |+| 0x8323f8ead39643cd |+| 0x8347de18757aa8d8 |+| 0x836bc3461761facf |+| 0x838fa873b94c39b2 |+| 0x83b38da15b396581 |+| 0x83d772cefd297e3c |+| 0x83fb57fc9f1c83e3 |+| done
private theorem cost_3_0 : Band 3 66 3 0 :=
  0x7aac20e553be7f53 |+| 0x7aa25c669c81b6c3 |+| 0x7a9897e7e547db1f |+| 0x7a8ed3692e10ec67 |+| 0x7a850eea76dcea9b |+| 0x7a7b4a6bbfabd5bb |+| 0x7a7185ed087dadc7 |+| 0x7a67c16e515272bf |+| 0x7a5dfcef9a2a24a3 |+| 0x7a543870e304c373 |+| 0x7a4a73f22be24f2f |+| 0x7a40af7374c2c7d7 |+| 0x7a36eaf4bda62d6b |+| 0x7a2d2676068c7feb |+| 0x7a2361f74f75bf57 |+| 0x7a199d789861ebaf |+| 0x7a0fd8f9e15104f3 |+| 0x7a06147b2a430b23 |+| 0x79fc4ffc7337fe3f |+| 0x79f28b7dbc2fde47 |+| 0x79e8c6ff052aab3b |+| 0x79df02804e28651b |+| 0x79d53e0197290be7 |+| 0x79cb7982e02c9f9f |+| 0x79c1b50429332043 |+| 0x79b7f085723c8dd3 |+| 0x79ae2c06bb48e84f |+| 0x79a4678804582fb7 |+| 0x799aa3094d6a640b |+| 0x7990de8a967f854b |+| 0x79871a0bdf979377 |+| 0x797d558d28b28e8f |+| 0x7973910e71d07693 |+| 0x7969cc8fbaf14b83 |+| 0x7960081104150d5f |+| 0x795643924d3bbc27 |+| 0x794c7f13966557db |+| 0x7942ba94df91e07b |+| 0x7938f61628c15607 |+| 0x792f319771f3b87f |+| 0x79256d18bb2907e3 |+| 0x791ba89a04614433 |+| 0x7911e41b4d9c6d6f |+| 0x79081f9c96da8397 |+| 0x78fe5b1de01b86ab |+| 0x78f4969f295f76ab |+| 0x78ead22072a65397 |+| 0x78e10da1bbf01d6f |+| 0x78d74923053cd433 |+| 0x78cd84a44e8c77e3 |+| 0x78c3c02597df087f |+| 0x78b9fba6e1348607 |+| 0x78b037282a8cf07b |+| 0x78a672a973e847db |+| 0x789cae2abd468c27 |+| 0x7892e9ac06a7bd5f |+| 0x7889252d500bdb83 |+| 0x787f60ae9972e693 |+| 0x78759c2fe2dcde8f |+| 0x786bd7b12c49c377 |+| 0x7862133275b9954b |+| 0x78584eb3bf2c540b |+| 0x784e8a3508a1ffb7 |+| done
private theorem cost_3_1 : Band 2 66 3 1 :=
  0x7bb9d9df328d1f6b |+| 0x7bb0156fb4669f7c |+| 0x7c714a8f79ea916f |+| 0x7d327faf3f71704e |+| 0x7df3b4cf04fb3c19 |+| 0x7eb4e9eeca87f4d0 |+| 0x7f761f0e90179a73 |+| 0x8037542e55aa2d02 |+| 0x80f8894e1b3fac7d |+| 0x81b9be6de0d818e4 |+| 0x827af38da6737237 |+| 0x833c28ad6c11b876 |+| 0x83fd5dcd31b2eba1 |+| 0x84be92ecf7570bb8 |+| 0x857fc80cbcfe18bb |+| 0x8640fd2c82a812aa |+| 0x8702324c4854f985 |+| 0x87c3676c0e04cd4c |+| 0x88849c8bd3b78dff |+| 0x8945d1ab996d3b9e |+| 0x8a0706cb5f25d629 |+| 0x8ac83beb24e15da0 |+| 0x8b89710aea9fd203 |+| 0x8c4aa62ab0613352 |+| 0x8d0bdb4a7625818d |+| 0x8dcd106a3becbcb4 |+| 0x8e8e458a01b6e4c7 |+| 0x8f4f7aa9c783f9c6 |+| 0x9010afc98d53fbb1 |+| 0x90d1e4e95326ea88 |+| 0x91931a0918fcc64b |+| 0x92544f28ded58efa |+| 0x93158448a4b14495 |+| 0x93d6b9686a8fe71c |+| 0x9497ee883071768f |+| 0x955923a7f655f2ee |+| 0x961a58c7bc3d5c39 |+| 0x96db8de78227b270 |+| 0x979cc3074814f593 |+| 0x985df8270e0525a2 |+| 0x991f2d46d3f8429d |+| 0x99e0626699ee4c84 |+| 0x9aa197865fe74357 |+| 0x9b62cca625e32716 |+| 0x9c2401c5ebe1f7c1 |+| 0x9ce536e5b1e3b558 |+| 0x9da66c0577e85fdb |+| 0x9e67a1253deff74a |+| 0x9f28d64503fa7ba5 |+| 0x9fea0b64ca07ecec |+| 0xa0ab408490184b1f |+| 0xa16c75a4562b963e |+| 0xa22daac41c41ce49 |+| 0xa2eedfe3e25af340 |+| 0xa3b01503a8770523 |+| 0xa4714a236e9603f2 |+| 0xa5327f4334b7efad |+| 0xa5f3b462fadcc854 |+| 0xa6b4e982c1048de7 |+| 0xa7761ea2872f4066 |+| 0xa83753c24d5cdfd1 |+| 0xa8f888e2138d6c28 |+| 0xa9b9be01d9c0e56b |+| 0xaa7af3219ff74b9a |+| done
private theorem cost_4_0 : Band 4 64 4 0 :=
  0x7a75824c7d127635 |+| 0x7a6bbfef46ba3195 |+| 0x7a61fd921064d9e1 |+| 0x7a583b34da126f19 |+| 0x7a4e78d7a3c2f13d |+| 0x7a44b67a6d76604d |+| 0x7a3af41d372cbc49 |+| 0x7a3131c000e60531 |+| 0x7a276f62caa23b05 |+| 0x7a1dad0594615dc5 |+| 0x7a13eaa85e236d71 |+| 0x7a0a284b27e86a09 |+| 0x7a0065edf1b0538d |+| 0x79f6a390bb7b29fd |+| 0x79ece1338548ed59 |+| 0x79e31ed64f199da1 |+| 0x79d95c7918ed3ad5 |+| 0x79cf9a1be2c3c4f5 |+| 0x79c5d7beac9d3c01 |+| 0x79bc156176799ff9 |+| 0x79b253044058f0dd |+| 0x79a890a70a3b2ead |+| 0x799ece49d4205969 |+| 0x79950bec9e087111 |+| 0x798b498f67f375a5 |+| 0x7981873231e16725 |+| 0x7977c4d4fbd24591 |+| 0x796e0277c5c610e9 |+| 0x7964401a8fbcc92d |+| 0x795a7dbd59b66e5d |+| 0x7950bb6023b30079 |+| 0x7946f902edb27f81 |+| 0x793d36a5b7b4eb75 |+| 0x7933744881ba4455 |+| 0x7929b1eb4bc28a21 |+| 0x791fef8e15cdbcd9 |+| 0x79162d30dfdbdc7d |+| 0x790c6ad3a9ece90d |+| 0x7902a8767400e289 |+| 0x78f8e6193e17c8f1 |+| 0x78ef23bc08319c45 |+| 0x78e5615ed24e5c85 |+| 0x78db9f019c6e09b1 |+| 0x78d1dca46690a3c9 |+| 0x78c81a4730b62acd |+| 0x78be57e9fade9ebd |+| 0x78b4958cc509ff99 |+| 0x78aad32f8f384d61 |+| 0x78a110d259698815 |+| 0x78974e75239dafb5 |+| 0x788d8c17edd4c441 |+| 0x7883c9bab80ec5b9 |+| 0x787a075d824bb41d |+| 0x787045004c8b8f6d |+| 0x786682a316ce57a9 |+| 0x785cc045e1140cd1 |+| 0x7852fde8ab5caee5 |+| 0x78493b8b75a83de5 |+| 0x783f792e3ff6b9d1 |+| 0x7835b6d10a4822a9 |+| done
private theorem cost_4_1 : Band 3 64 4 1 :=
  0x7d0f003a6bcfe6f2 |+| 0x7d053de248692439 |+| 0x7e68d6281af85854 |+| 0x7fcc6e6ded8a795b |+| 0x813006b3c01f874e |+| 0x82939ef992b7822d |+| 0x83f7373f655269f8 |+| 0x855acf8537f03eaf |+| 0x86be67cb0a910052 |+| 0x88220010dd34aee1 |+| 0x89859856afdb4a5c |+| 0x8ae9309c8284d2c3 |+| 0x8c4cc8e255314816 |+| 0x8db0612827e0aa55 |+| 0x8f13f96dfa92f980 |+| 0x907791b3cd483597 |+| 0x91db29f9a0005e9a |+| 0x933ec23f72bb7489 |+| 0x94a25a8545797764 |+| 0x9605f2cb183a672b |+| 0x97698b10eafe43de |+| 0x98cd2356bdc50d7d |+| 0x9a30bb9c908ec408 |+| 0x9b9453e2635b677f |+| 0x9cf7ec28362af7e2 |+| 0x9e5b846e08fd7531 |+| 0x9fbf1cb3dbd2df6c |+| 0xa122b4f9aeab3693 |+| 0xa2864d3f81867aa6 |+| 0xa3e9e5855464aba5 |+| 0xa54d7dcb2745c990 |+| 0xa6b11610fa29d467 |+| 0xa814ae56cd10cc2a |+| 0xa978469c9ffab0d9 |+| 0xaadbdee272e78274 |+| 0xac3f772845d740fb |+| 0xada30f6e18c9ec6e |+| 0xaf06a7b3ebbf84cd |+| 0xb06a3ff9beb80a18 |+| 0xb1cdd83f91b37c4f |+| 0xb331708564b1db72 |+| 0xb49508cb37b32781 |+| 0xb5f8a1110ab7607c |+| 0xb75c3956ddbe8663 |+| 0xb8bfd19cb0c89936 |+| 0xba2369e283d598f5 |+| 0xbb87022856e585a0 |+| 0xbcea9a6e29f85f37 |+| 0xbe4e32b3fd0e25ba |+| 0xbfb1caf9d026d929 |+| 0xc115633fa3427984 |+| 0xc278fb85766106cb |+| 0xc3dc93cb498280fe |+| 0xc5402c111ca6e81d |+| 0xc6a3c456efce3c28 |+| 0xc8075c9cc2f87d1f |+| 0xc96af4e29625ab02 |+| 0xcace8d286955c5d1 |+| 0xcc32256e3c88cd8c |+| 0xcd95bdb40fbec233 |+| 0xcef955f9e2f7a3c6 |+| done
private theorem cost_4_2 : Band 2 64 4 2 :=
  0x7e45494d4b45ad19 |+| 0x7e3b872049dd5582 |+| 0x7e31c4f348767461 |+| 0x803cd16c7d2c487c |+| 0x8247dde5b1f0bd33 |+| 0x8452ea5ee6c3d286 |+| 0x865df6d81ba58875 |+| 0x886903515095df00 |+| 0x8a740fca8594d627 |+| 0x8c7f1c43baa26dea |+| 0x8e8a28bcefbea649 |+| 0x9095353624e97f44 |+| 0x92a041af5a22f8db |+| 0x94ab4e288f6b130e |+| 0x96b65aa1c4c1cddd |+| 0x98c1671afa272948 |+| 0x9acc73942f9b254f |+| 0x9cd7800d651dc1f2 |+| 0x9ee28c869aaeff31 |+| 0xa0ed98ffd04edd0c |+| 0xa2f8a57905fd5b83 |+| 0xa503b1f23bba7a96 |+| 0xa70ebe6b71863a45 |+| 0xa919cae4a7609a90 |+| 0xab24d75ddd499b77 |+| 0xad2fe3d713413cfa |+| 0xaf3af05049477f19 |+| 0xb145fcc97f5c61d4 |+| 0xb3510942b57fe52b |+| 0xb55c15bbebb2091e |+| 0xb767223521f2cdad |+| 0xb9722eae584232d8 |+| 0xbb7d3b278ea0389f |+| 0xbd8847a0c50cdf02 |+| 0xbf935419fb882601 |+| 0xc19e609332120d9c |+| 0xc3a96d0c68aa95d3 |+| 0xc5b479859f51bea6 |+| 0xc7bf85fed6078815 |+| 0xc9ca92780ccbf220 |+| 0xcbd59ef1439efcc7 |+| 0xcde0ab6a7a80a80a |+| 0xcfebb7e3b170f3e9 |+| 0xd1f6c45ce86fe064 |+| 0xd401d0d61f7d6d7b |+| 0xd60cdd4f56999b2e |+| 0xd817e9c88dc4697d |+| 0xda22f641c4fdd868 |+| 0xdc2e02bafc45e7ef |+| 0xde390f34339c9812 |+| 0xe0441bad6b01e8d1 |+| 0xe24f2826a275da2c |+| 0xe45a349fd9f86c23 |+| 0xe665411911899eb6 |+| 0xe8704d92492971e5 |+| 0xea7b5a0b80d7e5b0 |+| 0xec866684b894fa17 |+| 0xee9172fdf060af1a |+| 0xf09c7f77283b04b9 |+| 0xf2a78bf06023faf4 |+| 0xf4b29869981b91cb |+| 0xf6bda4e2d021c93e |+| done
private theorem cost_5_0 : Band 5 62 5 0 :=
  0x7a3f3693ebac9d67 |+| 0x7a35762d1438fb1f |+| 0x7a2bb5c63cc845c3 |+| 0x7a21f55f655a7d53 |+| 0x7a1834f88defa1cf |+| 0x7a0e7491b687b337 |+| 0x7a04b42adf22b18b |+| 0x79faf3c407c09ccb |+| 0x79f1335d306174f7 |+| 0x79e772f659053a0f |+| 0x79ddb28f81abec13 |+| 0x79d3f228aa558b03 |+| 0x79ca31c1d30216df |+| 0x79c0715afbb18fa7 |+| 0x79b6b0f42463f55b |+| 0x79acf08d4d1947fb |+| 0x79a3302675d18787 |+| 0x79996fbf9e8cb3ff |+| 0x798faf58c74acd63 |+| 0x7985eef1f00bd3b3 |+| 0x797c2e8b18cfc6ef |+| 0x79726e244196a717 |+| 0x7968adbd6a60742b |+| 0x795eed56932d2e2b |+| 0x79552cefbbfcd517 |+| 0x794b6c88e4cf68ef |+| 0x7941ac220da4e9b3 |+| 0x7937ebbb367d5763 |+| 0x792e2b545f58b1ff |+| 0x79246aed8836f987 |+| 0x791aaa86b1182dfb |+| 0x7910ea1fd9fc4f5b |+| 0x790729b902e35da7 |+| 0x78fd69522bcd58df |+| 0x78f3a8eb54ba4103 |+| 0x78e9e8847daa1613 |+| 0x78e0281da69cd80f |+| 0x78d667b6cf9286f7 |+| 0x78cca74ff88b22cb |+| 0x78c2e6e92186ab8b |+| 0x78b926824a852137 |+| 0x78af661b738683cf |+| 0x78a5a5b49c8ad353 |+| 0x789be54dc5920fc3 |+| 0x789224e6ee9c391f |+| 0x7888648017a94f67 |+| 0x787ea41940b9529b |+| 0x7874e3b269cc42bb |+| 0x786b234b92e21fc7 |+| 0x786162e4bbfae9bf |+| 0x7857a27de516a0a3 |+| 0x784de2170e354473 |+| 0x784421b03756d52f |+| 0x783a6149607b52d7 |+| 0x7830a0e289a2bd6b |+| 0x7826e07bb2cd14eb |+| 0x781d2014dbfa5957 |+| done
private theorem cost_5_1 : Band 4 62 5 1 :=
  0x7f06e5d61f55cdf9 |+| 0x7efd256a34aee6de |+| 0x810320aaf2497b89 |+| 0x83091bebafe6fd20 |+| 0x850f172c6d876ba3 |+| 0x8715126d2b2ac712 |+| 0x891b0dade8d10f6d |+| 0x8b2108eea67a44b4 |+| 0x8d27042f642666e7 |+| 0x8f2cff7021d57606 |+| 0x9132fab0df877211 |+| 0x9338f5f19d3c5b08 |+| 0x953ef1325af430eb |+| 0x9744ec7318aef3ba |+| 0x994ae7b3d66ca375 |+| 0x9b50e2f4942d401c |+| 0x9d56de3551f0c9af |+| 0x9f5cd9760fb7402e |+| 0xa162d4b6cd80a399 |+| 0xa368cff78b4cf3f0 |+| 0xa56ecb38491c3133 |+| 0xa774c67906ee5b62 |+| 0xa97ac1b9c4c3727d |+| 0xab80bcfa829b7684 |+| 0xad86b83b40766777 |+| 0xaf8cb37bfe544556 |+| 0xb192aebcbc351021 |+| 0xb398a9fd7a18c7d8 |+| 0xb59ea53e37ff6c7b |+| 0xb7a4a07ef5e8fe0a |+| 0xb9aa9bbfb3d57c85 |+| 0xbbb0970071c4e7ec |+| 0xbdb692412fb7403f |+| 0xbfbc8d81edac857e |+| 0xc1c288c2aba4b7a9 |+| 0xc3c88403699fd6c0 |+| 0xc5ce7f44279de2c3 |+| 0xc7d47a84e59edbb2 |+| 0xc9da75c5a3a2c18d |+| 0xcbe0710661a99454 |+| 0xcde66c471fb35407 |+| 0xcfec6787ddc000a6 |+| 0xd1f262c89bcf9a31 |+| 0xd3f85e0959e220a8 |+| 0xd5fe594a17f7940b |+| 0xd804548ad60ff45a |+| 0xda0a4fcb942b4195 |+| 0xdc104b0c52497bbc |+| 0xde16464d106aa2cf |+| 0xe01c418dce8eb6ce |+| 0xe2223cce8cb5b7b9 |+| 0xe428380f4adfa590 |+| 0xe62e3350090c8053 |+| 0xe8342e90c73c4802 |+| 0xea3a29d1856efc9d |+| 0xec40251243a49e24 |+| 0xee46205301dd2c97 |+| 0xf04c1b93c018a7f6 |+| done
private theorem cost_5_2 : Band 3 62 5 2 :=
  0x82bc908ccbcd21be |+| 0x82b2d04c0324a5c5 |+| 0x82a9100b3a7da042 |+| 0x8644fdf33fccdb55 |+| 0x89e0ebdb452ab704 |+| 0x8d7cd9c34a97334f |+| 0x9118c7ab50125036 |+| 0x94b4b593559c0db9 |+| 0x9850a37b5b346bd8 |+| 0x9bec916360db6a93 |+| 0x9f887f4b669109ea |+| 0xa3246d336c5549dd |+| 0xa6c05b1b72282a6c |+| 0xaa5c49037809ab97 |+| 0xadf836eb7df9cd5e |+| 0xb19424d383f88fc1 |+| 0xb53012bb8a05f2c0 |+| 0xb8cc00a39021f65b |+| 0xbc67ee8b964c9a92 |+| 0xc003dc739c85df65 |+| 0xc39fca5ba2cdc4d4 |+| 0xc73bb843a9244adf |+| 0xcad7a62baf897186 |+| 0xce739413b5fd38c9 |+| 0xd20f81fbbc7fa0a8 |+| 0xd5ab6fe3c310a923 |+| 0xd9475dcbc9b0523a |+| 0xdce34bb3d05e9bed |+| 0xe07f399bd71b863c |+| 0xe41b2783dde71127 |+| 0xe7b7156be4c13cae |+| 0xeb530353ebaa08d1 |+| 0xeeeef13bf2a17590 |+| 0xf28adf23f9a782eb |+| 0xf626cd0c00bc30e2 |+| 0xf9c2baf407df7f75 |+| 0xfd5ea8dc0f116ea4 |+| 0x100fa96c41651fe6f |+| 0x1049684ac1da12ed6 |+| 0x10832729424feffd9 |+| 0x10bce607c2c6b7178 |+| 0x10f6a4e6433e683b3 |+| 0x113063c4c3b70368a |+| 0x116a22a34430889fd |+| 0x11a3e181c4aaf7e0c |+| 0x11dda0604526512b7 |+| 0x12175f3ec5a2947fe |+| 0x12511e1d461fc1de1 |+| 0x128adcfbc69dd9460 |+| 0x12c49bda471cdab7b |+| 0x12fe5ab8c79cc6332 |+| 0x13381997481d9bb85 |+| 0x1371d875c89f5b474 |+| 0x13ab9754492204dff |+| 0x13e55632c9a598826 |+| 0x141f15114a2a162e9 |+| 0x1458d3efcaaf7de48 |+| 0x149292ce4b35cfa43 |+| 0x14cc51accbbd0b6da |+| done
private theorem cost_6_0 : Band 6 61 6 0 :=
  0x7a08acf1500b226d |+| 0x79feeeabf97c0415 |+| 0x79f53066a2efd2a9 |+| 0x79eb72214c668e29 |+| 0x79e1b3dbf5e03695 |+| 0x79d7f5969f5ccbed |+| 0x79ce375148dc4e31 |+| 0x79c4790bf25ebd61 |+| 0x79babac69be4197d |+| 0x79b0fc81456c6285 |+| 0x79a73e3beef79879 |+| 0x799d7ff69885bb59 |+| 0x7993c1b14216cb25 |+| 0x798a036bebaac7dd |+| 0x798045269541b181 |+| 0x797686e13edb8811 |+| 0x796cc89be8784b8d |+| 0x79630a569217fbf5 |+| 0x79594c113bba9949 |+| 0x794f8dcbe5602389 |+| 0x7945cf868f089ab5 |+| 0x793c114138b3fecd |+| 0x793252fbe2624fd1 |+| 0x792894b68c138dc1 |+| 0x791ed67135c7b89d |+| 0x7915182bdf7ed065 |+| 0x790b59e68938d519 |+| 0x79019ba132f5c6b9 |+| 0x78f7dd5bdcb5a545 |+| 0x78ee1f16867870bd |+| 0x78e460d1303e2921 |+| 0x78daa28bda06ce71 |+| 0x78d0e44683d260ad |+| 0x78c726012da0dfd5 |+| 0x78bd67bbd7724be9 |+| 0x78b3a9768146a4e9 |+| 0x78a9eb312b1dead5 |+| 0x78a02cebd4f81dad |+| 0x78966ea67ed53d71 |+| 0x788cb06128b54a21 |+| 0x7882f21bd29843bd |+| 0x787933d67c7e2a45 |+| 0x786f75912666fdb9 |+| 0x7865b74bd052be19 |+| 0x785bf9067a416b65 |+| 0x78523ac12433059d |+| 0x78487c7bce278cc1 |+| 0x783ebe36781f00d1 |+| 0x7834fff1221961cd |+| 0x782b41abcc16afb5 |+| 0x782183667616ea89 |+| 0x7817c521201a1249 |+| 0x780e06dbca2026f5 |+| 0x780448967429288d |+| 0x77fa8a511e351711 |+| done
private theorem cost_6_1 : Band 5 61 6 1 :=
  0x81a0e330abf0a014 |+| 0x819724dc1c09762f |+| 0x843f8342e6af4d02 |+| 0x86e7e1a9b15810c1 |+| 0x899040107c03c16c |+| 0x8c389e7746b25f03 |+| 0x8ee0fcde1163e986 |+| 0x91895b44dc1860f5 |+| 0x9431b9aba6cfc550 |+| 0x96da1812718a1697 |+| 0x998276793c4754ca |+| 0x9c2ad4e007077fe9 |+| 0x9ed33346d1ca97f4 |+| 0xa17b91ad9c909ceb |+| 0xa423f01467598ece |+| 0xa6cc4e7b32256d9d |+| 0xa974ace1fcf43958 |+| 0xac1d0b48c7c5f1ff |+| 0xaec569af929a9792 |+| 0xb16dc8165d722a11 |+| 0xb416267d284ca97c |+| 0xb6be84e3f32a15d3 |+| 0xb966e34abe0a6f16 |+| 0xbc0f41b188edb545 |+| 0xbeb7a01853d3e860 |+| 0xc15ffe7f1ebd0867 |+| 0xc4085ce5e9a9155a |+| 0xc6b0bb4cb4980f39 |+| 0xc95919b37f89f604 |+| 0xcc01781a4a7ec9bb |+| 0xcea9d68115768a5e |+| 0xd15234e7e07137ed |+| 0xd3fa934eab6ed268 |+| 0xd6a2f1b5766f59cf |+| 0xd94b501c4172ce22 |+| 0xdbf3ae830c792f61 |+| 0xde9c0ce9d7827d8c |+| 0xe1446b50a28eb8a3 |+| 0xe3ecc9b76d9de0a6 |+| 0xe695281e38aff595 |+| 0xe93d868503c4f770 |+| 0xebe5e4ebcedce637 |+| 0xee8e435299f7c1ea |+| 0xf136a1b965158a89 |+| 0xf3df002030364014 |+| 0xf6875e86fb59e28b |+| 0xf92fbcedc68071ee |+| 0xfbd81b5491a9ee3d |+| 0xfe8079bb5cd65778 |+| 0x10128d8222805ad9f |+| 0x103d13688f337f0b2 |+| 0x1067994efbe6d20b1 |+| 0x10921f35689a53d9c |+| 0x10bca51bd54e04773 |+| 0x10e72b024201e3e36 |+| 0x1111b0e8aeb5f21e5 |+| done
private theorem cost_6_2 : Band 4 61 6 2 :=
  0x88d39bbdb667c977 |+| 0x88c9dd94487f0ab4 |+| 0x88c01f6ada97c267 |+| 0x8df201f599426c3a |+| 0x9323e48057fbb6a9 |+| 0x9855c70b16c3a1b4 |+| 0x9d87a995d59a2d5b |+| 0xa2b98c20947f599e |+| 0xa7eb6eab5373267d |+| 0xad1d5136127593f8 |+| 0xb24f33c0d186a20f |+| 0xb781164b90a650c2 |+| 0xbcb2f8d64fd4a011 |+| 0xc1e4db610f118ffc |+| 0xc716bdebce5d2083 |+| 0xcc48a0768db751a6 |+| 0xd17a83014d202365 |+| 0xd6ac658c0c9795c0 |+| 0xdbde4816cc1da8b7 |+| 0xe1102aa18bb25c4a |+| 0xe6420d2c4b55b079 |+| 0xeb73efb70b07a544 |+| 0xf0a5d241cac83aab |+| 0xf5d7b4cc8a9770ae |+| 0xfb0997574a75474d |+| 0x1003b79e20a61be88 |+| 0x1056d5c6cca5cd65f |+| 0x10a9f3ef78a668ed2 |+| 0x10fd121824a7ee7e1 |+| 0x11503040d0aa5e18c |+| 0x11a34e697cadb7bd3 |+| 0x11f66c9228b1fb6b6 |+| 0x12498abad4b729235 |+| 0x129ca8e380bd40e50 |+| 0x12efc70c2cc442b07 |+| 0x1342e534d8cc2e85a |+| 0x1396035d84d504649 |+| 0x13e9218630dec44d4 |+| 0x143c3faedce96e3fb |+| 0x148f5dd788f5023be |+| 0x14e27c0035018041d |+| 0x15359a28e10ee8518 |+| 0x1588b8518d1d3a6af |+| 0x15dbd67a392c768e2 |+| 0x162ef4a2e53c9cbb1 |+| 0x168212cb914dacf1c |+| 0x16d530f43d5fa7323 |+| 0x17284f1ce9728b7c6 |+| 0x177b6d45958659d05 |+| 0x17ce8b6e419b122e0 |+| 0x1821a996edb0b4957 |+| 0x1874c7bf99c74106a |+| 0x18c7e5e845deb7819 |+| 0x191b0410f1f718064 |+| 0x196e22399e106294b |+| 0x19c140624a2a972ce |+| 0x1a145e8af645b5ced |+| done
private theorem cost_6_3 : Band 3 61 6 3 :=
  0x8ab1574059741b1f |+| 0x8aa799420d89c77e |+| 0x8a9ddb43c1a0ea53 |+| 0x8a941d4575b9839e |+| 0x906d74e2ddd872f3 |+| 0x9646cc80461d6a44 |+| 0x9c20241dae886991 |+| 0xa1f97bbb171970da |+| 0xa7d2d3587fd0801f |+| 0xadac2af5e8ad9760 |+| 0xb385829351b0b69d |+| 0xb95eda30bad9ddd6 |+| 0xbf3831ce24290d0b |+| 0xc511896b8d9e443c |+| 0xcaeae108f7398369 |+| 0xd0c438a660faca92 |+| 0xd69d9043cae219b7 |+| 0xdc76e7e134ef70d8 |+| 0xe2503f7e9f22cff5 |+| 0xe829971c097c370e |+| 0xee02eeb973fba623 |+| 0xf3dc4656dea11d34 |+| 0xf9b59df4496c9c41 |+| 0xff8ef591b45e234a |+| 0x105684d2f1f75b24f |+| 0x10b41a4cc8ab34950 |+| 0x1111afc69f616e84d |+| 0x116f4540761a08f46 |+| 0x11ccdaba4cd503e3b |+| 0x122a703423925f52c |+| 0x128805adfa521b419 |+| 0x12e59b27d11437b02 |+| 0x134330a1a7d8b49e7 |+| 0x13a0c61b7e9f920c8 |+| 0x13fe5b955568cffa5 |+| 0x145bf10f2c346e67e |+| 0x14b9868903026d553 |+| 0x15171c02d9d2ccc24 |+| 0x1574b17cb0a58caf1 |+| 0x15d246f6877aad1ba |+| 0x162fdc705e522e07f |+| 0x168d71ea352c0f740 |+| 0x16eb07640c08515fd |+| 0x17489cdde2e6f3cb6 |+| 0x17a63257b9c7f6b6b |+| 0x1803c7d190ab5a21c |+| 0x18615d4b67911e0c9 |+| 0x18bef2c53e7942772 |+| 0x191c883f1563c7617 |+| 0x197a1db8ec50accb8 |+| 0x19d7b332c33ff2b55 |+| 0x1a3548ac9a31991ee |+| 0x1a92de267125a0083 |+| 0x1af073a0481c07714 |+| 0x1b4e091a1f14cf5a1 |+| 0x1bab9e93f60ff7c2a |+| 0x1c09340dcd0d80aaf |+| 0x1c66c987a40d6a130 |+| done
private theorem cost_7_0 : Band 7 59 7 0 :=
  0x79d26ad350d9a6cb |+| 0x79c8ae84592f2acb |+| 0x79bef23561879bb7 |+| 0x79b535e669e2f98f |+| 0x79ab799772414453 |+| 0x79a1bd487aa27c03 |+| 0x799800f98306a09f |+| 0x798e44aa8b6db227 |+| 0x7984885b93d7b09b |+| 0x797acc0c9c449bfb |+| 0x79710fbda4b47447 |+| 0x7967536ead27397f |+| 0x795d971fb59ceba3 |+| 0x7953dad0be158ab3 |+| 0x794a1e81c69116af |+| 0x79406232cf0f8f97 |+| 0x7936a5e3d790f56b |+| 0x792ce994e015482b |+| 0x79232d45e89c87d7 |+| 0x791970f6f126b46f |+| 0x790fb4a7f9b3cdf3 |+| 0x7905f8590243d463 |+| 0x78fc3c0a0ad6c7bf |+| 0x78f27fbb136ca807 |+| 0x78e8c36c1c05753b |+| 0x78df071d24a12f5b |+| 0x78d54ace2d3fd667 |+| 0x78cb8e7f35e16a5f |+| 0x78c1d2303e85eb43 |+| 0x78b815e1472d5913 |+| 0x78ae59924fd7b3cf |+| 0x78a49d435884fb77 |+| 0x789ae0f46135300b |+| 0x789124a569e8518b |+| 0x78876856729e5ff7 |+| 0x787dac077b575b4f |+| 0x7873efb884134393 |+| 0x786a33698cd218c3 |+| 0x7860771a9593dadf |+| 0x7856bacb9e5889e7 |+| 0x784cfe7ca72025db |+| 0x7843422dafeaaebb |+| 0x783985deb8b82487 |+| 0x782fc98fc188873f |+| 0x78260d40ca5bd6e3 |+| 0x781c50f1d3321373 |+| 0x781294a2dc0b3cef |+| 0x7808d853e4e75357 |+| 0x77ff1c04edc656ab |+| 0x77f55fb5f6a846eb |+| 0x77eba366ff8d2417 |+| 0x77e1e7180874ee2f |+| done
private theorem cost_7_1 : Band 6 59 7 1 :=
  0x84dd947009f860b7 |+| 0x84d3d807b2d11270 |+| 0x881e9969688249d3 |+| 0x8b695acb1e366e22 |+| 0x8eb41c2cd3ed7f5d |+| 0x91fedd8e89a77d84 |+| 0x95499ef03f646897 |+| 0x98946051f5244096 |+| 0x9bdf21b3aae70581 |+| 0x9f29e31560acb758 |+| 0xa274a4771675561b |+| 0xa5bf65d8cc40e1ca |+| 0xa90a273a820f5a65 |+| 0xac54e89c37e0bfec |+| 0xaf9fa9fdedb5125f |+| 0xb2ea6b5fa38c51be |+| 0xb6352cc159667e09 |+| 0xb97fee230f439740 |+| 0xbccaaf84c5239d63 |+| 0xc01570e67b069072 |+| 0xc360324830ec706d |+| 0xc6aaf3a9e6d53d54 |+| 0xc9f5b50b9cc0f727 |+| 0xcd40766d52af9de6 |+| 0xd08b37cf08a13191 |+| 0xd3d5f930be95b228 |+| 0xd720ba92748d1fab |+| 0xda6b7bf42a877a1a |+| 0xddb63d55e084c175 |+| 0xe100feb79684f5bc |+| 0xe44bc0194c8816ef |+| 0xe796817b028e250e |+| 0xeae142dcb8972019 |+| 0xee2c043e6ea30810 |+| 0xf176c5a024b1dcf3 |+| 0xf4c18701dac39ec2 |+| 0xf80c486390d84d7d |+| 0xfb5709c546efe924 |+| 0xfea1cb26fd0a71b7 |+| 0x101ec8c88b327e736 |+| 0x105374dea694849a1 |+| 0x108820f4c1f6b98f8 |+| 0x10bccd0add591d53b |+| 0x10f17920f8bbafe6a |+| 0x11262537141e71485 |+| 0x115ad14d2f816178c |+| 0x118f7d634ae48077f |+| 0x11c429796647ce45e |+| 0x11f8d58f81ab4ae29 |+| 0x122d81a59d0ef64e0 |+| 0x12622dbbb872d0883 |+| 0x1296d9d1d3d6d9912 |+| 0x12cb85e7ef3b1168d |+| done
private theorem cost_7_2 : Band 5 59 7 2 :=
  0x9080f7abc795bd48 |+| 0x90773b6e926cda23 |+| 0x906d7f315d456d74 |+| 0x97355633b34ba46f |+| 0x9dfd2d3609607c06 |+| 0xa4c504385f83f439 |+| 0xab8cdb3ab5b60d08 |+| 0xb254b23d0bf6c673 |+| 0xb91c893f6246207a |+| 0xbfe46041b8a41b1d |+| 0xc6ac37440f10b65c |+| 0xcd740e46658bf237 |+| 0xd43be548bc15ceae |+| 0xdb03bc4b12ae4bc1 |+| 0xe1cb934d69556970 |+| 0xe8936a4fc00b27bb |+| 0xef5b415216cf86a2 |+| 0xf62318546da28625 |+| 0xfceaef56c4842644 |+| 0x103b2c6591b7466ff |+| 0x10a7a9d5b72734856 |+| 0x11142745dc980ca49 |+| 0x1180a4b60209cecd8 |+| 0x11ed2226277c7b003 |+| 0x12599f964cf0113ca |+| 0x12c61d0672649182d |+| 0x13329a7697d9fbd2c |+| 0x139f17e6bd50502c7 |+| 0x140b9556e2c78e8fe |+| 0x147812c7083fb6fd1 |+| 0x14e490372db8c9740 |+| 0x15510da75332c5f4b |+| 0x15bd8b1778adac7f2 |+| 0x162a08879e297d135 |+| 0x169685f7c3a637b14 |+| 0x17030367e923dc58f |+| 0x176f80d80ea26b0a6 |+| 0x17dbfe483421e3c59 |+| 0x18487bb859a2468a8 |+| 0x18b4f9287f2393593 |+| 0x19217698a4a5ca31a |+| 0x198df408ca28eb13d |+| 0x19fa7178efacf5ffc |+| 0x1a66eee91531eaf57 |+| 0x1ad36c593ab7c9f4e |+| 0x1b3fe9c9603e92fe1 |+| 0x1bac673985c646110 |+| 0x1c18e4a9ab4ee32db |+| 0x1c856219d0d86a542 |+| 0x1cf1df89f662db845 |+| 0x1d5e5cfa1bee36be4 |+| 0x1dcada6a417a7c01f |+| 0x1e3757da6707ab4f6 |+| 0x1ea3d54a8c95c4a69 |+| done
private theorem cost_7_3 : Band 4 59 7 3 :=
  0x95cc94d1eccbe94c |+| 0x95c2d8bfd9a17149 |+| 0x95b91cadc6786fbc |+| 0x95af609bb350e4a5 |+| 0x9e0d2b75c97f9d5a |+| 0xa66af64fdfd45e0b |+| 0xaec8c129f64f26b8 |+| 0xb7268c040ceff761 |+| 0xbf8456de23b6d006 |+| 0xc7e221b83aa3b0a7 |+| 0xd03fec9251b69944 |+| 0xd89db76c68ef89dd |+| 0xe0fb8246804e8272 |+| 0xe9594d2097d38303 |+| 0xf1b717faaf7e8b90 |+| 0xfa14e2d4c74f9c19 |+| 0x10272adaedf46b49e |+| 0x10ad07888f763d51f |+| 0x1132e43630fa6fd9c |+| 0x11b8c0e3d28102e15 |+| 0x123e9d917409f668a |+| 0x12c47a3f15954a6fb |+| 0x134a56ecb722fef68 |+| 0x13d0339a58b313fd1 |+| 0x14561047fa4589836 |+| 0x14dbecf59bda5f897 |+| 0x1561c9a33d71960f4 |+| 0x15e7a650df0b2d14d |+| 0x166d82fe80a7249a2 |+| 0x16f35fac22457c9f3 |+| 0x17793c59c3e635240 |+| 0x17ff190765894e289 |+| 0x1884f5b5072ec7ace |+| 0x190ad262a8d6a1b0f |+| 0x1990af104a80dc34c |+| 0x1a168bbdec2d77385 |+| 0x1a9c686b8ddc72bba |+| 0x1b2245192f8dcebeb |+| 0x1ba821c6d1418b418 |+| 0x1c2dfe7472f7a8441 |+| 0x1cb3db2214b025c66 |+| 0x1d39b7cfb66b03c87 |+| 0x1dbf947d5828424a4 |+| 0x1e45712af9e7e14bd |+| 0x1ecb4dd89ba9e0cd2 |+| 0x1f512a863d6e40ce3 |+| 0x1fd70733df35014f0 |+| 0x205ce3e180fe224f9 |+| 0x20e2c08f22c9a3cfe |+| 0x21689d3cc49785cff |+| 0x21ee79ea6667c84fc |+| 0x22745698083a6b4f5 |+| 0x22fa3345aa0f6ecea |+| 0x23800ff34be6d2cdb |+| 0x2405eca0edc0974c8 |+| done
private theorem cost_8_0 : Band 8 57 8 0 :=
  0x799bf626f042b9f5 |+| 0x79923bf9797cc1e5 |+| 0x798881cc02b9b6c1 |+| 0x797ec79e8bf99889 |+| 0x79750d71153c673d |+| 0x796b53439e8222dd |+| 0x7961991627cacb69 |+| 0x7957dee8b11660e1 |+| 0x794e24bb3a64e345 |+| 0x79446a8dc3b65295 |+| 0x793ab0604d0aaed1 |+| 0x7930f632d661f7f9 |+| 0x79273c055fbc2e0d |+| 0x791d81d7e919510d |+| 0x7913c7aa727960f9 |+| 0x790a0d7cfbdc5dd1 |+| 0x7900534f85424795 |+| 0x78f699220eab1e45 |+| 0x78ecdef49816e1e1 |+| 0x78e324c721859269 |+| 0x78d96a99aaf72fdd |+| 0x78cfb06c346bba3d |+| 0x78c5f63ebde33189 |+| 0x78bc3c11475d95c1 |+| 0x78b281e3d0dae6e5 |+| 0x78a8c7b65a5b24f5 |+| 0x789f0d88e3de4ff1 |+| 0x7895535b6d6467d9 |+| 0x788b992df6ed6cad |+| 0x7881df0080795e6d |+| 0x787824d30a083d19 |+| 0x786e6aa5939a08b1 |+| 0x7864b0781d2ec135 |+| 0x785af64aa6c666a5 |+| 0x78513c1d3060f901 |+| 0x784781efb9fe7849 |+| 0x783dc7c2439ee47d |+| 0x78340d94cd423d9d |+| 0x782a536756e883a9 |+| 0x78209939e091b6a1 |+| 0x7816df0c6a3dd685 |+| 0x780d24def3ece355 |+| 0x78036ab17d9edd11 |+| 0x77f9b0840753c3b9 |+| 0x77eff656910b974d |+| 0x77e63c291ac657cd |+| 0x77dc81fba4840539 |+| 0x77d2c7ce2e449f91 |+| 0x77c90da0b80826d5 |+| done
private theorem cost_8_1 : Band 7 57 8 1 :=
  0x88bc68c9e9eb3d66 |+| 0x88b2ae78ed83ac55 |+| 0x8c9fd300b04025e0 |+| 0x908cf78872ff8c57 |+| 0x947a1c1035c1dfba |+| 0x98674097f8872009 |+| 0x9c54651fbb4f4d44 |+| 0xa04189a77e1a676b |+| 0xa42eae2f40e86e7e |+| 0xa81bd2b703b9627d |+| 0xac08f73ec68d4368 |+| 0xaff61bc68964113f |+| 0xb3e3404e4c3dcc02 |+| 0xb7d064d60f1a73b1 |+| 0xbbbd895dd1fa084c |+| 0xbfaaade594dc89d3 |+| 0xc397d26d57c1f846 |+| 0xc784f6f51aaa53a5 |+| 0xcb721b7cdd959bf0 |+| 0xcf5f4004a083d127 |+| 0xd34c648c6374f34a |+| 0xd739891426690259 |+| 0xdb26ad9be95ffe54 |+| 0xdf13d223ac59e73b |+| 0xe300f6ab6f56bd0e |+| 0xe6ee1b3332567fcd |+| 0xeadb3fbaf5592f78 |+| 0xeec86442b85ecc0f |+| 0xf2b588ca7b675592 |+| 0xf6a2ad523e72cc01 |+| 0xfa8fd1da01812f5c |+| 0xfe7cf661c4927fa3 |+| 0x1026a1ae987a6bcd6 |+| 0x106573f714abde6f5 |+| 0x10a4463f90dd7fe00 |+| 0x10e318880d0f501f7 |+| 0x1121ead089414f2da |+| 0x1160bd1905737d0a9 |+| 0x119f8f6181a5d9b64 |+| 0x11de61a9fdd86530b |+| 0x121d33f27a0b1f79e |+| 0x125c063af63e0891d |+| 0x129ad883727120788 |+| 0x12d9aacbeea4672df |+| 0x13187d146ad7dcb22 |+| 0x13574f5ce70b81051 |+| 0x139621a5633f5426c |+| 0x13d4f3eddf7356173 |+| 0x1413c6365ba786d66 |+| 0x1452987ed7dbe6645 |+| done
private theorem cost_8_2 : Band 6 57 8 2 :=
  0x99c3fcd55e28c8c5 |+| 0x99ba42af83bfa2d6 |+| 0x99b08889a957f35d |+| 0xa20e542eb8b99918 |+| 0xaa6c1fd3c829df6f |+| 0xb2c9eb78d7a8c662 |+| 0xbb27b71de7364df1 |+| 0xc38582c2f6d2761c |+| 0xcbe34e68067d3ee3 |+| 0xd4411a0d1636a846 |+| 0xdc9ee5b225feb245 |+| 0xe4fcb15735d55ce0 |+| 0xed5a7cfc45baa817 |+| 0xf5b848a155ae93ea |+| 0xfe16144665b12059 |+| 0x10673dfeb75c24d64 |+| 0x10ed1ab9085e21b0b |+| 0x1172f77359610894e |+| 0x11f8d42daa64d982d |+| 0x127eb0e7fb69947a8 |+| 0x13048da24c6f397bf |+| 0x138a6a5c9d75c8872 |+| 0x14104716ee7d419c1 |+| 0x149623d13f85a4bac |+| 0x151c008b908ef1e33 |+| 0x15a1dd45e19929156 |+| 0x1627ba0032a44a515 |+| 0x16ad96ba83b055970 |+| 0x17337374d4bd4ae67 |+| 0x17b9502f25cb2a3fa |+| 0x183f2ce976d9f3a29 |+| 0x18c509a3c7e9a70f4 |+| 0x194ae65e18fa4485b |+| 0x19d0c3186a0bcc05e |+| 0x1a569fd2bb1e3d8fd |+| 0x1adc7c8d0c3199238 |+| 0x1b6259475d45dec0f |+| 0x1be83601ae5b0e682 |+| 0x1c6e12bbff7128191 |+| 0x1cf3ef7650882bd3c |+| 0x1d79cc30a1a019983 |+| 0x1dffa8eaf2b8f1666 |+| 0x1e8585a543d2b33e5 |+| 0x1f0b625f94ed5f200 |+| 0x1f913f19e608f50b7 |+| 0x20171bd437257500a |+| 0x209cf88e8842deff9 |+| 0x2122d548d96133084 |+| 0x21a8b2032a80711ab |+| 0x222e8ebd7ba09936e |+| 0x22b46b77ccc1ab5cd |+| done
private theorem cost_8_3 : Band 5 57 8 3 :=
  0xa3803b2b8e6f7325 |+| 0xa3768130d604b858 |+| 0xa36cc7361d9b7401 |+| 0xa3630d3b6533a620 |+| 0xae4a5e8612342ffd |+| 0xb931afd0bf5ac1d6 |+| 0xc419011b6ca75bab |+| 0xcf0052661a19fd7c |+| 0xd9e7a3b0c7b2a749 |+| 0xe4cef4fb75715912 |+| 0xefb64646235612d7 |+| 0xfa9d9790d160d498 |+| 0x10584e8db7f919e55 |+| 0x1106c3a262de8700e |+| 0x11b538b70dc6549c3 |+| 0x1263adcbb8b082b74 |+| 0x131222e0639d11521 |+| 0x13c097f50e8c006ca |+| 0x146f0d09b97d5006f |+| 0x151d821e647100210 |+| 0x15cbf7330f6710bad |+| 0x167a6c47ba5f81d46 |+| 0x1728e15c655a536db |+| 0x17d7567110578586c |+| 0x1885cb85bb57181f9 |+| 0x1934409a66590b382 |+| 0x19e2b5af115d5ed07 |+| 0x1a912ac3bc6412e88 |+| 0x1b3f9fd8676d27805 |+| 0x1bee14ed12789c97e |+| 0x1c9c8a01bd86722f3 |+| 0x1d4aff166896a8464 |+| 0x1df9742b13a93edd1 |+| 0x1ea7e93fbebe35f3a |+| 0x1f565e5469d58d89f |+| 0x2004d36914ef45a00 |+| 0x20b3487dc00b5e35d |+| 0x2161bd926b29d74b6 |+| 0x221032a7164ab0e0b |+| 0x22bea7bbc16deaf5c |+| 0x236d1cd06c93858a9 |+| 0x241b91e517bb809f2 |+| 0x24ca06f9c2e5dc337 |+| 0x25787c0e6e1298478 |+| 0x2626f1231941b4db5 |+| 0x26d56637c47331eee |+| 0x2783db4c6fa70f823 |+| 0x283250611add4d954 |+| 0x28e0c575c615ec281 |+| 0x298f3a8a7150eb3aa |+| 0x2a3daf9f1c8e4accf |+| 0x2aec24b3c7ce0adf0 |+| done
private theorem cost_8_4 : Band 4 57 8 4 :=
  0xa6056bd7b39d9095 |+| 0xa5fbb2081d3140ea |+| 0xa5f1f83886c667b5 |+| 0xa5e83e68f05d04f6 |+| 0xa5de849959f518ad |+| 0xb16d4c12dca739e8 |+| 0xbcfc138c5fa27e2f |+| 0xc88adb05e2e6e582 |+| 0xd419a27f66746fe1 |+| 0xdfa869f8ea4b1d4c |+| 0xeb3731726e6aedc3 |+| 0xf6c5f8ebf2d3e146 |+| 0x10254c0657785f7d5 |+| 0x10de387defc813170 |+| 0x119724f5881c58e17 |+| 0x1250116d207530dca |+| 0x1308fde4b8d29b089 |+| 0x13c1ea5c513497654 |+| 0x147ad6d3e99b25f2b |+| 0x1533c34b820646b0e |+| 0x15ecafc31a75f99fd |+| 0x16a59c3ab2ea3ebf8 |+| 0x175e88b24b63160ff |+| 0x18177529e3e07f912 |+| 0x18d061a17c627b431 |+| 0x19894e1914e90925c |+| 0x1a423a90ad7429393 |+| 0x1afb27084603db7d6 |+| 0x1bb4137fde981ff25 |+| 0x1c6cfff77730f6980 |+| 0x1d25ec6f0fce5f6e7 |+| 0x1dded8e6a8705a75a |+| 0x1e97c55e4116e7ad9 |+| 0x1f50b1d5d9c207164 |+| 0x20099e4d7271b8afb |+| 0x20c28ac50b25fc79e |+| 0x217b773ca3ded274d |+| 0x223463b43c9c3aa08 |+| 0x22ed502bd55e34fcf |+| 0x23a63ca36e24c18a2 |+| 0x245f291b06efe0481 |+| 0x251815929fbf9136c |+| 0x25d1020a3893d4563 |+| 0x2689ee81d16ca9a66 |+| 0x2742daf96a4a11275 |+| 0x27fbc771032c0ad90 |+| 0x28b4b3e89c1296bb7 |+| 0x296da06034fdb4cea |+| 0x2a268cd7cded65129 |+| 0x2adf794f66e1a7874 |+| 0x2b9865c6ffda7c2cb |+| 0x2c51523e98d7e302e |+| 0x2d0a3eb631d9dc09d |+| done
private theorem cost_9_0 : Band 9 55 9 0 :=
  0x7965bda383459b7f |+| 0x795c056c6b6445c7 |+| 0x79524d355385dcfb |+| 0x794894fe3baa611b |+| 0x793edcc723d1d227 |+| 0x793524900bfc301f |+| 0x792b6c58f4297b03 |+| 0x7921b421dc59b2d3 |+| 0x7917fbeac48cd78f |+| 0x790e43b3acc2e937 |+| 0x79048b7c94fbe7cb |+| 0x78fad3457d37d34b |+| 0x78f11b0e6576abb7 |+| 0x78e762d74db8710f |+| 0x78ddaaa035fd2353 |+| 0x78d3f2691e44c283 |+| 0x78ca3a32068f4e9f |+| 0x78c081faeedcc7a7 |+| 0x78b6c9c3d72d2d9b |+| 0x78ad118cbf80807b |+| 0x78a35955a7d6c047 |+| 0x7899a11e902fecff |+| 0x788fe8e7788c06a3 |+| 0x788630b060eb0d33 |+| 0x787c7879494d00af |+| 0x7872c04231b1e117 |+| 0x7869080b1a19ae6b |+| 0x785f4fd4028468ab |+| 0x7855979ceaf20fd7 |+| 0x784bdf65d362a3ef |+| 0x7842272ebbd624f3 |+| 0x78386ef7a44c92e3 |+| 0x782eb6c08cc5edbf |+| 0x7824fe8975423587 |+| 0x781b46525dc16a3b |+| 0x78118e1b46438bdb |+| 0x7807d5e42ec89a67 |+| 0x77fe1dad175095df |+| 0x77f46575ffdb7e43 |+| 0x77eaad3ee8695393 |+| 0x77e0f507d0fa15cf |+| 0x77d73cd0b98dc4f7 |+| 0x77cd8499a224610b |+| 0x77c3cc628abdea0b |+| 0x77ba142b735a5ff7 |+| 0x77b05bf45bf9c2cf |+| done
private theorem cost_9_1 : Band 8 55 9 1 :=
  0x8d3de5acf274d7a5 |+| 0x8d342d482ecd2232 |+| 0x91c3b4cadc94fc4d |+| 0x96533c4d8a5fc354 |+| 0x9ae2c3d0382d7747 |+| 0x9f724b52e5fe1826 |+| 0xa401d2d593d1a5f1 |+| 0xa8915a5841a820a8 |+| 0xad20e1daef81884b |+| 0xb1b0695d9d5ddcda |+| 0xb63ff0e04b3d1e55 |+| 0xbacf7862f91f4cbc |+| 0xbf5effe5a704680f |+| 0xc3ee876854ec704e |+| 0xc87e0eeb02d76579 |+| 0xcd0d966db0c54790 |+| 0xd19d1df05eb61693 |+| 0xd62ca5730ca9d282 |+| 0xdabc2cf5baa07b5d |+| 0xdf4bb478689a1124 |+| 0xe3db3bfb169693d7 |+| 0xe86ac37dc4960376 |+| 0xecfa4b0072986001 |+| 0xf189d283209da978 |+| 0xf6195a05cea5dfdb |+| 0xfaa8e1887cb1032a |+| 0xff38690b2abf1365 |+| 0x103c7f08dd8d0108c |+| 0x10857781086e3fa9f |+| 0x10ce6ff9334fad19e |+| 0x111768715e3149589 |+| 0x116060e9891314660 |+| 0x11a95961b3f50e423 |+| 0x11f251d9ded736ed2 |+| 0x123b4a5209b98e66d |+| 0x128442ca349c14af4 |+| 0x12cd3b425f7ec9c67 |+| 0x131633ba8a61adac6 |+| 0x135f2c32b544c0611 |+| 0x13a824aae02801e48 |+| 0x13f11d230b0b7236b |+| 0x143a159b35ef1157a |+| 0x14830e1360d2df475 |+| 0x14cc068b8bb6dc05c |+| 0x1514ff03b69b0792f |+| 0x155df77be17f61eee |+| 0x15a6eff40c63eb199 |+| done
private theorem cost_9_2 : Band 7 55 9 2 :=
  0xa49d47607278ef62 |+| 0xa4938f26d0cfa511 |+| 0xa489d6ed2f27d136 |+| 0xae7d9709d5e50419 |+| 0xb87157267cb0d798 |+| 0xc2651743238b4bb3 |+| 0xcc58d75fca74606a |+| 0xd64c977c716c15bd |+| 0xe040579918726bac |+| 0xea3417b5bf876237 |+| 0xf427d7d266aaf95e |+| 0xfe1b97ef0ddd3121 |+| 0x1080f580bb51e0980 |+| 0x1120318285c6d827b |+| 0x11bf6d84503cb9c12 |+| 0x125ea9861ab385645 |+| 0x12fde587e52b3b114 |+| 0x139d2189afa3dac7f |+| 0x143c5d8b7a1d64886 |+| 0x14db998d4497d8529 |+| 0x157ad58f0f1336268 |+| 0x161a1190d98f7e043 |+| 0x16b94d92a40cafeba |+| 0x175889946e8acbdcd |+| 0x17f7c5963909d1d7c |+| 0x189701980389c1dc7 |+| 0x19363d99ce0a9beae |+| 0x19d5799b988c60031 |+| 0x1a74b59d630f0e250 |+| 0x1b13f19f2d92a650b |+| 0x1bb32da0f81728862 |+| 0x1c5269a2c29c94c55 |+| 0x1cf1a5a48d22eb0e4 |+| 0x1d90e1a657aa2b60f |+| 0x1e301da8223255bd6 |+| 0x1ecf59a9ecbb6a239 |+| 0x1f6e95abb74568938 |+| 0x200dd1ad81d0510d3 |+| 0x20ad0daf4c5c2390a |+| 0x214c49b116e8e01dd |+| 0x21eb85b2e17686b4c |+| 0x228ac1b4ac0517557 |+| 0x2329fdb6769491ffe |+| 0x23c939b84124f6b41 |+| 0x246875ba0bb645720 |+| 0x2507b1bbd6487e39b |+| 0x25a6edbda0dba10b2 |+| 0x264629bf6b6fade65 |+| done
private theorem cost_9_3 : Band 6 55 9 3 :=
  0xb3bdc410341cab7e |+| 0xb3b40c01b471cc4f |+| 0xb3aa53f334c86396 |+| 0xb3a09be4b5207153 |+| 0xc1117374d6f2eac0 |+| 0xce824b04f8eb6c29 |+| 0xdbf322951b09f58e |+| 0xe963fa253d4e86ef |+| 0xf6d4d1b55fb9204c |+| 0x10445a9458249c1a5 |+| 0x111b680d5a5006afa |+| 0x11f275865c7dd1c4b |+| 0x12c982ff5eadfd598 |+| 0x13a0907860e0896e1 |+| 0x14779df1631576026 |+| 0x154eab6a654cc3167 |+| 0x1625b8e3678670aa4 |+| 0x16fcc65c69c27ebdd |+| 0x17d3d3d56c00ed512 |+| 0x18aae14e6e41bc643 |+| 0x1981eec77084ebf70 |+| 0x1a58fc4072ca7c099 |+| 0x1b3009b975126c9be |+| 0x1c071732775cbdadf |+| 0x1cde24ab79a96f3fc |+| 0x1db532247bf881515 |+| 0x1e8c3f9d7e49f3e2a |+| 0x1f634d16809dc6f3b |+| 0x203a5a8f82f3fa848 |+| 0x21116808854c8e951 |+| 0x21e8758187a783256 |+| 0x22bf82fa8a04d8357 |+| 0x239690738c648dc54 |+| 0x246d9dec8ec6a3d4d |+| 0x2544ab65912b1a642 |+| 0x261bb8de9391f1733 |+| 0x26f2c65795fb29020 |+| 0x27c9d3d09866c1109 |+| 0x28a0e1499ad4b99ee |+| 0x2977eec29d4512acf |+| 0x2a4efc3b9fb7cc3ac |+| 0x2b2609b4a22ce6485 |+| 0x2bfd172da4a460d5a |+| 0x2cd424a6a71e3be2b |+| 0x2dab321fa99a776f8 |+| 0x2e823f98ac19137c1 |+| 0x2f594d11ae9a10086 |+| 0x30305a8ab11d6d147 |+| 0x31076803b3a32aa04 |+| done
private theorem cost_9_4 : Band 5 55 9 4 :=
  0xba9f57206557afd6 |+| 0xba959f3d07ab3bc9 |+| 0xba8be759aa003e32 |+| 0xba822f764c56b711 |+| 0xba787792eeaea666 |+| 0xc97f44682e0d2939 |+| 0xd886113d6db4cf18 |+| 0xe78cde12ada59803 |+| 0xf693aae7eddf83fa |+| 0x1059a77bd2e6292fd |+| 0x114a144926f2ec50c |+| 0x123a81167b0441a27 |+| 0x132aede3cf1a2924e |+| 0x141b5ab12334a2d81 |+| 0x150bc77e7753aebc0 |+| 0x15fc344bcb774cd0b |+| 0x16eca1191f9f7d162 |+| 0x17dd0de673cc3f8c5 |+| 0x18cd7ab3c7fd94334 |+| 0x19bde7811c337b0af |+| 0x1aae544e706df4136 |+| 0x1b9ec11bc4acff4c9 |+| 0x1c8f2de918f09cb68 |+| 0x1d7f9ab66d38cc513 |+| 0x1e700783c1858e1ca |+| 0x1f60745115d6e218d |+| 0x2050e11e6a2cc845c |+| 0x21414debbe8740a37 |+| 0x2231bab912e64b31e |+| 0x232227866749e7f11 |+| 0x24129453bbb216e10 |+| 0x25030121101ed801b |+| 0x25f36dee64902b532 |+| 0x26e3dabbb90610d55 |+| 0x27d447890d8088884 |+| 0x28c4b45661ff926bf |+| 0x29b52123b6832e806 |+| 0x2aa58df10b0b5cc59 |+| 0x2b95fabe5f981d3b8 |+| 0x2c86678bb4296fe23 |+| 0x2d76d45908bf54b9a |+| 0x2e6741265d59cbc1d |+| 0x2f57adf3b1f8d4fac |+| 0x30481ac1069c70647 |+| 0x3138878e5b449dfee |+| 0x3228f45baff15dca1 |+| 0x3319612904a2afc60 |+| 0x3409cdf6595893f2b |+| 0x34fa3ac3ae130a502 |+| 0x35eaa79102d212de5 |+| done
private theorem cost_10_0 : Band 10 52 10 0 :=
  0x792b6f99c60f8b09 |+| 0x7921b9af51129ad9 |+| 0x791803c4dc189795 |+| 0x790e4dda6721813d |+| 0x790497eff22d57d1 |+| 0x78fae2057d3c1b51 |+| 0x78f12c1b084dcbbd |+| 0x78e7763093626915 |+| 0x78ddc0461e79f359 |+| 0x78d40a5ba9946a89 |+| 0x78ca547134b1cea5 |+| 0x78c09e86bfd21fad |+| 0x78b6e89c4af55da1 |+| 0x78ad32b1d61b8881 |+| 0x78a37cc76144a04d |+| 0x7899c6dcec70a505 |+| 0x789010f2779f96a9 |+| 0x78865b0802d17539 |+| 0x787ca51d8e0640b5 |+| 0x7872ef33193df91d |+| 0x78693948a4789e71 |+| 0x785f835e2fb630b1 |+| 0x7855cd73baf6afdd |+| 0x784c1789463a1bf5 |+| 0x7842619ed18074f9 |+| 0x7838abb45cc9bae9 |+| 0x782ef5c9e815edc5 |+| 0x78253fdf73650d8d |+| 0x781b89f4feb71a41 |+| 0x7811d40a8a0c13e1 |+| 0x78081e201563fa6d |+| 0x77fe6835a0becde5 |+| 0x77f4b24b2c1c8e49 |+| 0x77eafc60b77d3b99 |+| 0x77e1467642e0d5d5 |+| 0x77d7908bce475cfd |+| 0x77cddaa159b0d111 |+| 0x77c424b6e51d3211 |+| 0x77ba6ecc708c7ffd |+| 0x77b0b8e1fbfebad5 |+| 0x77a702f78773e299 |+| 0x779d4d0d12ebf749 |+| done
private theorem cost_10_1 : Band 9 52 10 1 :=
  0x9261910625bfbee8 |+| 0x9257dab8bcd7c6ab |+| 0x9789c56177aae2ee |+| 0x9cbbb00a3280ec1d |+| 0xa1ed9ab2ed59e238 |+| 0xa71f855ba835c53f |+| 0xac51700463149532 |+| 0xb1835aad1df65211 |+| 0xb6b54555d8dafbdc |+| 0xbbe72ffe93c29293 |+| 0xc1191aa74ead1636 |+| 0xc64b0550099a86c5 |+| 0xcb7ceff8c48ae440 |+| 0xd0aedaa17f7e2ea7 |+| 0xd5e0c54a3a7465fa |+| 0xdb12aff2f56d8a39 |+| 0xe0449a9bb0699b64 |+| 0xe57685446b68997b |+| 0xeaa86fed266a847e |+| 0xefda5a95e16f5c6d |+| 0xf50c453e9c772148 |+| 0xfa3e2fe75781d30f |+| 0xff701a90128f71c2 |+| 0x104a20538cd9ffd61 |+| 0x109d3efe188b375ec |+| 0x10f05da8a43c9db63 |+| 0x11437c532fee32dc6 |+| 0x11969afdbb9ff6d15 |+| 0x11e9b9a84751e9950 |+| 0x123cd852d3040b277 |+| 0x128ff6fd5eb65b88a |+| 0x12e315a7ea68dab89 |+| 0x13363452761b88b74 |+| 0x138952fd01ce6584b |+| 0x13dc71a78d817120e |+| 0x142f90521934ab8bd |+| 0x1482aefca4e814c58 |+| 0x14d5cda7309baccdf |+| 0x1528ec51bc4f73a52 |+| 0x157c0afc4803694b1 |+| 0x15cf29a6d3b78dbfc |+| 0x162248515f6be1033 |+| 0x167566fbeb2063156 |+| done
private theorem cost_10_2 : Band 8 52 10 2 :=
  0xb10c4682b5045ea3 |+| 0xb10290606e1ad188 |+| 0xb0f8da3e2732bae3 |+| 0xbc828efd874b5c86 |+| 0xc80c43bce7729ec5 |+| 0xd395f87c47a881a0 |+| 0xdf1fad3ba7ed0517 |+| 0xeaa961fb0840292a |+| 0xf63316ba68a1edd9 |+| 0x101bccb79c9125324 |+| 0x10d4680392991590b |+| 0x118d034f88a1eff8e |+| 0x12459e9b7eabb46ad |+| 0x12fe39e774b662e68 |+| 0x13b6d5336ac1fb6bf |+| 0x146f707f60ce7dfb2 |+| 0x15280bcb56dbea941 |+| 0x15e0a7174cea4136c |+| 0x1699426342f981e33 |+| 0x1751ddaf3909ac996 |+| 0x180a78fb2f1ac1595 |+| 0x18c31447252cc0230 |+| 0x197baf931b3fa8f67 |+| 0x1a344adf11537bd3a |+| 0x1aece62b076838ba9 |+| 0x1ba58176fd7ddfab4 |+| 0x1c5e1cc2f39470a5b |+| 0x1d16b80ee9abeba9e |+| 0x1dcf535adfc450b7d |+| 0x1e87eea6d5dd9fcf8 |+| 0x1f4089f2cbf7d8f0f |+| 0x1ff9253ec212fc1c2 |+| 0x20b1c08ab82f09511 |+| 0x216a5bd6ae4c008fc |+| 0x2222f722a469e1d83 |+| 0x22db926e9a88ad2a6 |+| 0x23942dba90a862865 |+| 0x244cc90686c901ec0 |+| 0x250564527cea8b5b7 |+| 0x25bdff9e730cfed4a |+| 0x26769aea69305c579 |+| 0x272f36365f54a3e44 |+| 0x27e7d1825579d57ab |+| 0x28a06cce4b9ff11ae |+| done
private theorem cost_10_3 : Band 7 52 10 3 :=
  0xc68487fe3ca55deb |+| 0xc67ad20717ba3bf2 |+| 0xc6711c0ff2d0906f |+| 0xc6676618cde85b62 |+| 0xd661c419868ca5f7 |+| 0xe65c221a3f56f888 |+| 0xf656801af8475315 |+| 0x10650de1bb15db59e |+| 0x1164b3c1c6a9a2023 |+| 0x126459a1d23fc92a4 |+| 0x1363ff81ddd850d21 |+| 0x1463a561e97338f9a |+| 0x15634b41f51081a0f |+| 0x1662f12200b02ac80 |+| 0x176297020c52346ed |+| 0x18623ce217f69e956 |+| 0x1961e2c2239d693bb |+| 0x1a6188a22f469461c |+| 0x1b612e823af220079 |+| 0x1c60d46246a00c2d2 |+| 0x1d607a42525058d27 |+| 0x1e6020225e0305f78 |+| 0x1f5fc60269b8139c5 |+| 0x205f6be2756f81c0e |+| 0x215f11c2812950653 |+| 0x225eb7a28ce57f894 |+| 0x235e5d8298a40f2d1 |+| 0x245e0362a464ff50a |+| 0x255da942b0284ff3f |+| 0x265d4f22bbee01170 |+| 0x275cf502c7b612b9d |+| 0x285c9ae2d38084dc6 |+| 0x295c40c2df4d577eb |+| 0x2a5be6a2eb1c8aa0c |+| 0x2b5b8c82f6ee1e429 |+| 0x2c5b326302c212642 |+| 0x2d5ad8430e9867057 |+| 0x2e5a7e231a711c268 |+| 0x2f5a2403264c31c75 |+| 0x3059c9e33229a7e7e |+| 0x31596fc33e097e883 |+| 0x325915a349ebb5a84 |+| 0x3358bb8355d04d481 |+| 0x3458616361b74567a |+| 0x355807436da09e06f |+| done
private theorem cost_10_4 : Band 6 52 10 4 :=
  0xd2ca5058fabc492b |+| 0xd2c09a8cf7cf9254 |+| 0xd2b6e4c0f4e451f3 |+| 0xd2ad2ef4f1fa8808 |+| 0xd2a37928ef123493 |+| 0xe5275e8dd3df20c6 |+| 0xf7ab43f2b8f53005 |+| 0x10a2f29579e546250 |+| 0x11cb30ebc83fcb7a7 |+| 0x12f36f42169ee300a |+| 0x141bad9865028cb79 |+| 0x1543ebeeb36ac89f4 |+| 0x166c2a4501d796b7b |+| 0x1794689b5048f700e |+| 0x18bca6f19ebee97ad |+| 0x19e4e547ed396e258 |+| 0x1b0d239e3bb88500f |+| 0x1c3561f48a3c2e0d2 |+| 0x1d5da04ad8c4694a1 |+| 0x1e85dea1275136b7c |+| 0x1fae1cf775e296563 |+| 0x20d65b4dc47888256 |+| 0x21fe99a413130c255 |+| 0x2326d7fa61b222560 |+| 0x244f1650b055cab77 |+| 0x257754a6fefe0549a |+| 0x269f92fd4daad20c9 |+| 0x27c7d1539c5c31004 |+| 0x28f00fa9eb122224b |+| 0x2a184e0039cca579e |+| 0x2b408c56888bbaffd |+| 0x2c68caacd74f62b68 |+| 0x2d91090326179c9df |+| 0x2eb9475974e468b62 |+| 0x2fe185afc3b5c6ff1 |+| 0x3109c406128bb778c |+| 0x3232025c61663a233 |+| 0x335a40b2b0454efe6 |+| 0x34827f08ff28f60a5 |+| 0x35aabd5f4e112f470 |+| 0x36d2fbb59cfdfab47 |+| 0x37fb3a0bebef5852a |+| 0x392378623ae548219 |+| 0x3a4bb6b889dfca214 |+| 0x3b73f50ed8dede51b |+| 0x3c9c336527e284b2e |+| done
private theorem cost_10_5 : Band 5 52 10 5 :=
  0xd5f6f9fcf014277f |+| 0xd5ed445c0f25dbca |+| 0xd5e38ebb2e39068b |+| 0xd5d9d91a4d4da7c2 |+| 0xd5d023796c63bf6f |+| 0xd5c66dd88b7b4d92 |+| 0xe8f1cad9a36ee657 |+| 0xfc1d27dabbda70e8 |+| 0x10f4884dbd4bded45 |+| 0x12273e1dcee195b6e |+| 0x1359f3ede07ecbb63 |+| 0x148ca9bdf22380d24 |+| 0x15bf5f8e03cfb50b1 |+| 0x16f2155e15836860a |+| 0x1824cb2e273e9ad2f |+| 0x195780fe39014c620 |+| 0x1a8a36ce4acb7d0dd |+| 0x1bbcec9e5c9d2cd66 |+| 0x1cefa26e6e765bbbb |+| 0x1e22583e805709bdc |+| 0x1f550e0e923f36dc9 |+| 0x2087c3dea42ee3182 |+| 0x21ba79aeb6260e707 |+| 0x22ed2f7ec824b8e58 |+| 0x241fe54eda2ae2775 |+| 0x25529b1eec388b25e |+| 0x268550eefe4db2f13 |+| 0x27b806bf106a59d94 |+| 0x28eabc8f228e7fde1 |+| 0x2a1d725f34ba24ffa |+| 0x2b50282f46ed493df |+| 0x2c82ddff5927ec990 |+| 0x2db593cf6b6a0f10d |+| 0x2ee8499f7db3b0a56 |+| 0x301aff6f9004d156b |+| 0x314db53fa25d7124c |+| 0x32806b0fb4bd900f9 |+| 0x33b320dfc7252e172 |+| 0x34e5d6afd9944b3b7 |+| 0x36188c7fec0ae77c8 |+| 0x374b424ffe8902da5 |+| 0x387df820110e9d54e |+| 0x39b0adf0239bb6ec3 |+| 0x3ae363c036304fa04 |+| 0x3c16199048cc67711 |+| 0x3d48cf605b6ffe5ea |+| 0x3e7b85306e1b1468f |+| done
private theorem cost_11_0 : Band 11 50 11 0 :=
  0x78f5465ebfb1e23b |+| 0x78eb926aa9999463 |+| 0x78e1de7693843377 |+| 0x78d82a827d71bf77 |+| 0x78ce768e67623863 |+| 0x78c4c29a51559e3b |+| 0x78bb0ea63b4bf0ff |+| 0x78b15ab2254530af |+| 0x78a7a6be0f415d4b |+| 0x789df2c9f94076d3 |+| 0x78943ed5e3427d47 |+| 0x788a8ae1cd4770a7 |+| 0x7880d6edb74f50f3 |+| 0x787722f9a15a1e2b |+| 0x786d6f058b67d84f |+| 0x7863bb1175787f5f |+| 0x785a071d5f8c135b |+| 0x7850532949a29443 |+| 0x78469f3533bc0217 |+| 0x783ceb411dd85cd7 |+| 0x7833374d07f7a483 |+| 0x78298358f219d91b |+| 0x781fcf64dc3efa9f |+| 0x78161b70c667090f |+| 0x780c677cb092046b |+| 0x7802b3889abfecb3 |+| 0x77f8ff9484f0c1e7 |+| 0x77ef4ba06f248407 |+| 0x77e597ac595b3313 |+| 0x77dbe3b84394cf0b |+| 0x77d22fc42dd157ef |+| 0x77c87bd01810cdbf |+| 0x77bec7dc0253307b |+| 0x77b513e7ec988023 |+| 0x77ab5ff3d6e0bcb7 |+| 0x77a1abffc12be637 |+| 0x7797f80bab79fca3 |+| 0x778e441795cafffb |+| 0x77849023801ef03f |+| done
private theorem cost_11_1 : Band 10 50 11 1 :=
  0x9827d98cd8cb32c3 |+| 0x981e252ba8a31624 |+| 0x9df272cf4e8192f7 |+| 0xa3c6c072f462fcb6 |+| 0xa99b0e169a475361 |+| 0xaf6f5bba402e96f8 |+| 0xb543a95de618c77b |+| 0xbb17f7018c05e4ea |+| 0xc0ec44a531f5ef45 |+| 0xc6c09248d7e8e68c |+| 0xcc94dfec7ddecabf |+| 0xd2692d9023d79bde |+| 0xd83d7b33c9d359e9 |+| 0xde11c8d76fd204e0 |+| 0xe3e6167b15d39cc3 |+| 0xe9ba641ebbd82192 |+| 0xef8eb1c261df934d |+| 0xf562ff6607e9f1f4 |+| 0xfb374d09adf73d87 |+| 0x1010b9aad54077606 |+| 0x106dfe850fa1a9b71 |+| 0x10cb435f4a030adc8 |+| 0x1128883984649ad0b |+| 0x1185cd13bec65993a |+| 0x11e311edf92847255 |+| 0x124056c8338a6385c |+| 0x129d9ba26decaeb4f |+| 0x12fae07ca84f28b2e |+| 0x13582556e2b1d17f9 |+| 0x13b56a311d14a91b0 |+| 0x1412af0b5777af853 |+| 0x146ff3e591dae4be2 |+| 0x14cd38bfcc3e48c5d |+| 0x152a7d9a06a1db9c4 |+| 0x1587c27441059d417 |+| 0x15e5074e7b698db56 |+| 0x16424c28b5cdacf81 |+| 0x169f9102f031fb098 |+| 0x16fcd5dd2a9677e9b |+| 0x175a1ab764fb2398a |+| done
private theorem cost_11_2 : Band 9 50 11 2 :=
  0xbf117faacc76b80c |+| 0xbf07cb74be4d068f |+| 0xbefe173eb024cb88 |+| 0xcc1dc075a798fa53 |+| 0xd93d69ac9f1bc9ba |+| 0xe65d12e396ad39bd |+| 0xf37cbc1a8e4d4a5c |+| 0x1009c655185fbfb97 |+| 0x10dbc0e887db94d6e |+| 0x11adbb7bf75853fe1 |+| 0x127fb60f66d5fd2f0 |+| 0x1351b0a2d6549069b |+| 0x1423ab3645d40dae2 |+| 0x14f5a5c9b55474fc5 |+| 0x15c7a05d24d5c6544 |+| 0x16999af0945801b5f |+| 0x176b958403db27216 |+| 0x183d9017735f36969 |+| 0x190f8aaae2e430158 |+| 0x19e1853e526a139e3 |+| 0x1ab37fd1c1f0e130a |+| 0x1b857a65317898ccd |+| 0x1c5774f8a1013a72c |+| 0x1d296f8c108ac6227 |+| 0x1dfb6a1f80153bdbe |+| 0x1ecd64b2efa09b9f1 |+| 0x1f9f5f465f2ce56c0 |+| 0x207159d9ceba1942b |+| 0x2143546d3e4837232 |+| 0x22154f00add73f0d5 |+| 0x22e749941d6731014 |+| 0x23b944278cf80cfef |+| 0x248b3ebafc89d3066 |+| 0x255d394e6c1c83179 |+| 0x262f33e1dbb01d328 |+| 0x27012e754b44a1573 |+| 0x27d32908bada0f85a |+| 0x28a5239c2a7067bdd |+| 0x29771e2f9a07a9ffc |+| 0x2a4918c3099fd64b7 |+| 0x2b1b13567938eca0e |+| done
private theorem cost_11_3 : Band 8 50 11 3 :=
  0xdbd5231ba0618de0 |+| 0xdbcb6f10b4364785 |+| 0xdbc1bb05c80c77a0 |+| 0xdbb806fadbe41e31 |+| 0xee3beb41095a5856 |+| 0x100bfcf8736f69a77 |+| 0x11343b3cd64b8e494 |+| 0x125c7981392a136ad |+| 0x1384b7c59c0af90c2 |+| 0x14acf609feee3f2d3 |+| 0x15d5344e61d3e5ce0 |+| 0x16fd7292c4bbecee9 |+| 0x1825b0d727a6548ee |+| 0x194def1b8a931caef |+| 0x1a762d5fed82454ec |+| 0x1b9e6ba45073ce6e5 |+| 0x1cc6a9e8b367b80da |+| 0x1deee82d165e022cb |+| 0x1f1726717956accb8 |+| 0x203f64b5dc51b7ea1 |+| 0x2167a2fa3f4f23886 |+| 0x228fe13ea24eefa67 |+| 0x23b81f8305511c444 |+| 0x24e05dc76855a961d |+| 0x26089c0bcb5c96ff2 |+| 0x2730da502e65e51c3 |+| 0x28591894917193b90 |+| 0x298156d8f47fa2d59 |+| 0x2aa9951d57901271e |+| 0x2bd1d361baa2e28df |+| 0x2cfa11a61db81329c |+| 0x2e224fea80cfa4455 |+| 0x2f4a8e2ee3e995e0a |+| 0x3072cc734705e7fbb |+| 0x319b0ab7aa249a968 |+| 0x32c348fc0d45adb11 |+| 0x33eb87407069214b6 |+| 0x3513c584d38ef5657 |+| 0x363c03c936b729ff4 |+| 0x3764420d99e1bf18d |+| 0x388c8051fd0eb4b22 |+| 0x39b4be96603e0acb3 |+| done
private theorem cost_11_4 : Band 7 50 11 4 :=
  0xee72be3ba2c72938 |+| 0xee690a5bd89a4dff |+| 0xee5f567c0e6ee93c |+| 0xee55a29c4444faef |+| 0xee4beebc7a1c8318 |+| 0x1044cec85e257f713 |+| 0x11a4dea4f4adc8e1a |+| 0x1304ee818b3aa482d |+| 0x1464fe5e21cc1254c |+| 0x15c50e3ab86212577 |+| 0x17251e174efca48ae |+| 0x18852df3e59bc8ef1 |+| 0x19e53dd07c3f7f840 |+| 0x1b454dad12e7c849b |+| 0x1ca55d89a994a3402 |+| 0x1e056d66404610675 |+| 0x1f657d42d6fc0fbf4 |+| 0x20c58d1f6db6a147f |+| 0x22259cfc0475c5016 |+| 0x2385acd89b397aeb9 |+| 0x24e5bcb53201c3068 |+| 0x2645cc91c8ce9d523 |+| 0x27a5dc6e5fa009cea |+| 0x2905ec4af676087bd |+| 0x2a65fc278d509959c |+| 0x2bc60c04242fbc687 |+| 0x2d261be0bb1371a7e |+| 0x2e862bbd51fbb9181 |+| 0x2fe63b99e8e892b90 |+| 0x31464b767fd9fe8ab |+| 0x32a65b5316cffc8d2 |+| 0x34066b2fadca8cc05 |+| 0x35667b0c44c9af244 |+| 0x36c68ae8dbcd63b8f |+| 0x38269ac572d5aa7e6 |+| 0x3986aaa209e283749 |+| 0x3ae6ba7ea0f3ee9b8 |+| 0x3c46ca5b3809ebf33 |+| 0x3da6da37cf247b7ba |+| 0x3f06ea1466439d34d |+| 0x4066f9f0fd67511ec |+| 0x41c709cd948f97397 |+| 0x432719aa2bbc6f84e |+| done
private theorem cost_11_5 : Band 6 50 11 5 :=
  0xf6ea4bcf28ee8188 |+| 0xf6e0981a80c01171 |+| 0xf6d6e465d89317d0 |+| 0xf6cd30b1306794a5 |+| 0xf6c37cfc883d87f0 |+| 0xf6b9c947e014f1b1 |+| 0x10e50be14f477ba16 |+| 0x125e7b2e209527447 |+| 0x13d7ea7af1ea52044 |+| 0x155159c7c346fbe0d |+| 0x16cac91494ab24da2 |+| 0x184438616616ccf03 |+| 0x19bda7ae3789f4230 |+| 0x1b3716fb09049a729 |+| 0x1cb08647da86bfdee |+| 0x1e29f594ac106467f |+| 0x1fa364e17da1880dc |+| 0x211cd42e4f3a2ad05 |+| 0x2296437b20da4cafa |+| 0x240fb2c7f281edabb |+| 0x25892214c4310dc48 |+| 0x2702916195e7acfa1 |+| 0x287c00ae67a5cb4c6 |+| 0x29f56ffb396b68bb7 |+| 0x2b6edf480b3885474 |+| 0x2ce84e94dd0d20efd |+| 0x2e61bde1aee93bb52 |+| 0x2fdb2d2e80ccd5973 |+| 0x31549c7b52b7ee960 |+| 0x32ce0bc824aa86b19 |+| 0x34477b14f6a49de9e |+| 0x35c0ea61c8a6343ef |+| 0x373a59ae9aaf49b0c |+| 0x38b3c8fb6cbfde3f5 |+| 0x3a2d38483ed7f1eaa |+| 0x3ba6a79510f784b2b |+| 0x3d2016e1e31e96978 |+| 0x3e99862eb54d27991 |+| 0x4012f57b878337b76 |+| 0x418c64c859c0c6f27 |+| 0x4305d4152c05d54a4 |+| 0x447f4361fe5262bed |+| 0x45f8b2aed0a66f502 |+| 0x477221fba301fafe3 |+| done
private theorem cost_12_0 : Band 12 47 12 0 :=
  0x78bb07f3ad1b0a9d |+| 0x78b1564c39e7224d |+| 0x78a7a4a4c6b626e9 |+| 0x789df2fd53881871 |+| 0x78944155e05cf6e5 |+| 0x788a8fae6d34c245 |+| 0x7880de06fa0f7a91 |+| 0x78772c5f86ed1fc9 |+| 0x786d7ab813cdb1ed |+| 0x7863c910a0b130fd |+| 0x785a17692d979cf9 |+| 0x785065c1ba80f5e1 |+| 0x7846b41a476d3bb5 |+| 0x783d0272d45c6e75 |+| 0x783350cb614e8e21 |+| 0x78299f23ee439ab9 |+| 0x781fed7c7b3b943d |+| 0x78163bd508367aad |+| 0x780c8a2d95344e09 |+| 0x7802d88622350e51 |+| 0x77f926deaf38bb85 |+| 0x77ef75373c3f55a5 |+| 0x77e5c38fc948dcb1 |+| 0x77dc11e8565550a9 |+| 0x77d26040e364b18d |+| 0x77c8ae997076ff5d |+| 0x77befcf1fd8c3a19 |+| 0x77b54b4a8aa461c1 |+| 0x77ab99a317bf7655 |+| 0x77a1e7fba4dd77d5 |+| 0x7798365431fe6641 |+| 0x778e84acbf224199 |+| 0x7784d3054c4909dd |+| 0x777b215dd972bf0d |+| 0x77716fb6669f6129 |+| done
private theorem cost_12_1 : Band 11 47 12 1 :=
  0x9e8c6d91c7c472d6 |+| 0x9e82bb73145bf505 |+| 0xa4f96c67e9459598 |+| 0xab701d5cbe322317 |+| 0xb1e6ce5193219d82 |+| 0xb85d7f46681404d9 |+| 0xbed4303b3d09591c |+| 0xc54ae13012019a4b |+| 0xcbc19224e6fcc866 |+| 0xd2384319bbfae36d |+| 0xd8aef40e90fbeb60 |+| 0xdf25a50365ffe03f |+| 0xe59c55f83b06c20a |+| 0xec1306ed101090c1 |+| 0xf289b7e1e51d4c64 |+| 0xf90068d6ba2cf4f3 |+| 0xff7719cb8f3f8a6e |+| 0x105edcac064550cd5 |+| 0x10c647bb5396d7c28 |+| 0x112db2caa0e88d867 |+| 0x11951dd9ee3a72192 |+| 0x11fc88e93b8c857a9 |+| 0x1263f3f888dec7aac |+| 0x12cb5f07d63138a9b |+| 0x1332ca172383d8776 |+| 0x139a352670d6a713d |+| 0x1401a035be29a47f0 |+| 0x14690b450b7cd0b8f |+| 0x14d0765458d02bc1a |+| 0x1537e163a623b5991 |+| 0x159f4c72f3776e3f4 |+| 0x1606b78240cb55b43 |+| 0x166e22918e1f6bf7e |+| 0x16d58da0db73b10a5 |+| 0x173cf8b028c824eb8 |+| 0x17a463bf761cc79b7 |+| done
private theorem cost_12_2 : Band 10 47 12 2 :=
  0xceac78c5bafa8b11 |+| 0xcea2c6a7079096ca |+| 0xce991488542818f9 |+| 0xdd4eb26204f7b684 |+| 0xec04503bb5d5f4ab |+| 0xfab9ee1566c2d36e |+| 0x1096f8bef17be52cd |+| 0x1182529c8c8c872c8 |+| 0x126dac7a279e1335f |+| 0x13590657c2b089492 |+| 0x144460355dc3e9661 |+| 0x152fba12f8d8338cc |+| 0x161b13f093ed67bd3 |+| 0x17066dce2f0385f76 |+| 0x17f1c7abca1a8e3b5 |+| 0x18dd2189653280890 |+| 0x19c87b67004b5ce07 |+| 0x1ab3d5449b652341a |+| 0x1b9f2f22367fd3ac9 |+| 0x1c8a88ffd19b6e214 |+| 0x1d75e2dd6cb7f29fb |+| 0x1e613cbb07d56127e |+| 0x1f4c9698a2f3b9b9d |+| 0x2037f0763e12fc558 |+| 0x21234a53d93328faf |+| 0x220ea43174543faa2 |+| 0x22f9fe0f0f7640631 |+| 0x23e557ecaa992b25c |+| 0x24d0b1ca45bcfff23 |+| 0x25bc0ba7e0e1bec86 |+| 0x26a765857c0767a85 |+| 0x2792bf63172dfa920 |+| 0x287e1940b25577857 |+| 0x2969731e4d7dde82a |+| 0x2a54ccfbe8a72f899 |+| 0x2b4026d983d16a9a4 |+| 0x2c2b80b71efc8fb4b |+| done
private theorem cost_12_3 : Band 9 47 12 3 :=
  0xf3af049e0fcf68e1 |+| 0xf3a552aa7e63dfbc |+| 0xf39ba0b6ecf9cd0d |+| 0xf391eec35b9130d4 |+| 0x1089f597a1fd93c21 |+| 0x11dacc430e4474f6a |+| 0x132ba2ee7a8db6aaf |+| 0x147c7999e6d958df0 |+| 0x15cd504553275b92d |+| 0x171e26f0bf77bec66 |+| 0x186efd9c2bca8279b |+| 0x19bfd447981fa6acc |+| 0x1b10aaf304772b5f9 |+| 0x1c61819e70d110922 |+| 0x1db25849dd2d56447 |+| 0x1f032ef5498bfc768 |+| 0x205405a0b5ed03285 |+| 0x21a4dc4c22506a59e |+| 0x22f5b2f78eb6320b3 |+| 0x244689a2fb1e5a3c4 |+| 0x2597604e6788e2ed1 |+| 0x26e836f9d3f5cc1da |+| 0x28390da5406515cdf |+| 0x2989e450acd6bffe0 |+| 0x2adabafc194acaadd |+| 0x2c2b91a785c135dd6 |+| 0x2d7c6852f23a018cb |+| 0x2ecd3efe5eb52dbbc |+| 0x301e15a9cb32ba6a9 |+| 0x316eec5537b2a7992 |+| 0x32bfc300a434f5477 |+| 0x341099ac10b9a3758 |+| 0x356170577d40b2235 |+| 0x36b24702e9ca2150e |+| 0x38031dae5655f0fe3 |+| 0x3953f459c2e4212b4 |+| 0x3aa4cb052f74b1d81 |+| 0x3bf5a1b09c07a304a |+| done
private theorem cost_12_4 : Band 8 47 12 4 :=
  0x10d97f946bc4a1b91 |+| 0x10d8e477e4cdcfd8e |+| 0x10d8495b5dd715601 |+| 0x10d7ae3ed6e0724ea |+| 0x10d713224fe9e6a49 |+| 0x126ef487e0c4847a4 |+| 0x1406d5ed71a3b480b |+| 0x159eb753028776b7e |+| 0x173698b8936fcb1fd |+| 0x18ce7a1e245cb1b88 |+| 0x1a665b83b54e2a81f |+| 0x1bfe3ce94644357c2 |+| 0x1d961e4ed73ed2a71 |+| 0x1f2dffb4683e0202c |+| 0x20c5e119f941c38f3 |+| 0x225dc27f8a4a174c6 |+| 0x23f5a3e51b56fd3a5 |+| 0x258d854aac6875590 |+| 0x272566b03d7e7fa87 |+| 0x28bd4815ce991c28a |+| 0x2a55297b5fb84ad99 |+| 0x2bed0ae0f0dc0bbb4 |+| 0x2d84ec4682045ecdb |+| 0x2f1ccdac13314410e |+| 0x30b4af11a462bb84d |+| 0x324c90773598c5298 |+| 0x33e471dcc6d360fef |+| 0x357c534258128f052 |+| 0x371434a7e9564f3c1 |+| 0x38ac160d7a9ea1a3c |+| 0x3a43f7730beb863c3 |+| 0x3bdbd8d89d3cfd056 |+| 0x3d73ba3e2e9305ff5 |+| 0x3f0b9ba3bfeda12a0 |+| 0x40a37d09514cce857 |+| 0x423b5e6ee2b08e11a |+| 0x43d33fd47418dfce9 |+| 0x456b213a0585c3bc4 |+| 0x4703029f96f739dab |+| done
private theorem cost_12_5 : Band 7 47 12 5 :=
  0x11c67510a4bf849dd |+| 0x11c5d9f6cfe8996fc |+| 0x11c53edcfb11c5a91 |+| 0x11c4a3c3263b0949c |+| 0x11c408a951646451d |+| 0x11c36d8f7c8dd6c14 |+| 0x1383e78c4c2716be1 |+| 0x154461891bc7d5d7a |+| 0x1704db85eb70140df |+| 0x18c55582bb1fd1610 |+| 0x1a85cf7f8ad70dd0d |+| 0x1c46497c5a95c95d6 |+| 0x1e06c3792a5c0406b |+| 0x1fc73d75fa29bdccc |+| 0x2187b772c9fef6af9 |+| 0x2348316f99dbaeaf2 |+| 0x2508ab6c69bfe5cb7 |+| 0x26c9256939ab9c048 |+| 0x28899f66099ed15a5 |+| 0x2a4a1962d99985cce |+| 0x2c0a935fa99bb95c3 |+| 0x2dcb0d5c79a56c084 |+| 0x2f8b875949b69dd11 |+| 0x314c015619cf4eb6a |+| 0x330c7b52e9ef7eb8f |+| 0x34ccf54fba172dd80 |+| 0x368d6f4c8a465c13d |+| 0x384de9495a7d096c6 |+| 0x3a0e63462abb35e1b |+| 0x3bcedd42fb00e173c |+| 0x3d8f573fcb4e0c229 |+| 0x3f4fd13c9ba2b5ee2 |+| 0x41104b396bfeded67 |+| 0x42d0c5363c6286db8 |+| 0x44913f330ccdadfd5 |+| 0x4651b92fdd40543be |+| 0x4812332cadba79973 |+| 0x49d2ad297e3c1e0f4 |+| 0x4b9327264ec541a41 |+| 0x4d53a1231f55e455a |+| done
private theorem cost_12_6 : Band 6 47 12 6 :=
  0x1203b7867f3060d29 |+| 0x12031c6f5c795c56a |+| 0x1202815839c26f421 |+| 0x1201e641170b9994e |+| 0x12014b29f454db4f1 |+| 0x1200b012d19e3470a |+| 0x120014fbaee7a4f99 |+| 0x13cb068e2a9e1d484 |+| 0x1595f820a65fbcdab |+| 0x1760e9b3222c83b0e |+| 0x192bdb459e0471cad |+| 0x1af6ccd819e787288 |+| 0x1cc1be6a95d5c3c9f |+| 0x1e8caffd11cf27af2 |+| 0x2057a18f8dd3b2d81 |+| 0x2222932209e36544c |+| 0x23ed84b485fe3ef53 |+| 0x25b8764702243fe96 |+| 0x278367d97e5568215 |+| 0x294e596bfa91b79d0 |+| 0x2b194afe76d92e5c7 |+| 0x2ce43c90f32bcc5fa |+| 0x2eaf2e236f8991a69 |+| 0x307a1fb5ebf27e314 |+| 0x32451148686691ffb |+| 0x341002dae4e5cd11e |+| 0x35daf46d61702f67d |+| 0x37a5e5ffde05b9018 |+| 0x3970d7925aa669def |+| 0x3b3bc924d75242002 |+| 0x3d06bab7540941651 |+| 0x3ed1ac49d0cb680dc |+| 0x409c9ddc4d98b5fa3 |+| 0x42678f6eca712b2a6 |+| 0x443281014754c79e5 |+| 0x45fd7293c4438b560 |+| 0x47c86426413d76517 |+| 0x499355b8be428890a |+| 0x4b5e474b3b52c2139 |+| 0x4d2938ddb86e22da4 |+| 0x4ef42a703594aae4b |+| done
private theorem cost_13_0 : Band 13 43 13 0 :=
  0x7884ee010d5cd777 |+| 0x787b3e4ff90d917f |+| 0x78718e9ee4c13873 |+| 0x7867deedd077cc53 |+| 0x785e2f3cbc314d1f |+| 0x78547f8ba7edbad7 |+| 0x784acfda93ad157b |+| 0x784120297f6f5d0b |+| 0x783770786b349187 |+| 0x782dc0c756fcb2ef |+| 0x7824111642c7c143 |+| 0x781a61652e95bc83 |+| 0x7810b1b41a66a4af |+| 0x78070203063a79c7 |+| 0x77fd5251f2113bcb |+| 0x77f3a2a0ddeaeabb |+| 0x77e9f2efc9c78697 |+| 0x77e0433eb5a70f5f |+| 0x77d6938da1898513 |+| 0x77cce3dc8d6ee7b3 |+| 0x77c3342b7957373f |+| 0x77b9847a654273b7 |+| 0x77afd4c951309d1b |+| 0x77a625183d21b36b |+| 0x779c75672915b6a7 |+| 0x7792c5b6150ca6cf |+| 0x77891605010683e3 |+| 0x777f6653ed034de3 |+| 0x7775b6a2d90304cf |+| 0x776c06f1c505a8a7 |+| done
private theorem cost_13_1 : Band 12 43 13 1 :=
  0xa5978769f9bcd8c9 |+| 0xa58dd7377f143696 |+| 0xaca6eb273f0937b9 |+| 0xb3bfff16ff0125c8 |+| 0xbad91306befc00c3 |+| 0xc1f226f67ef9c8aa |+| 0xc90b3ae63efa7d7d |+| 0xd0244ed5fefe1f3c |+| 0xd73d62c5bf04ade7 |+| 0xde5676b57f0e297e |+| 0xe56f8aa53f1a9201 |+| 0xec889e94ff29e770 |+| 0xf3a1b284bf3c29cb |+| 0xfabac6747f515912 |+| 0x101d3da643f697545 |+| 0x108ecee53ff847e64 |+| 0x110060243bfa2746f |+| 0x1171f16337fc35766 |+| 0x11e382a233fe72749 |+| 0x125513e13000de418 |+| 0x12c6a5202c0378dd3 |+| 0x1338365f28064247a |+| 0x13a9c79e24093a80d |+| 0x141b58dd200c6188c |+| 0x148cea1c1c0fb75f7 |+| 0x14fe7b5b18133c04e |+| 0x15700c9a1416ef791 |+| 0x15e19dd9101ad1bc0 |+| 0x16532f180c1ee2cdb |+| 0x16c4c057082322ae2 |+| 0x173651960427915d5 |+| done
private theorem cost_13_2 : Band 11 43 13 2 :=
  0xdfdda08ad58f1746 |+| 0xdfd3f0585ae4fe9d |+| 0xdfca4025e03c5c6a |+| 0xf015d2772867871d |+| 0x1006164c870a1526c |+| 0x110acf719b8e9be57 |+| 0x120f8896b0140cade |+| 0x131441bbc49a67801 |+| 0x1418fae0d921ac5c0 |+| 0x151db405eda9db41b |+| 0x16226d2b0232f4312 |+| 0x1727265016bcf72a5 |+| 0x182bdf752b47e42d4 |+| 0x1930989a3fd3bb39f |+| 0x1a3551bf54607c506 |+| 0x1b3a0ae468ee27709 |+| 0x1c3ec4097d7cbc9a8 |+| 0x1d437d2e920c3bce3 |+| 0x1e483653a69ca50ba |+| 0x1f4cef78bb2df852d |+| 0x2051a89dcfc035a3c |+| 0x215661c2e4535cfe7 |+| 0x225b1ae7f8e76e62e |+| 0x235fd40d0d7c69d11 |+| 0x24648d3222124f490 |+| 0x2569465736a91ecab |+| 0x266dff7c4b40d8562 |+| 0x2772b8a15fd97beb5 |+| 0x287771c67473098a4 |+| 0x297c2aeb890d8132f |+| 0x2a80e4109da8e2e56 |+| 0x2b859d35b2452ea19 |+| done
private theorem cost_13_3 : Band 10 43 13 3 :=
  0x10e12b1f4319a9072 |+| 0x10e0901ecd8eee2eb |+| 0x10dff51e58044abda |+| 0x10df5a1de279beb3f |+| 0x1258c92da60b5e61c |+| 0x13d2383d699f5e8f5 |+| 0x154ba74d2d35bf3ca |+| 0x16c5165cf0ce8069b |+| 0x183e856cb469a2168 |+| 0x19b7f47c780724431 |+| 0x1b31638c3ba706ef6 |+| 0x1caad29bff494a1b7 |+| 0x1e2441abc2ededc74 |+| 0x1f9db0bb8694f1f2d |+| 0x21171fcb4a3e569e2 |+| 0x22908edb0dea1bc93 |+| 0x2409fdead19841740 |+| 0x25836cfa9548c79e9 |+| 0x26fcdc0a58fbae48e |+| 0x28764b1a1cb0f572f |+| 0x29efba29e0689d1cc |+| 0x2b692939a422a5465 |+| 0x2ce2984967df0defa |+| 0x2e5c07592b9dd718b |+| 0x2fd57668ef5f00c18 |+| 0x314ee578b3228aea1 |+| 0x32c8548876e875926 |+| 0x3441c3983ab0c0ba7 |+| 0x35bb32a7fe7b6c624 |+| 0x3734a1b7c2487889d |+| 0x38ae10c78617e5312 |+| 0x3a277fd749e9b2583 |+| 0x3ba0eee70dbddfff0 |+| done
private theorem cost_13_4 : Band 9 43 13 4 :=
  0x1303a9da03f9d23aa |+| 0x13030edc408efe145 |+| 0x130273de7d2441556 |+| 0x1301d8e0b9b99bfdd |+| 0x13013de2f64f0e0da |+| 0x14d0f0cecf60945fd |+| 0x16a0a3baa876ace2c |+| 0x187056a6819157967 |+| 0x1a4009925ab0947ae |+| 0x1c0fbc7e33d463901 |+| 0x1ddf6f6a0cfcc4d60 |+| 0x1faf2255e629b84cb |+| 0x217ed541bf5b3df42 |+| 0x234e882d989155cc5 |+| 0x251e3b1971cbffd54 |+| 0x26edee054b0b3c0ef |+| 0x28bda0f1244f0a796 |+| 0x2a8d53dcfd976b149 |+| 0x2c5d06c8d6e45de08 |+| 0x2e2cb9b4b035e2dd3 |+| 0x2ffc6ca0898bfa0aa |+| 0x31cc1f8c62e6a368d |+| 0x339bd2783c45def7c |+| 0x356b856415a9acb77 |+| 0x373b384fef120ca7e |+| 0x390aeb3bc87efec91 |+| 0x3ada9e27a1f0831b0 |+| 0x3caa51137b66999db |+| 0x3e7a03ff54e142512 |+| 0x4049b6eb2e607d355 |+| 0x421969d707e44a4a4 |+| 0x43e91cc2e16ca98ff |+| 0x45b8cfaebaf99b066 |+| 0x4788829a948b1ead9 |+| done
private theorem cost_13_5 : Band 8 43 13 5 :=
  0x146555d5fc16b26f2 |+| 0x1464badaeacbc4faf |+| 0x14641fdfd980eeee2 |+| 0x146384e4c8363048b |+| 0x1462e9e9b6eb890aa |+| 0x14624eeea5a0f933f |+| 0x1669d398c16d4e8dc |+| 0x18715842dd4123045 |+| 0x1a78dcecf91c7697a |+| 0x1c80619714ff4947b |+| 0x1e87e64130e99b148 |+| 0x208f6aeb4cdb6bfe1 |+| 0x2296ef9568d4bc046 |+| 0x249e743f84d58b277 |+| 0x26a5f8e9a0ddd9674 |+| 0x28ad7d93bceda6c3d |+| 0x2ab5023dd904f33d2 |+| 0x2cbc86e7f523bed33 |+| 0x2ec40b92114a09860 |+| 0x30cb903c2d77d3559 |+| 0x32d314e649ad1c41e |+| 0x34da999065e9e44af |+| 0x36e21e3a822e2b70c |+| 0x38e9a2e49e79f1b35 |+| 0x3af1278ebacd3712a |+| 0x3cf8ac38d727fb8eb |+| 0x3f0030e2f38a3f278 |+| 0x4107b58d0ff401dd1 |+| 0x430f3a372c6543af6 |+| 0x4516bee148de049e7 |+| 0x471e438b655e44aa4 |+| 0x4925c83581e603d2d |+| 0x4b2d4cdf9e7542182 |+| 0x4d34d189bb0bff7a3 |+| 0x4f3c5633d7aa3bf90 |+| done
private theorem cost_13_6 : Band 7 43 13 6 :=
  0x15062eb0378ea7dd6 |+| 0x150593b7d863a11b5 |+| 0x1504f8bf7938b1c0a |+| 0x15045dc71a0dd9cd5 |+| 0x1503c2cebae319416 |+| 0x150327d65bb8701cd |+| 0x15028cddfc8dde5fa |+| 0x172371194f19d9e5d |+| 0x19445554a1b0fcafc |+| 0x1b65398ff45346bd7 |+| 0x1d861dcb4700b80ee |+| 0x1fa7020699b950a41 |+| 0x21c7e641ec7d107d0 |+| 0x23e8ca7d3f4bf799b |+| 0x2609aeb8922605fa2 |+| 0x282a92f3e50b3b9e5 |+| 0x2a4b772f37fb98864 |+| 0x2c6c5b6a8af71cb1f |+| 0x2e8d3fa5ddfdc8216 |+| 0x30ae23e1310f9ad49 |+| 0x32cf081c842c94cb8 |+| 0x34efec57d754b6063 |+| 0x3710d0932a87fe84a |+| 0x3931b4ce7dc66e46d |+| 0x3b529909d110054cc |+| 0x3d737d452464c3967 |+| 0x3f94618077c4a923e |+| 0x41b545bbcb2fb5f51 |+| 0x43d629f71ea5ea0a0 |+| 0x45f70e3272274562b |+| 0x4817f26dc5b3c7ff2 |+| 0x4a38d6a9194b71df5 |+| 0x4c59bae46cee43034 |+| 0x4e7a9f1fc09c3b6af |+| 0x509b835b14555b166 |+| 0x52bc67966819a2059 |+| done
private theorem cost_14_0 : Band 14 38 14 0 :=
  0x784abf34a56538b1 |+| 0x784111d033fa5841 |+| 0x7837646bc29264bd |+| 0x782db707512d5e25 |+| 0x782409a2dfcb4479 |+| 0x781a5c3e6e6c17b9 |+| 0x7810aed9fd0fd7e5 |+| 0x780701758bb684fd |+| 0x77fd54111a601f01 |+| 0x77f3a6aca90ca5f1 |+| 0x77e9f94837bc19cd |+| 0x77e04be3c66e7a95 |+| 0x77d69e7f5523c849 |+| 0x77ccf11ae3dc02e9 |+| 0x77c343b672972a75 |+| 0x77b9965201553eed |+| 0x77afe8ed90164051 |+| 0x77a63b891eda2ea1 |+| 0x779c8e24ada109dd |+| 0x7792e0c03c6ad205 |+| 0x7789335bcb378719 |+| 0x777f85f75a072919 |+| 0x7775d892e8d9b805 |+| 0x776c2b2e77af33dd |+| done
private theorem cost_14_1 : Band 13 38 14 1 :=
  0xad40ed16aba2ce24 |+| 0xad373f26adb9cabf |+| 0xb4f2b6679cb9efa2 |+| 0xbcae2da88bbd0171 |+| 0xc469a4e97ac3002c |+| 0xcc251c2a69cbebd3 |+| 0xd3e0936b58d7c466 |+| 0xdb9c0aac47e689e5 |+| 0xe35781ed36f83c50 |+| 0xeb12f92e260cdba7 |+| 0xf2ce706f152467ea |+| 0xfa89e7b0043ee119 |+| 0x102455ef0f35c4734 |+| 0x10a00d631e27c9a3b |+| 0x111bc4d72d19fda2e |+| 0x11977c4b3c0c6070d |+| 0x121333bf4afef20d8 |+| 0x128eeb3359f1b278f |+| 0x130aa2a768e4a1b32 |+| 0x13865a1b77d7bfbc1 |+| 0x1402118f86cb0c93c |+| 0x147dc90395be883a3 |+| 0x14f98077a4b232af6 |+| 0x157537ebb3a60bf35 |+| 0x15f0ef5fc29a14060 |+| done
private theorem cost_14_2 : Band 12 38 14 2 :=
  0xf2a0a54ad8619c4b |+| 0xf296f75ada772270 |+| 0xf28d496adc8e1f0b |+| 0x1046ed08a00149a16 |+| 0x1165057a923a9b5bd |+| 0x12831dec8474d7200 |+| 0x13a1365e76affcedf |+| 0x14bf4ed068ec0cc5a |+| 0x15dd67425b2906a71 |+| 0x16fb7fb44d66ea924 |+| 0x181998263fa5b8873 |+| 0x1937b09831e57085e |+| 0x1a55c90a2426128e5 |+| 0x1b73e17c16679ea08 |+| 0x1c91f9ee08aa14bc7 |+| 0x1db0125ffaed74e22 |+| 0x1ece2ad1ed31bf119 |+| 0x1fec4343df76f34ac |+| 0x210a5bb5d1bd118db |+| 0x22287427c40419da6 |+| 0x23468c99b64c0c30d |+| 0x2464a50ba894e8910 |+| 0x2582bd7d9adeaefaf |+| 0x26a0d5ef8d295f6ea |+| 0x27beee617f74f9ec1 |+| 0x28dd06d371c17e734 |+| done
private theorem cost_14_3 : Band 11 38 14 3 :=
  0x12affb10b07ed9407 |+| 0x12af6031b0a01a3b6 |+| 0x12aec552b0c1729db |+| 0x12ae2a73b0e2e2676 |+| 0x145031ea7de19f27b |+| 0x15f239614ae2bc67c |+| 0x179440d817e63a279 |+| 0x1936484ee4ec18672 |+| 0x1ad84fc5b1f457267 |+| 0x1c7a573c7efef6658 |+| 0x1e1c5eb34c0bf6245 |+| 0x1fbe662a191b5662e |+| 0x21606da0e62d17213 |+| 0x23027517b341385f4 |+| 0x24a47c8e8057ba1d1 |+| 0x264684054d709c5aa |+| 0x27e88b7c1a8bdf17f |+| 0x298a92f2e7a982550 |+| 0x2b2c9a69b4c98611d |+| 0x2ccea1e081ebea4e6 |+| 0x2e70a9574f10af0ab |+| 0x3012b0ce1c37d446c |+| 0x31b4b844e9615a029 |+| 0x3356bfbbb68d403e2 |+| 0x34f8c73283bb86f97 |+| 0x369acea950ec2e348 |+| 0x383cd6201e1f35ef5 |+| done
private theorem cost_14_4 : Band 10 38 14 4 :=
  0x1565a1a7ddd3e6f07 |+| 0x156506cb90150e9d8 |+| 0x15646bef42564db1f |+| 0x1563d112f497a42dc |+| 0x15633636a6d91210f |+| 0x176abaab7a417ef92 |+| 0x19723f204dae7e121 |+| 0x1b79c39521200f5bc |+| 0x1d814809f49632d63 |+| 0x1f88cc7ec810e8816 |+| 0x219050f39b90305d5 |+| 0x2397d5686f140a6a0 |+| 0x259f59dd429c76a77 |+| 0x27a6de5216297515a |+| 0x29ae62c6e9bb05b49 |+| 0x2bb5e73bbd5128844 |+| 0x2dbd6bb090ebdd84b |+| 0x2fc4f025648b24b5e |+| 0x31cc749a382efe17d |+| 0x33d3f90f0bd769aa8 |+| 0x35db7d83df84676df |+| 0x37e301f8b335f7622 |+| 0x39ea866d86ec19871 |+| 0x3bf20ae25aa6cddcc |+| 0x3df98f572e6614633 |+| 0x400113cc0229ed1a6 |+| 0x42089840d5f258025 |+| 0x44101cb5a9bf551b0 |+| done
private theorem cost_14_5 : Band 9 38 14 5 :=
  0x174b3c94de818e45b |+| 0x174aa1bb42e29ca4e |+| 0x174a06e1a743c26b7 |+| 0x17496c080ba4ff996 |+| 0x1748d12e7006542eb |+| 0x17483654d467c02b6 |+| 0x1996c5aeee8728fbb |+| 0x1be5550908ae10e8c |+| 0x1e33e46322dc77f29 |+| 0x208273bd3d125e192 |+| 0x22d10317574fc35c7 |+| 0x251f92717194a7bc8 |+| 0x276e21cb8be10b395 |+| 0x29bcb125a634edd2e |+| 0x2c0b407fc0904f893 |+| 0x2e59cfd9daf3305c4 |+| 0x30a85f33f55d904c1 |+| 0x32f6ee8e0fcf6f58a |+| 0x35457de82a48cd81f |+| 0x37940d4244c9aac80 |+| 0x39e29c9c5f52072ad |+| 0x3c312bf679e1e2aa6 |+| 0x3e7fbb5094793d46b |+| 0x40ce4aaaaf1816ffc |+| 0x431cda04c9be6fd59 |+| 0x456b695ee46c47c82 |+| 0x47b9f8b8ff219ed77 |+| 0x4a08881319de75038 |+| 0x4c57176d34a2ca4c5 |+| done
private theorem cost_14_6 : Band 8 38 14 6 :=
  0x1860cb6d220a986d7 |+| 0x18603096388b8d7ec |+| 0x185f95bf4f0c99f77 |+| 0x185efae8658dbdd78 |+| 0x185e60117c0ef91ef |+| 0x185dc53a92904bcdc |+| 0x185d2a63a911b5e3f |+| 0x1ad4527b10ff551e2 |+| 0x1d4b7a9278f81b9c1 |+| 0x1fc2a2a9e0fc095dc |+| 0x2239cac1490b1e633 |+| 0x24b0f2d8b1255aac6 |+| 0x27281af0194abe395 |+| 0x299f4307817b490a0 |+| 0x2c166b1ee9b6fb1e7 |+| 0x2e8d933651fdd476a |+| 0x3104bb4dba4fd5129 |+| 0x337be36522acfcf24 |+| 0x35f30b7c8b154c15b |+| 0x386a3393f388c27ce |+| 0x3ae15bab5c076027d |+| 0x3d5883c2c49125168 |+| 0x3fcfabda2d261148f |+| 0x4246d3f195c624bf2 |+| 0x44bdfc08fe715f791 |+| 0x473524206727c176c |+| 0x49ac4c37cfe94ab83 |+| 0x4c23744f38b5fb3d6 |+| 0x4e9a9c66a18dd3065 |+| 0x5111c47e0a70d2130 |+| done
private theorem cost_14_7 : Band 7 38 14 7 :=
  0x18a88619eee7d8227 |+| 0x18a7eb45b788b3e5e |+| 0x18a750718029a710b |+| 0x18a6b59d48cab1a2e |+| 0x18a61ac9116bd39c7 |+| 0x18a57ff4da0d0cfd6 |+| 0x18a4e520a2ae5dc5b |+| 0x18a44a4c6b4fc5f56 |+| 0x1b25ea1a7b58e73fb |+| 0x1da789e88b71932fc |+| 0x202929b69b99c9c59 |+| 0x22aac984abd18b012 |+| 0x252c6952bc18d6e27 |+| 0x27ae0920cc6fad698 |+| 0x2a2fa8eedcd60e965 |+| 0x2cb148bced4bfa68e |+| 0x2f32e88afdd170e13 |+| 0x31b488590e6671ff4 |+| 0x343628271f0afdc31 |+| 0x36b7c7f52fbf142ca |+| 0x393967c34082b53bf |+| 0x3bbb07915155e0f10 |+| 0x3e3ca75f6238974bd |+| 0x40be472d732ad84c6 |+| 0x433fe6fb842ca3f2b |+| 0x45c186c9953dfa3ec |+| 0x48432697a65edb309 |+| 0x4ac4c665b78f46c82 |+| 0x4d466633c8cf3d057 |+| 0x4fc80601da1ebde88 |+| 0x5249a5cfeb7dc9715 |+| done
private theorem cost_15_0 : Band 15 32 15 0 :=
  0x7814b48a6c467b33 |+| 0x780b091c59c03d1b |+| 0x78015dae473cebef |+| 0x77f7b24034bc87af |+| 0x77ee06d2223f105b |+| 0x77e45b640fc485f3 |+| 0x77daaff5fd4ce877 |+| 0x77d10487ead837e7 |+| 0x77c75919d8667443 |+| 0x77bdadabc5f79d8b |+| 0x77b4023db38bb3bf |+| 0x77aa56cfa122b6df |+| 0x77a0ab618ebca6eb |+| 0x7796fff37c5983e3 |+| 0x778d548569f94dc7 |+| 0x7783a917579c0497 |+| 0x7779fda94541a853 |+| done
private theorem cost_15_1 : Band 14 32 15 1 :=
  0xb590d8405c88262f |+| 0xb5872c3c975efe68 |+| 0xbde50678716a83db |+| 0xc642e0b44b78f63a |+| 0xcea0baf0258a5585 |+| 0xd6fe952bff9ea1bc |+| 0xdf5c6f67d9b5dadf |+| 0xe7ba49a3b3d000ee |+| 0xf01823df8ded13e9 |+| 0xf875fe1b680d13d0 |+| 0x100d3d857423000a3 |+| 0x10931b2931c55da62 |+| 0x1118f8ccef67ea10d |+| 0x119ed670ad0aa54a4 |+| 0x1224b4146aad8f527 |+| 0x12aa91b82850a8296 |+| 0x13306f5be5f3efcf1 |+| 0x13b64cffa39766438 |+| done
private theorem cost_15_2 : Band 13 32 15 2 :=
  0x106fdc15aca8373c8 |+| 0x106f415570558d58b |+| 0x106ea6953402fadc4 |+| 0x11a61e4e9fb11b5f7 |+| 0x12dd96080b6025ec6 |+| 0x14150dc177101a831 |+| 0x154c857ae2c0f9238 |+| 0x1683fd344e72c1cdb |+| 0x17bb74edba257481a |+| 0x18f2eca725d9113f5 |+| 0x1a2a6460918d9806c |+| 0x1b61dc19fd4308d7f |+| 0x1c9953d368f963b2e |+| 0x1dd0cb8cd4b0a8979 |+| 0x1f0843464068d7860 |+| 0x203fbaffac21f07e3 |+| 0x217732b917dbf3802 |+| 0x22aeaa728396e08bd |+| 0x23e6222bef52b7a14 |+| done
private theorem cost_15_3 : Band 12 32 15 3 :=
  0x14a767099e7c7b334 |+| 0x14a6cc496229b9e81 |+| 0x14a6318925d710044 |+| 0x14a596c8e9847d87d |+| 0x167036a40dd059412 |+| 0x183ad67f321e957a3 |+| 0x1a05765a566f32330 |+| 0x1bd016357ac22f6b9 |+| 0x1d9ab6109f178d23e |+| 0x1f6555ebc36f4b5bf |+| 0x212ff5c6e7c96a13c |+| 0x22fa95a20c25e94b5 |+| 0x24c5357d3084c902a |+| 0x268fd55854e60939b |+| 0x285a75337949a9f08 |+| 0x2a25150e9dafab271 |+| 0x2befb4e9c2180cdd6 |+| 0x2dba54c4e682cf137 |+| 0x2f84f4a00aeff1c94 |+| 0x314f947b2f5f74fed |+| done
private theorem cost_15_4 : Band 11 32 15 4 :=
  0x17ff6f54e3bd99f2c |+| 0x17fed497598abf59b |+| 0x17fe39d9cf57fc280 |+| 0x17fd9f1c4525505db |+| 0x17fd045ebaf2bbfac |+| 0x1a3c5a59d692115f7 |+| 0x1c7bb054f235f8f4e |+| 0x1ebb06500dde72bb1 |+| 0x20fa5c4b298b7eb20 |+| 0x2339b246453d1cd9b |+| 0x2579084160f34d322 |+| 0x27b85e3c7cae0fbb5 |+| 0x29f7b437986d64754 |+| 0x2c370a32b4314b5ff |+| 0x2e76602dcff9c47b6 |+| 0x30b5b628ebc6cfc79 |+| 0x32f50c2407986d448 |+| 0x3534621f236e9cf23 |+| 0x3773b81a3f495ed0a |+| 0x39b30e155b28b2dfd |+| 0x3bf26410770c991fc |+| done
private theorem cost_15_5 : Band 10 32 15 5 :=
  0x1a78330fab859858c |+| 0x1a779854d372a471d |+| 0x1a76fd99fb5fc7f24 |+| 0x1a7662df234d02da1 |+| 0x1a75c8244b3a55294 |+| 0x1a752d697327bedfd |+| 0x1d0ac770d97a3d0d2 |+| 0x1fa061783fd43a573 |+| 0x2235fb7fa635b6be0 |+| 0x24cb95870c9eb2419 |+| 0x27612f8e730f2ce1e |+| 0x29f6c995d987269ef |+| 0x2c8c639d40069f78c |+| 0x2f21fda4a68d976f5 |+| 0x31b797ac0d1c0e82a |+| 0x344d31b373b204b2b |+| 0x36e2cbbada4f79ff8 |+| 0x397865c240f46e691 |+| 0x3c0dffc9a7a0e1ef6 |+| 0x3ea399d10e54d4927 |+| 0x413933d8751046524 |+| 0x43cecddfdbd3372ed |+| done
private theorem cost_15_6 : Band 9 32 15 6 :=
  0x1c11b1c7c8bbaa870 |+| 0x1c11170fa2c89d523 |+| 0x1c107c577cd5a784c |+| 0x1c0fe19f56e2c91eb |+| 0x1c0f46e730f002200 |+| 0x1c0eac2f0afd5288b |+| 0x1c0e1176e50aba58c |+| 0x1edb7d67b039ff2d7 |+| 0x21a8e9587b746b45e |+| 0x2476554946b9fea21 |+| 0x2743c13a120ab9420 |+| 0x2a112d2add669b25b |+| 0x2cde991ba8cda44d2 |+| 0x2fac050c743fd4b85 |+| 0x327970fd3fbd2c674 |+| 0x3546dcee0b45ab59f |+| 0x381448ded6d951906 |+| 0x3ae1b4cfa2781f0a9 |+| 0x3daf20c06e2213c88 |+| 0x407c8cb139d72fca3 |+| 0x4349f8a20597730fa |+| 0x46176492d162dd98d |+| 0x48e4d0839d396f65c |+| done
private theorem cost_15_7 : Band 8 32 15 7 :=
  0x1ccbeb0b0e481d77c |+| 0x1ccb50559a74f6f51 |+| 0x1ccab5a026a1e7d9c |+| 0x1cca1aeab2cef025d |+| 0x1cc980353efc0fd94 |+| 0x1cc8e57fcb2946f41 |+| 0x1cc84aca575695764 |+| 0x1cc7b014e383fb5fd |+| 0x1fae7bbcf483937c2 |+| 0x229547650592b63e3 |+| 0x257c130d16b163a60 |+| 0x2862deb527df9bb39 |+| 0x2b49aa5d391d5e66e |+| 0x2e3076054a6aabbff |+| 0x311741ad5bc783bec |+| 0x33fe0d556d33e6635 |+| 0x36e4d8fd7eafd3ada |+| 0x39cba4a5903b4b9db |+| 0x3cb2704da1d64e338 |+| 0x3f993bf5b380db6f1 |+| 0x4280079dc53af3506 |+| 0x4566d345d70495d77 |+| 0x484d9eede8ddc3044 |+| 0x4b346a95fac67ad6d |+| done
private theorem cost_16_0 : Band 16 24 16 0 :=
  0x77da955caeee1545 |+| 0x77d0ec3b3f4c3cb5 |+| 0x77c74319cfad5111 |+| 0x77bd99f860115259 |+| 0x77b3f0d6f078408d |+| 0x77aa47b580e21bad |+| 0x77a09e94114ee3b9 |+| 0x7796f572a1be98b1 |+| done
private theorem cost_16_1 : Band 15 24 16 1 :=
  0xbe7f0f94d15ad0d2 |+| 0xbe7565d388f147d9 |+| 0xc775a3609207f10c |+| 0xd075e0ed9b21872b |+| 0xd9761e7aa43e0a36 |+| 0xe2765c07ad5d7a2d |+| 0xeb769994b67fd710 |+| 0xf476d721bfa520df |+| 0xfd7714aec8cd579a |+| done
private theorem cost_16_2 : Band 14 24 16 2 :=
  0x11cecbabbe8e30745 |+| 0x11ce310faa07807d6 |+| 0x11cd96739580e7edd |+| 0x131e6d79dee4bd768 |+| 0x146f448028497d08f |+| 0x15c01b8671af26a52 |+| 0x1710f28cbb15ba4b1 |+| 0x1861c993047d37fac |+| 0x19b2a0994de59fb43 |+| 0x1b03779f974ef1776 |+| done
private theorem cost_16_3 : Band 13 24 16 3 :=
  0x16c729ef18d562d99 |+| 0x16c68f53044e9b7b4 |+| 0x16c5f4b6efc7eb845 |+| 0x16c55a1adb4152f4c |+| 0x18b8925fbb1a49da1 |+| 0x1aabcaa49af5a13f2 |+| 0x1c9f02e97ad35923f |+| 0x1e923b2e5ab371888 |+| 0x208573733a95ea6cd |+| 0x2278abb81a7ac3d0e |+| 0x246be3fcfa61fdb4b |+| done
private theorem cost_16_4 : Band 12 24 16 4 :=
  0x1ad10b3fe5d99438d |+| 0x1ad070a3d152b5732 |+| 0x1acfd607bccbee14d |+| 0x1acf3b6ba8453e1de |+| 0x1acea0cf93bea58e5 |+| 0x1d45c853a9b4e1890 |+| 0x1fbcefd7bfafafb47 |+| 0x2234175bd5af1010a |+| 0x24ab3edfebb3029d9 |+| 0x2722666401bb875b4 |+| 0x29998de817c89e49b |+| 0x2c10b56c2dda4768e |+| done
private theorem cost_16_5 : Band 11 24 16 5 :=
  0x1dec3039be2ab3809 |+| 0x1deb95a05bc3bb6d0 |+| 0x1deafb06f95cdac0d |+| 0x1dea606d96f6117c0 |+| 0x1de9c5d4348f5f9e9 |+| 0x1de92b3ad228c5288 |+| 0x20c5cff236ce56cc5 |+| 0x23a274a99b7b678ce |+| 0x267f1961002ff76a3 |+| 0x295bbe1864ec06644 |+| 0x2c3862cfc9af947b1 |+| 0x2f1507872e7aa1aea |+| 0x31f1ac3e934d2dfef |+| done
private theorem cost_16_6 : Band 10 24 16 6 :=
  0x2018d748118efae35 |+| 0x20183cb16147e981e |+| 0x2017a21ab100ef87d |+| 0x2017078400ba0cf52 |+| 0x20166ced507341c9d |+| 0x2015d256a02c8e05e |+| 0x201537bfefe5f1a95 |+| 0x2338e78cd076da320 |+| 0x265c9759b112e9fe7 |+| 0x2980472691ba210ea |+| 0x2ca3f6f3726c7f629 |+| 0x2fc7a6c0532a04fa4 |+| 0x32eb568d33f2b1d5b |+| 0x360f065a14c685f4e |+| done
private theorem cost_16_7 : Band 9 24 16 7 :=
  0x2156fff11653224fd |+| 0x2156655d182bf7a08 |+| 0x2155cac91a04e4589 |+| 0x215530351bdde8780 |+| 0x215495a11db703fed |+| 0x2153fb0d1f9036ed0 |+| 0x21536079216981429 |+| 0x2152c5e52342e2ff8 |+| 0x249f0e9a73c5126a5 |+| 0x27eb574fc456cc7ae |+| 0x2b37a00514f811313 |+| 0x2e83e8ba65a8e08d4 |+| 0x31d0316fb6693a8f1 |+| 0x351c7a2507391f36a |+| 0x3868c2da58188e83f |+| done
private theorem cost_16_8 : Band 8 24 16 8 :=
  0x21a9333f66260da55 |+| 0x21a898ae1a1ec9a82 |+| 0x21a7fe1cce179d125 |+| 0x21a7638b821087e3e |+| 0x21a6c8fa36098a1cd |+| 0x21a62e68ea02a3bd2 |+| 0x21a593d79dfbd4c4d |+| 0x21a4f94651f51d33e |+| 0x21a45eb505ee7d0a5 |+| 0x24fb1f470d9df4790 |+| 0x2851dfd91562152a7 |+| 0x2ba8a06b1d3adf1ea |+| 0x2eff60fd252852559 |+| 0x3256218f2d2a6ecf4 |+| 0x35ace2213541348bb |+| 0x3903a2b33d6ca38ae |+| done
private theorem cost_17_2 : Band 15 16 17 2 :=
  0x13475cb16b2922a0a |+| done
private theorem cost_17_3 : Band 14 16 17 3 :=
  0x190fc7666ffaa5cde |+| 0x190f2ce91effdc297 |+| done
private theorem cost_17_4 : Band 13 16 17 4 :=
  0x1dda7c545977c9bbe |+| 0x1dd9e1d7087ce8b01 |+| 0x1dd94759b7821f0ba |+| done
private theorem cost_17_5 : Band 12 16 17 5 :=
  0x21a73c6a00db99d56 |+| 0x21a6a1ef62009f7bb |+| 0x21a60774c325bc896 |+| 0x21a56cfa244af0fe7 |+| done
private theorem cost_17_6 : Band 11 16 17 6 :=
  0x247645b05c0a09b9a |+| 0x2475ab386f4ef6121 |+| 0x247510c08293f9d1e |+| 0x2474764895d914f91 |+| 0x2473dbd0a91e4787a |+| done
private theorem cost_17_7 : Band 10 16 17 7 :=
  0x264797a604b43c4be |+| 0x2646fd30ca190f567 |+| 0x264662bb8f7df9c86 |+| 0x2645c84654e2fba1b |+| 0x26452dd11a4814e26 |+| 0x2644935bdfad458a7 |+| done
private theorem cost_17_8 : Band 9 16 17 8 :=
  0x271b31c9948c6d47e |+| 0x271a97570c1127049 |+| 0x2719fce48395f828a |+| 0x27196271fb1ae0b41 |+| 0x2718c7ff729fe0a6e |+| 0x27182d8cea24f8011 |+| 0x2717931a61aa26c2a |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 17) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 95388062438735355993 := by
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
  · norm_num [cutoff] at hb
    omega
  · norm_num [cutoff] at hb
    omega
  · exact cost_17_2 b (by omega) hb
  · exact cost_17_3 b (by omega) hb
  · exact cost_17_4 b (by omega) hb
  · exact cost_17_5 b (by omega) hb
  · exact cost_17_6 b (by omega) hb
  · exact cost_17_7 b (by omega) hb
  · exact cost_17_8 b (by omega) hb

theorem list_tariff (a : Jn)
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * wideGq a)
    (hc : 2 * a.C ≤ a.J) (ht : a.C ≤ a.B) (hi : a.J ≤ a.B + a.C) :
    commonFee a + offCommonFee a + lowFee small < gap A * (Profile.listCap + 1) := by
  rcases a with ⟨b, j, c⟩
  obtain ⟨hj, hb⟩ := limits capacity ht hi
  rw [total_eq]
  exact (total_le hj hb hc ht hi).trans_lt (by decide)

end Koala7000.ProfileList
end Z7000KListTariff
