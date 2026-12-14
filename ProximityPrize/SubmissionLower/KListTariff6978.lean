import ProximityPrize.Benchmark.TargetLower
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
  refine excluded (n := 215) (v := 460910827555) (cofactor_zero 29) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨27, 1, 0⟩ < donorMargin := by
  refine excluded (n := 231) (v := 470378252905) (cofactor_index 27 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨26, 2, 0⟩ < donorMargin := by
  refine excluded (n := 240) (v := 460627039589) (cofactor_index 26 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨24, 3, 0⟩ < donorMargin := by
  refine excluded (n := 260) (v := 462736149859) (cofactor_index 24 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨22, 4, 0⟩ < donorMargin := by
  refine excluded (n := 284) (v := 458465291095) (cofactor_index 22 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨18, 5, 0⟩ < donorMargin := by
  refine excluded (n := 347) (v := 469188786451) (cofactor_index 18 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨13, 6, 0⟩ < donorMargin := by
  refine excluded (n := 326) (v := 464115792450) (cofactor_index 13 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨4, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 467661315940) (cofactor_index 4 7 (by decide)) ?_ (by decide)
  decide +kernel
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

private theorem low_eq : lowFee small = 49043290661959218 := by decide +kernel

private def fee (r n : ℕ) := 82531 * r + 48542 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨27262249, 7995181, 3538851⟩) (componentCap a) + 49043290661959218

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82531 := rfl
  have hgap : gap A = 48542 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 3928453703060592190

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 3928453703060592190)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail


private theorem cost_0_0 : Band 0 29 0 0 :=
  0x313458589234e10 |+| 0x310f04385e2f322 |+| 0x30e9b0182a41370 |+| 0x30c45d120c03ce0 |+| 0x309f0a0bedf5cc8 |+| 0x3079b705d017328 |+| 0x305463ffb268000 |+| 0x302f10f994e8350 |+| 0x3009bdf37797d18 |+| 0x2fe46aed5a76d58 |+| 0x2fbf17e73d85410 |+| 0x2f99c4e120c3140 |+| 0x2f7471db04304e8 |+| 0x2f4f1ed4e7ccf08 |+| 0x2f29cbcecb98fa0 |+| 0x2f0478c8af946b0 |+| 0x2edf25c293bf438 |+| 0x2eb9d2bc7819838 |+| 0x2e947fb65ca32b0 |+| 0x2e6f2cb0415c3a0 |+| 0x2e49d9aa2644b08 |+| 0x2e2486a40b5c8e8 |+| 0x2dff339df0a3d40 |+| 0x2dd9e097d61a810 |+| 0x2db48d91bbc0958 |+| 0x2d8f3a8ba196118 |+| 0x2d69e785879af50 |+| 0x2d44947f6dcf400 |+| 0x2d1f41795432f28 |+| done
private theorem cost_1_0 : Band 1 27 1 0 :=
  0x305c52f28890ad9 |+| 0x30370752623ef39 |+| 0x3011bccc519dcbb |+| 0x2fec7246412c0b5 |+| 0x2fc727c030e9b27 |+| 0x2fa1dd3a20d6c11 |+| 0x2f7c92b410f3373 |+| 0x2f57482e013f14d |+| 0x2f31fda7f1ba59f |+| 0x2f0cb321e265069 |+| 0x2ee7689bd33f1ab |+| 0x2ec21e15c448965 |+| 0x2e9cd38fb581797 |+| 0x2e778909a6e9c41 |+| 0x2e523e839881763 |+| 0x2e2cf3fd8a488fd |+| 0x2e07a9777c3f10f |+| 0x2de25ef16e64f99 |+| 0x2dbd146b60ba49b |+| 0x2d97c9e5533f015 |+| 0x2d727f5f45f3207 |+| 0x2d4d34d938d6a71 |+| 0x2d27ea532be9953 |+| 0x2d029fcd1f2bead |+| 0x2cdd5547129da7f |+| 0x2cb80ac1063ecc9 |+| done
private theorem cost_2_0 : Band 2 26 2 0 :=
  0x2f83bd33eb7e069 |+| 0x2f5e7c47fd21652 |+| 0x2f393b5c0ef42b3 |+| 0x2f13fa7020f658c |+| 0x2eeeb9843327edd |+| 0x2ec978984588ea6 |+| 0x2ea437ac58194e7 |+| 0x2e7ef6c06ad91a0 |+| 0x2e59b5d47dc84d1 |+| 0x2e3474e890e6e7a |+| 0x2e0f33fca434e9b |+| 0x2de9f310b7b2534 |+| 0x2dc4b224cb5f245 |+| 0x2d9f7138df3b5ce |+| 0x2d7a304cf346fcf |+| 0x2d54ef610782048 |+| 0x2d2fae751bec739 |+| 0x2d0a6d8930864a2 |+| 0x2ce52c9d454f883 |+| 0x2cbfebb15a482dc |+| 0x2c9aaac56f703ad |+| 0x2c7569d984c7af6 |+| 0x2c5028ed9a4e8b7 |+| 0x2c2ae801b004cf0 |+| done
private theorem cost_2_1 : Band 1 26 2 1 :=
  0x31c65b43db79a6b |+| 0x31a11a57ec14b87 |+| 0x3451334abe60637 |+| 0x37014c3d90db75f |+| 0x39b165306385eff |+| 0x3c617e23365fd17 |+| 0x3f11971609691a7 |+| 0x41c1b008dca1caf |+| 0x4471c8fbb009e2f |+| 0x4721e1ee83a1627 |+| 0x49d1fae15768497 |+| 0x4c8213d42b5e97f |+| 0x4f322cc6ff844df |+| 0x51e245b9d3d96b7 |+| 0x54925eaca85df07 |+| 0x5742779f7d11dcf |+| 0x59f2909251f530f |+| 0x5ca2a9852707ec7 |+| 0x5f52c277fc4a0f7 |+| 0x6202db6ad1bb99f |+| 0x64b2f45da75c8bf |+| 0x67630d507d2ce57 |+| 0x6a132643532ca67 |+| 0x6cc33f36295bcef |+| 0x6f735828ffba5ef |+| done
private theorem cost_3_0 : Band 3 24 3 0 :=
  0x2eabe68e2cf795d |+| 0x2e86aec37d1d1f2 |+| 0x2e6176f8cd720ff |+| 0x2e3c3f2e1df6684 |+| 0x2e1707636eaa281 |+| 0x2df1cf98bf8d4f6 |+| 0x2dcc97ce109fde3 |+| 0x2da7600361e1d48 |+| 0x2d822838b353325 |+| 0x2d5cf06e04f3f7a |+| 0x2d37b8a356c4247 |+| 0x2d1280d8a8c3b8c |+| 0x2ced490dfaf2b49 |+| 0x2cc811434d5117e |+| 0x2ca2d9789fdee2b |+| 0x2c7da1adf29c150 |+| 0x2c5869e34588aed |+| 0x2c33321898a4b02 |+| 0x2c0dfa4debf018f |+| 0x2be8c2833f6ae94 |+| 0x2bc38ab89315211 |+| done
private theorem cost_3_1 : Band 2 24 3 1 :=
  0x3f19473a3ec9b0f |+| 0x3ef40ece5d18b79 |+| 0x4b669198a4c34d9 |+| 0x57d91462ec9d4b1 |+| 0x644b972d34a6b01 |+| 0x70be19f77cdf7c9 |+| 0x7d309cc1c547b09 |+| 0x89a31f8c0ddf4c1 |+| 0x9615a25656a64f1 |+| 0xa28825209f9cb99 |+| 0xaefaa7eae8c28b9 |+| 0xbb6d2ab53217c51 |+| 0xc7dfad7f7b9c661 |+| 0xd4523049c5506e9 |+| 0xe0c4b3140f33de9 |+| 0xed3735de5946b61 |+| 0xf9a9b8a8a388f51 |+| 0x1061c3b72edfa9b9 |+| 0x1128ebe3d389ba99 |+| 0x11f014107836c1f1 |+| 0x12b73c3d1ce6bfc1 |+| 0x137e6469c199b409 |+| done
private theorem cost_4_0 : Band 4 22 4 0 :=
  0x2dd3b92ca7c3c1a |+| 0x2dae8b9d4b13bb0 |+| 0x2d895e0dee931be |+| 0x2d64307e9241e44 |+| 0x2d3f02ef3620142 |+| 0x2d19d55fda2dab8 |+| 0x2cf4a7d07e6aaa6 |+| 0x2ccf7a4122d710c |+| 0x2caa4cb1c772dea |+| 0x2c851f226c3e140 |+| 0x2c5ff1931138b0e |+| 0x2c3ac403b662b54 |+| 0x2c1596745bbc212 |+| 0x2bf068e50144f48 |+| 0x2bcb3b55a6fd2f6 |+| 0x2ba60dc64ce4d1c |+| 0x2b80e036f2fbdba |+| 0x2b5bb2a799424d0 |+| done
private theorem cost_4_1 : Band 3 22 4 1 :=
  0x56cf33cbe318a0c |+| 0x56aa04fa23c3e19 |+| 0x6d2f8a842bd6d96 |+| 0x83b5100e341938b |+| 0x9a3a95983c8aff8 |+| 0xb0c01b22452c2dd |+| 0xc745a0ac4dfcc3a |+| 0xddcb263656fcc0f |+| 0xf450abc0602c25c |+| 0x10ad6314a698af21 |+| 0x1215bb6d4731925e |+| 0x137e13c5e7cd6c13 |+| 0x14e66c1e886c3c40 |+| 0x164ec477290e02e5 |+| 0x17b71ccfc9b2c002 |+| 0x191f75286a5a7397 |+| 0x1a87cd810b051da4 |+| 0x1bf025d9abb2be29 |+| 0x1d587e324c635526 |+| done
private theorem cost_4_2 : Band 2 22 4 2 :=
  0x69c127f087f1bb8 |+| 0x699bfa38dd2d8de |+| 0x6976cc813281140 |+| 0x8a5fe3275f7a45e |+| 0xab48f9cd8d607d4 |+| 0xcc321073bc33ba2 |+| 0xed1b2719ebf3fc8 |+| 0x10e043dc01ca1446 |+| 0x12eed54664e3b91c |+| 0x14fd66b0c80c2e4a |+| 0x170bf81b2b4373d0 |+| 0x191a89858e8989ae |+| 0x1b291aeff1de6fe4 |+| 0x1d37ac5a55422672 |+| 0x1f463dc4b8b4ad58 |+| 0x2154cf2f1c360496 |+| 0x236360997fc62c2c |+| 0x2571f203e365241a |+| 0x2780836e4712ec60 |+| 0x298f14d8aacf84fe |+| done
private theorem cost_5_0 : Band 5 18 5 0 :=
  0x2ce5637c08e07bf |+| 0x2cc04027ff5ae56 |+| 0x2c9b1cd3f604b65 |+| 0x2c75f97fecddeec |+| 0x2c50d62be3e68eb |+| 0x2c2bb2d7db1e962 |+| 0x2c068f83d286051 |+| 0x2be16c2fca1cdb8 |+| 0x2bbc48dbc1e3197 |+| 0x2b972587b9d8bee |+| 0x2b720233b1fdcbd |+| 0x2b4cdedfaa52404 |+| 0x2b27bb8ba2d61c3 |+| done
private theorem cost_5_1 : Band 4 18 5 1 :=
  0x7898d759a24382a |+| 0x7873b107f0a2b85 |+| 0x990c3837a475cca |+| 0xb9a4bf675878487 |+| 0xda3d46970caa2bc |+| 0xfad5cdc6c10b769 |+| 0x11b6e54f6759c28e |+| 0x13c06dc262a5c42b |+| 0x15c9f6355df4bc40 |+| 0x17d37ea85946aacd |+| 0x19dd071b549b8fd2 |+| 0x1be68f8e4ff36b4f |+| 0x1df018014b4e3d44 |+| 0x1ff9a07446ac05b1 |+| done
private theorem cost_5_2 : Band 3 18 5 2 :=
  0xb335900dc8049d2 |+| 0xb3106ad62af4646 |+| 0xb2eb459e8dfbdf6 |+| 0xecb33a41a70d618 |+| 0x1267b2ee4c10be92 |+| 0x160432387dbf7764 |+| 0x19a0b182af7d008e |+| 0x1d3d30cce1495a10 |+| 0x20d9b017132483ea |+| 0x24762f61450e7e1c |+| 0x2812aeab770748a6 |+| 0x2baf2df5a90ee388 |+| 0x2f4bad3fdb254ec2 |+| 0x32e82c8a0d4a8a54 |+| 0x3684abd43f7e963e |+| done
private theorem cost_6_0 : Band 6 13 6 0 :=
  0x2c0d8272b14c1cd |+| 0x2be86959faf0f65 |+| 0x2bc3504144c5375 |+| 0x2b9e37288ec8dfd |+| 0x2b791e0fd8fbefd |+| 0x2b5404f7235e675 |+| 0x2b2eebde6df0465 |+| done
private theorem cost_6_1 : Band 5 13 6 1 :=
  0xa4751cb007fef2d |+| 0xa44ffff878ba62b |+| 0xcefb89e7ecf5d8d |+| 0xf9a713d76160b67 |+| 0x124529dc6d5fafb9 |+| 0x14efe27b64ac4a83 |+| 0x179a9b1a5bfbdbc5 |+| 0x1a4553b9534e637f |+| done
private theorem cost_6_2 : Band 4 13 6 2 :=
  0x1167a04b9f630fb1 |+| 0x11654e91c7b7cfc8 |+| 0x1162fcd7f00e0b1b |+| 0x1692739075113fae |+| 0x1bc1ea48fa234499 |+| 0x20f161017f4419dc |+| 0x2620d7ba0473bf77 |+| 0x2b504e7289b2356a |+| 0x307fc52b0eff7bb5 |+| done
private theorem cost_6_3 : Band 3 13 6 3 :=
  0x133cf9ec2181bd71 |+| 0x133aa843eb1f86a1 |+| 0x1338569bb4becb0d |+| 0x133604f37e5f8ab5 |+| 0x190bb59b68f1b5d9 |+| 0x1ee1664353aa6515 |+| 0x24b716eb3e899869 |+| 0x2a8cc793298f4fd5 |+| 0x3062783b14bb8b59 |+| 0x363828e3000e4af5 |+| done
private theorem total_le {b j c : ℕ} (hj : j ≤ 6) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 3928453703060592190 := by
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
