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
    (hv : 48369 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

private theorem cutoff_0 : (gap A + 2) * Gq ⟨35, 0, 0⟩ < donorMargin := by
  refine excluded (n := 178) (v := 381463946724) (cofactor_zero 35) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨33, 1, 0⟩ < donorMargin := by
  refine excluded (n := 189) (v := 388102911165) (cofactor_index 33 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨32, 2, 0⟩ < donorMargin := by
  refine excluded (n := 195) (v := 382001685008) (cofactor_index 32 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨30, 3, 0⟩ < donorMargin := by
  refine excluded (n := 208) (v := 384849522480) (cofactor_index 30 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨28, 4, 0⟩ < donorMargin := by
  refine excluded (n := 223) (v := 384703513019) (cofactor_index 28 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨26, 5, 0⟩ < donorMargin := by
  refine excluded (n := 240) (v := 380365477663) (cofactor_index 26 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨22, 6, 0⟩ < donorMargin := by
  refine excluded (n := 284) (v := 387182193277) (cofactor_index 22 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨17, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 385925852130) (cofactor_index 17 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨9, 8, 0⟩ < donorMargin := by
  refine excluded (n := 244) (v := 387569581700) (cofactor_index 9 8 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_9 : (gap A + 2) * Gq ⟨5, 9, 0⟩ < donorMargin := by
  refine excluded (n := 217) (v := 363718271920) (cofactor_index 5 9 (by decide)) ?_ (by decide)
  decide +kernel

private def cutoff : ℕ → ℕ
  | 0 => 35
  | 1 => 33
  | 2 => 32
  | 3 => 30
  | 4 => 28
  | 5 => 26
  | 6 => 22
  | 7 => 17
  | _ => 9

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
    chartCaps = ⟨35388496, 10616551, 4587399⟩ := by
  have ha : a₀ small = 35388496 := rfl
  have hd : D small = 10616551 := rfl
  have he : e small = 4587399 := by
    have hx : t * (small.C - 1) + k - 2 = 4587399 := rfl
    have hy : D small / 2 = 5308275 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 143405780025569904 := by decide +kernel

private def fee (r n : ℕ) := 82706 * r + 48367 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨35388496, 10616551, 4587399⟩) (componentCap a) + 143405780025569904

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82706 := rfl
  have hgap : gap A = 48367 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 7914122623090250299

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 7914122623090250299)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 35 0 0 :=
  0x61b0d1199018f14 |+| 0x617ee76f4f1bf3e |+| 0x614cfdc50e36946 |+| 0x611b15357c20cb7 |+| 0x60e92ca5ea3a3e4 |+| 0x60b744165882ecd |+| 0x60855b86c6fad72 |+| 0x605372f735a1fd3 |+| 0x60218a67a4785f0 |+| 0x5fefa1d8137dfc9 |+| 0x5fbdb94882b2d5e |+| 0x5f8bd0b8f216eaf |+| 0x5f59e82961aa3bc |+| 0x5f27ff99d16cc85 |+| 0x5ef6170a415e90a |+| 0x5ec42e7ab17f94b |+| 0x5e9245eb21cfd48 |+| 0x5e605d5b924f501 |+| 0x5e2e74cc02fe076 |+| 0x5dfc8c3c73dbfa7 |+| 0x5dcaa3ace4e9294 |+| 0x5d98bb1d562593d |+| 0x5d66d28dc7913a2 |+| 0x5d34e9fe392c1c3 |+| 0x5d03016eaaf63a0 |+| 0x5cd118df1cef939 |+| 0x5c9f304f8f1828e |+| 0x5c6d47c0016ff9f |+| 0x5c3b5f3073f706c |+| 0x5c0976a0e6ad4f5 |+| 0x5bd78e115992d3a |+| 0x5ba5a581cca793b |+| 0x5b73bcf23feb8f8 |+| 0x5b41d462b35ec71 |+| 0x5b0febd327013a6 |+| done
private theorem cost_1_0 : Band 1 33 1 0 :=
  0x6096b8a6be324a0 |+| 0x6064da0747b67a4 |+| 0x6032fc82800a411 |+| 0x60011efdb88d43a |+| 0x5fcf4178f13f81f |+| 0x5f9d63f42a20fc0 |+| 0x5f6b866f6331b1d |+| 0x5f39a8ea9c71a36 |+| 0x5f07cb65d5e0d0b |+| 0x5ed5ede10f7f39c |+| 0x5ea4105c494cde9 |+| 0x5e7232d78349bf2 |+| 0x5e405552bd75db7 |+| 0x5e0e77cdf7d1338 |+| 0x5ddc9a49325bc75 |+| 0x5daabcc46d1596e |+| 0x5d78df3fa7fea23 |+| 0x5d4701bae316e94 |+| 0x5d1524361e5e6c1 |+| 0x5ce346b159d52aa |+| 0x5cb1692c957b24f |+| 0x5c7f8ba7d1505b0 |+| 0x5c4dae230d54ccd |+| 0x5c1bd09e49887a6 |+| 0x5be9f31985eb63b |+| 0x5bb81594c27d88c |+| 0x5b86380fff3ee99 |+| 0x5b545a8b3c2f862 |+| 0x5b227d06794f5e7 |+| 0x5af09f81b69e728 |+| 0x5abec1fcf41cc25 |+| 0x5a8ce47831ca4de |+| done
private theorem cost_2_0 : Band 2 32 2 0 :=
  0x5f7b549f7bfab9e |+| 0x5f4983e1b464949 |+| 0x5f17b323ecfdab0 |+| 0x5ee5e26625c5fd3 |+| 0x5eb411a85ebd8b2 |+| 0x5e8240ea97e454d |+| 0x5e50702cd13a5a4 |+| 0x5e1e9f6f0abf9b7 |+| 0x5decceb14474186 |+| 0x5dbafdf37e57d11 |+| 0x5d892d35b86ac58 |+| 0x5d575c77f2acf5b |+| 0x5d258bba2d1e61a |+| 0x5cf3bafc67bf095 |+| 0x5cc1ea3ea28eecc |+| 0x5c901980dd8e0bf |+| 0x5c5e48c318bc66e |+| 0x5c2c78055419fd9 |+| 0x5bfaa7478fa6d00 |+| 0x5bc8d689cb62de3 |+| 0x5b9705cc074e282 |+| 0x5b65350e4368add |+| 0x5b3364507fb26f4 |+| 0x5b019392bc2b6c7 |+| 0x5acfc2d4f8d3a56 |+| 0x5a9df21735ab1a1 |+| 0x5a6c215972b1ca8 |+| 0x5a3a509bafe7b6b |+| 0x5a087fdded4cdea |+| 0x59d6af202ae1425 |+| done
private theorem cost_2_1 : Band 1 32 2 1 :=
  0x61bea1f55dc9cb6 |+| 0x618cd1d91d1093a |+| 0x6431e558f7e820e |+| 0x66d6f8d8d2eee9e |+| 0x697c0c58ae24eea |+| 0x6c211fd8898a2f2 |+| 0x6ec63358651eab6 |+| 0x716b46d840e2636 |+| 0x74105a581cd5572 |+| 0x76b56dd7f8f786a |+| 0x795a8157d548f1e |+| 0x7bff94d7b1c998e |+| 0x7ea4a8578e797ba |+| 0x8149bbd76b589a2 |+| 0x83eecf574866f46 |+| 0x8693e2d725a48a6 |+| 0x8938f65703115c2 |+| 0x8bde09d6e0ad69a |+| 0x8e831d56be78b2e |+| 0x912830d69c7337e |+| 0x93cd44567a9cf8a |+| 0x967257d658f5f52 |+| 0x99176b56377e2d6 |+| 0x9bbc7ed61635a16 |+| 0x9e619255f51c512 |+| 0xa106a5d5d4323ca |+| 0xa3abb955b37763e |+| 0xa650ccd592ebc6e |+| 0xa8f5e055728f65a |+| 0xab9af3d55262402 |+| 0xae4007553264566 |+| done
private theorem cost_3_0 : Band 3 30 3 0 :=
  0x5e6178973fa7e55 |+| 0x5e2fb385cae0a04 |+| 0x5dfdee74564896f |+| 0x5dcc2962e1dfc96 |+| 0x5d9a64516da6379 |+| 0x5d689f3ff99be18 |+| 0x5d36da2e85c0c73 |+| 0x5d05151d1214e8a |+| 0x5cd3500b9e9845d |+| 0x5ca18afa2b4adec |+| 0x5c6fc5e8b82cb37 |+| 0x5c3e00d7453dc3e |+| 0x5c0c3bc5d27e101 |+| 0x5bda76b45fed980 |+| 0x5ba8b1a2ed8c5bb |+| 0x5b76ec917b5a5b2 |+| 0x5b4527800957965 |+| 0x5b13626e97840d4 |+| 0x5ae19d5d25dfbff |+| 0x5aafd84bb46aae6 |+| 0x5a7e133a4324d89 |+| 0x5a4c4e28d20e3e8 |+| 0x5a1a89176126e03 |+| 0x59e8c405f06ebda |+| 0x59b6fef47fe5d6d |+| 0x598539e30f8c2bc |+| 0x595374d19f61bc7 |+| done
private theorem cost_3_1 : Band 2 30 3 1 :=
  0x6ed73f3b3eae578 |+| 0x6ea57a29c8764d6 |+| 0x7b12463b99464c6 |+| 0x877f124d6a45872 |+| 0x93ebde5f3b73fda |+| 0xa058aa710cd1afe |+| 0xacc57682de5e9de |+| 0xb9324294b01ac7a |+| 0xc59f0ea682062d2 |+| 0xd20bdab85420ce6 |+| 0xde78a6ca266aab6 |+| 0xeae572dbf8e3c42 |+| 0xf7523eedcb8c18a |+| 0x103bf0aff9e63a8e |+| 0x1102bd711716a74e |+| 0x11c98a32344a07ca |+| 0x129056f351805c02 |+| 0x135723b46eb9a3f6 |+| 0x141df0758bf5dfa6 |+| 0x14e4bd36a9350f12 |+| 0x15ab89f7c677323a |+| 0x167256b8e3bc491e |+| 0x1739237a010453be |+| 0x17fff03b1e4f521a |+| 0x18c6bcfc3b9d4432 |+| 0x198d89bd58ee2a06 |+| 0x1a54567e76420396 |+| 0x1b1b233f9398d0e2 |+| done
private theorem cost_4_0 : Band 4 28 4 0 :=
  0x5d469bbffafdfec |+| 0x5d14e4170eb21e1 |+| 0x5ce32c6e2295792 |+| 0x5cb174c536a80ff |+| 0x5c7fbd1c4ae9e28 |+| 0x5c4e05735f5af0d |+| 0x5c1c4dca73fb3ae |+| 0x5bea962188cac0b |+| 0x5bb8de789dc9824 |+| 0x5b8726cfb2f77f9 |+| 0x5b556f26c854b8a |+| 0x5b23b77ddde12d7 |+| 0x5af1ffd4f39cde0 |+| 0x5ac0482c0987ca5 |+| 0x5a8e90831fa1f26 |+| 0x5a5cd8da35eb563 |+| 0x5a2b21314c63f5c |+| 0x59f96988630bd11 |+| 0x59c7b1df79e2e82 |+| 0x5995fa3690e93af |+| 0x5964428da81ec98 |+| 0x59328ae4bf8393d |+| 0x5900d33bd71799e |+| 0x58cf1b92eedadbb |+| done
private theorem cost_4_1 : Band 3 28 4 1 :=
  0x8657c58f40fc50e |+| 0x86260d44caf1f88 |+| 0x9cab57327a88766 |+| 0xb330a1202a4e300 |+| 0xc9b5eb0dda43256 |+| 0xe03b34fb8a67568 |+| 0xf6c07ee93abac36 |+| 0x10d45c8d6eb3d6c0 |+| 0x123cb12c49bef506 |+| 0x13a505cb24cd0708 |+| 0x150d5a69ffde0cc6 |+| 0x1675af08daf20640 |+| 0x17de03a7b608f376 |+| 0x194658469122d468 |+| 0x1aaeace56c3fa916 |+| 0x1c170184475f7180 |+| 0x1d7f562322822da6 |+| 0x1ee7aac1fda7dd88 |+| 0x204fff60d8d08126 |+| 0x21b853ffb3fc1880 |+| 0x2320a89e8f2aa396 |+| 0x2488fd3d6a5c2268 |+| 0x25f151dc459094f6 |+| 0x2759a67b20c7fb40 |+| 0x28c1fb19fc025546 |+| done
private theorem cost_4_2 : Band 2 28 4 2 :=
  0x995371428b5e89e |+| 0x9921bab44ae917c |+| 0x98f004260a8b438 |+| 0xb9de83803a19630 |+| 0xdacd02da6a93ad4 |+| 0xfbbb82349bfa224 |+| 0x11caa018ece4cc20 |+| 0x13d9880e9018b8c8 |+| 0x15e87004335b681c |+| 0x17f757f9d6acda1c |+| 0x1a063fef7a0d0ec8 |+| 0x1c1527e51d7c0620 |+| 0x1e240fdac0f9c024 |+| 0x2032f7d064863cd4 |+| 0x2241dfc608217c30 |+| 0x2450c7bbabcb7e38 |+| 0x265fafb14f8442ec |+| 0x286e97a6f34bca4c |+| 0x2a7d7f9c97221458 |+| 0x2c8c67923b072110 |+| 0x2e9b4f87defaf074 |+| 0x30aa377d82fd8284 |+| 0x32b91f73270ed740 |+| 0x34c80768cb2eeea8 |+| 0x36d6ef5e6f5dc8bc |+| 0x38e5d754139b657c |+| done
private theorem cost_5_0 : Band 5 26 5 0 :=
  0x5c2cfc22541efcd |+| 0x5bfb5025baa1fc6 |+| 0x5bc9a429215437b |+| 0x5b97f82c8835aec |+| 0x5b664c2fef46619 |+| 0x5b34a0335686502 |+| 0x5b02f436bdf57a7 |+| 0x5ad1483a2593e08 |+| 0x5a9f9c3d8d61825 |+| 0x5a6df040f55e5fe |+| 0x5a3c44445d8a793 |+| 0x5a0a9847c5e5ce4 |+| 0x59d8ec4b2e705f1 |+| 0x59a7404e972a2ba |+| 0x59759452001333f |+| 0x5943e855692b780 |+| 0x59123c58d272f7d |+| 0x58e0905c3be9b36 |+| 0x58aee45fa58faab |+| 0x587d38630f64ddc |+| 0x584b8c6679694c9 |+| done
private theorem cost_5_1 : Band 4 26 5 1 :=
  0xa7f243b4170c6da |+| 0xa7c096746b8342e |+| 0xc85e5c81c433bb8 |+| 0xe8fc228f1d136fe |+| 0x10999e89c7622600 |+| 0x12a37aea9cf608be |+| 0x14ad574b728cdf38 |+| 0x16b733ac4826a96e |+| 0x18c1100d1dc36760 |+| 0x1acaec6df363190e |+| 0x1cd4c8cec905be78 |+| 0x1edea52f9eab579e |+| 0x20e881907453e480 |+| 0x22f25df149ff651e |+| 0x24fc3a521fadd978 |+| 0x270616b2f55f418e |+| 0x290ff313cb139d60 |+| 0x2b19cf74a0caecee |+| 0x2d23abd576853038 |+| 0x2f2d88364c42673e |+| 0x3137649722029200 |+| 0x334140f7f7c5b07e |+| done
private theorem cost_5_2 : Band 3 26 5 2 :=
  0xe2ae423beb9dc92 |+| 0xe27c96b875a984a |+| 0xe24aeb34ffccde0 |+| 0x11c25cb2ca221d9c |+| 0x15600ab244563004 |+| 0x18fdb8b1be990518 |+| 0x1c9b66b138ea9cd8 |+| 0x203914b0b34af744 |+| 0x23d6c2b02dba145c |+| 0x277470afa837f420 |+| 0x2b121eaf22c49690 |+| 0x2eafccae9d5ffbac |+| 0x324d7aae180a2374 |+| 0x35eb28ad92c30de8 |+| 0x3988d6ad0d8abb08 |+| 0x3d2684ac88612ad4 |+| 0x40c432ac03465d4c |+| 0x4461e0ab7e3a5270 |+| 0x47ff8eaaf93d0a40 |+| 0x4b9d3caa744e84bc |+| 0x4f3aeaa9ef6ec1e4 |+| 0x52d898a96a9dc1b8 |+| 0x567646a8e5db8438 |+| done
private theorem cost_6_0 : Band 6 22 6 0 :=
  0x5b12a5d984950d2 |+| 0x5ae107457393711 |+| 0x5aaf68b162c110c |+| 0x5a7dca1d521dec3 |+| 0x5a4c2b8941aa036 |+| 0x5a1a8cf53165565 |+| 0x59e8ee61214fe50 |+| 0x59b74fcd1169af7 |+| 0x5985b13901b2b5a |+| 0x595412a4f22af79 |+| 0x59227410e2d2754 |+| 0x58f0d57cd3a92eb |+| 0x58bf36e8c4af23e |+| 0x588d9854b5e454d |+| 0x585bf9c0a748c18 |+| 0x582a5b2c98dc69f |+| done
private theorem cost_6_1 : Band 5 22 6 1 :=
  0xd3a4317d3b1092e |+| 0xd37291048fb519e |+| 0xfe28d4edc72c116 |+| 0x128df18d6fed244a |+| 0x153955cc036a7b3a |+| 0x17e4ba0a96eac5e6 |+| 0x1a901e492a6e044e |+| 0x1d3b8287bdf43672 |+| 0x1fe6e6c6517d5c52 |+| 0x22924b04e50975ee |+| 0x253daf4378988346 |+| 0x27e913820c2a845a |+| 0x2a9477c09fbf792a |+| 0x2d3fdbff335761b6 |+| 0x2feb403dc6f23dfe |+| 0x3296a47c5a900e02 |+| 0x354208baee30d1c2 |+| done
private theorem cost_6_2 : Band 4 22 6 2 :=
  0x145e667dc9d36692 |+| 0x145b4c920276fd66 |+| 0x145832a63b1c0e18 |+| 0x1989b3042afaac6a |+| 0x1ebb33621ae80d68 |+| 0x23ecb3c00ae43112 |+| 0x291e341dfaef1768 |+| 0x2e4fb47beb08c06a |+| 0x338134d9db312c18 |+| 0x38b2b537cb685a72 |+| 0x3de43595bbae4b78 |+| 0x4315b5f3ac02ff2a |+| 0x484736519c667588 |+| 0x4d78b6af8cd8ae92 |+| 0x52aa370d7d59aa48 |+| 0x57dbb76b6de968aa |+| 0x5d0d37c95e87e9b8 |+| 0x623eb8274f352d72 |+| done
private theorem cost_6_3 : Band 3 22 6 3 :=
  0x1634b56de30524e3 |+| 0x16319b9ddf020a1b |+| 0x162e81cddb006931 |+| 0x162b67fdd7004225 |+| 0x1c037c90aa6e16db |+| 0x21db91237e024c1d |+| 0x27b3a5b651bce1eb |+| 0x2d8bba49259dd845 |+| 0x3363cedbf9a52f2b |+| 0x393be36ecdd2e69d |+| 0x3f13f801a226fe9b |+| 0x44ec0c9476a17725 |+| 0x4ac421274b42503b |+| 0x509c35ba200989dd |+| 0x56744a4cf4f7240b |+| 0x5c4c5edfca0b1ec5 |+| 0x622473729f457a0b |+| 0x67fc880574a635dd |+| 0x6dd49c984a2d523b |+| done
private theorem cost_7_0 : Band 7 17 7 0 :=
  0x59d58da5f11afb5 |+| 0x59a3fc7a6894c3a |+| 0x59726b4ee03dc7b |+| 0x5940da235816078 |+| 0x590f48f7d01d831 |+| 0x58ddb7cc48543a6 |+| 0x58ac26a0c0ba2d7 |+| 0x587a9575394f5c4 |+| 0x58490449b213c6d |+| 0x5817731e2b076d2 |+| done
private theorem cost_7_1 : Band 6 17 7 1 :=
  0x1096fccf3532ab74 |+| 0x1093e378572506be |+| 0x13e0cf78e52e15e2 |+| 0x172dbb79733a18c2 |+| 0x1a7aa77a01490f5e |+| 0x1dc7937a8f5af9b6 |+| 0x21147f7b1d6fd7ca |+| 0x24616b7bab87a99a |+| 0x27ae577c39a26f26 |+| 0x2afb437cc7c0286e |+| 0x2e482f7d55e0d572 |+| done
private theorem cost_7_2 : Band 5 17 7 2 :=
  0x1c25d2d599f5f970 |+| 0x1c22b99a7f41a31e |+| 0x1c1fa05f648ec6aa |+| 0x22e4f30006cbeb50 |+| 0x29aa45a0a917d2a2 |+| 0x306f98414b727ca0 |+| 0x3734eae1eddbe94a |+| 0x3dfa3d82905418a0 |+| 0x44bf902332db0aa2 |+| 0x4b84e2c3d570bf50 |+| 0x524a3564781536aa |+| 0x590f88051ac870b0 |+| done
private theorem cost_7_3 : Band 4 17 7 3 :=
  0x216566c494a2db67 |+| 0x21624da53d47d379 |+| 0x215f3485e5ee4569 |+| 0x215c1b668e963137 |+| 0x29b540d4b52433a9 |+| 0x320e6642dbd896a7 |+| 0x3a678bb102b35a31 |+| 0x42c0b11f29b47e47 |+| 0x4b19d68d50dc02e9 |+| 0x5372fbfb7829e817 |+| 0x5bcc21699f9e2dd1 |+| 0x642546d7c738d417 |+| 0x6c7e6c45eef9dae9 |+| done
private theorem cost_8_0 : Band 8 9 8 0 :=
  0x58bb9a95dc87748 |+| done
private theorem cost_8_1 : Band 7 9 8 1 :=
  0x14953223198e5086 |+| 0x14921998ab8386ec |+| done
private theorem cost_8_2 : Band 6 9 8 2 :=
  0x258100a866c4b37e |+| 0x257de839bc133848 |+| 0x257acfcb116336f0 |+| done
private theorem cost_8_3 : Band 5 9 8 3 :=
  0x2f2b4470127c007f |+| 0x2f282c1d2b23d3ad |+| 0x2f2513ca43cd20b9 |+| 0x2f21fb775c77e7a3 |+| done
private theorem cost_8_4 : Band 4 9 8 4 :=
  0x31a82a4b26127d1c |+| 0x31a5121402139eae |+| 0x31a1f9dcde163a1e |+| 0x319ee1a5ba1a4f6c |+| 0x319bc96e961fde98 |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 8) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 7914122623090250299 := by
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
