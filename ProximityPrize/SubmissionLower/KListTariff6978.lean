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
    (hv : 48505 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

local notation:65 s:65 " +[" len "," val "]" => extendSum (n := len) (y := val) s rfl

private theorem cutoff_0 : (gap A + 2) * Gq ⟨30, 0, 0⟩ < donorMargin := by
  refine excluded (n := 208) (v := 445462809610) (cofactor_zero 30) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨29, 1, 0⟩ < donorMargin := by
  refine excluded (n := 215) (v := 439364797608) (cofactor_index 29 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨27, 2, 0⟩ < donorMargin := by
  refine excluded (n := 231) (v := 445397014980) (cofactor_index 27 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨25, 3, 0⟩ < donorMargin := by
  refine excluded (n := 250) (v := 447760776084) (cofactor_index 25 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨23, 4, 0⟩ < donorMargin := by
  refine excluded (n := 271) (v := 444565280874) (cofactor_index 23 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨20, 5, 0⟩ < donorMargin := by
  refine excluded (n := 312) (v := 445117109434) (cofactor_index 20 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨15, 6, 0⟩ < donorMargin := by
  refine excluded (n := 326) (v := 447000201738) (cofactor_index 15 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨7, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 448799285830) (cofactor_index 7 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨4, 8, 0⟩ < donorMargin := by
  refine excluded (n := 244) (v := 411638205300) (cofactor_index 4 8 (by decide)) ?_ (by decide)
  decide +kernel
private def cutoff : ℕ → ℕ
  | 0 => 30
  | 1 => 29
  | 2 => 27
  | 3 => 25
  | 4 => 23
  | 5 => 20
  | 6 => 15
  | _ => 7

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

private theorem low_eq : lowFee small = 49066465623310383 := by decide +kernel

private def fee (r n : ℕ) := 82570 * r + 48503 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨27262249, 7995181, 3538851⟩) (componentCap a) + 49066465623310383

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82570 := rfl
  have hgap : gap A = 48503 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 4750033949636587339

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 4750033949636587339)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail


private theorem cost_0_0 : Band 0 30 0 0 :=
  0x313a4c273f46438 |+| 0x3114f38303cc7cb |+| 0x30ef9adec86a64c |+| 0x30ca4354c4d8a6e |+| 0x30a4ebcac17646c |+| 0x307f9440be43446 |+| 0x305a3cb6bb3f9fc |+| 0x3034e52cb86b58e |+| 0x300f8da2b5c66fc |+| 0x2fea3618b350e46 |+| 0x2fc4de8eb10ab6c |+| 0x2f9f8704aef3e6e |+| 0x2f7a2f7aad0c74c |+| 0x2f54d7f0ab54606 |+| 0x2f2f8066a9cba9c |+| 0x2f0a28dca87250e |+| 0x2ee4d152a74855c |+| 0x2ebf79c8a64db86 |+| 0x2e9a223ea58278c |+| 0x2e74cab4a4e696e |+| 0x2e4f732aa47a12c |+| 0x2e2a1ba0a43cec6 |+| 0x2e04c416a42f23c |+| 0x2ddf6c8ca450b8e |+| 0x2dba1502a4a1abc |+| 0x2d94bd78a521fc6 |+| 0x2d6f65eea5d1aac |+| 0x2d4a0e64a6b0b6e |+| 0x2d24b6daa7bf20c |+| 0x2cff5f50a8fce86 |+| done
private theorem cost_1_0 : Band 1 29 1 0 :=
  0x30622c9f400446d |+| 0x303cdc7c197caaa |+| 0x30178d732ac5688 |+| 0x2ff23e6a3c3d842 |+| 0x2fccef614de4fd8 |+| 0x2fa7a0585fbbd4a |+| 0x2f82514f71c2098 |+| 0x2f5d024683f79c2 |+| 0x2f37b33d965c8c8 |+| 0x2f126434a8f0daa |+| 0x2eed152bbbb4868 |+| 0x2ec7c622cea7902 |+| 0x2ea27719e1c9f78 |+| 0x2e7d2810f51bbca |+| 0x2e57d908089cdf8 |+| 0x2e3289ff1c4d602 |+| 0x2e0d3af6302d3e8 |+| 0x2de7ebed443c7aa |+| 0x2dc29ce4587b148 |+| 0x2d9d4ddb6ce90c2 |+| 0x2d77fed28186618 |+| 0x2d52afc9965314a |+| 0x2d2d60c0ab4f258 |+| 0x2d0811b7c07a942 |+| 0x2ce2c2aed5d5608 |+| 0x2cbd73a5eb5f8aa |+| 0x2c98249d0119128 |+| 0x2c72d5941701f82 |+| done
private theorem cost_2_0 : Band 2 27 2 0 :=
  0x2f897cad3712d4a |+| 0x2f64373f93fe16a |+| 0x2f3ef1d1f118b66 |+| 0x2f19ac644e62b3e |+| 0x2ef466f6abdc0f2 |+| 0x2ecf21890984c82 |+| 0x2ea9dc1b675cdee |+| 0x2e8496adc564536 |+| 0x2e5f5140239b25a |+| 0x2e3a0bd2820155a |+| 0x2e14c664e096e36 |+| 0x2def80f73f5bcee |+| 0x2dca3b899e50182 |+| 0x2da4f61bfd73bf2 |+| 0x2d7fb0ae5cc6c3e |+| 0x2d5a6b40bc49266 |+| 0x2d3525d31bfae6a |+| 0x2d0fe0657bdc04a |+| 0x2cea9af7dbec806 |+| 0x2cc5558a3c2c59e |+| 0x2ca0101c9c9b912 |+| 0x2c7acaaefd3a262 |+| 0x2c5585415e0818e |+| 0x2c303fd3bf05696 |+| 0x2c0afa66203217a |+| done
private theorem cost_2_1 : Band 1 27 2 1 :=
  0x31cc60bc5d5344f |+| 0x31a71b4eb936354 |+| 0x3457877f3fa9c89 |+| 0x3707f3afc64cb9a |+| 0x39b85fe04d1f087 |+| 0x3c68cc10d420b50 |+| 0x3f1938415b51bf5 |+| 0x41c9a471e2b2276 |+| 0x447a10a26a41ed3 |+| 0x472a7cd2f20110c |+| 0x49dae90379ef921 |+| 0x4c8b5534020d712 |+| 0x4f3bc1648a5aadf |+| 0x51ec2d9512d7488 |+| 0x549c99c59b8340d |+| 0x574d05f6245e96e |+| 0x59fd7226ad694ab |+| 0x5cadde5736a35c4 |+| 0x5f5e4a87c00ccb9 |+| 0x620eb6b849a598a |+| 0x64bf22e8d36dc37 |+| 0x676f8f195d654c0 |+| 0x6a1ffb49e78c325 |+| 0x6cd0677a71e2766 |+| 0x6f80d3aafc68183 |+| 0x72313fdb871d17c |+| done
private theorem cost_3_0 : Band 3 25 3 0 :=
  0x2eb18beb2ac4c24 |+| 0x2e8c4f9fe0f0478 |+| 0x2e671354974b2a8 |+| 0x2e41d7094dd56b4 |+| 0x2e1c9abe048f09c |+| 0x2df75e72bb78060 |+| 0x2dd222277290600 |+| 0x2dace5dc29d817c |+| 0x2d87a990e14f2d4 |+| 0x2d626d4598f5a08 |+| 0x2d3d30fa50cb718 |+| 0x2d17f4af08d0a04 |+| 0x2cf2b863c1052cc |+| 0x2ccd7c187969170 |+| 0x2ca83fcd31fc5f0 |+| 0x2c830381eabf04c |+| 0x2c5dc736a3b1084 |+| 0x2c388aeb5cd2698 |+| 0x2c134ea01623288 |+| 0x2bee1254cfa3454 |+| 0x2bc8d6098952bfc |+| 0x2ba399be4331980 |+| done
private theorem cost_3_1 : Band 2 25 3 1 :=
  0x3f20e953a63b536 |+| 0x3efbac6717106e5 |+| 0x4b6fb0ac7be3e06 |+| 0x57e3b4f1e0e6b03 |+| 0x6457b9374618ddc |+| 0x70cbbd7cab7a691 |+| 0x7d3fc1c2110b522 |+| 0x89b3c60776cb98f |+| 0x9627ca4cdcbb3d8 |+| 0xa29bce9242da3fd |+| 0xaf0fd2d7a9289fe |+| 0xbb83d71d0fa65db |+| 0xc7f7db627653794 |+| 0xd46bdfa7dd2ff29 |+| 0xe0dfe3ed443bc9a |+| 0xed53e832ab76fe7 |+| 0xf9c7ec7812e1910 |+| 0x1063bf0bd7a7b815 |+| 0x112aff502e244cf6 |+| 0x11f23f9484a3d7b3 |+| 0x12b97fd8db26584c |+| 0x1380c01d31abcec1 |+| 0x1448006188343b12 |+| done
private theorem cost_4_0 : Band 4 23 4 0 :=
  0x2dd94462d9bc1a8 |+| 0x2db412541fefeb6 |+| 0x2d8ee04566531a0 |+| 0x2d69ae36ace5a66 |+| 0x2d447c27f3a7908 |+| 0x2d1f4a193a98d86 |+| 0x2cfa180a81b97e0 |+| 0x2cd4e5fbc909816 |+| 0x2cafb3ed1088e28 |+| 0x2c8a81de5837a16 |+| 0x2c654fcfa015be0 |+| 0x2c401dc0e823386 |+| 0x2c1aebb23060108 |+| 0x2bf5b9a378cc466 |+| 0x2bd08794c167da0 |+| 0x2bab55860a32cb6 |+| 0x2b862377532d1a8 |+| 0x2b60f1689c56c76 |+| 0x2b3bbf59e5afd20 |+| done
private theorem cost_4_1 : Band 3 23 4 1 :=
  0x56d9b430e1242a7 |+| 0x56b480df9db3786 |+| 0x6d3cbfe230d0169 |+| 0x83c4fee4c41c128 |+| 0x9a4d3de757976c3 |+| 0xb0d57ce9eb4223a |+| 0xc75dbbec7f1c38d |+| 0xdde5faef1325abc |+| 0xf46e39f1a75e7c7 |+| 0x10af678f43bc6aae |+| 0x1217eb7f6d05e371 |+| 0x13806f6f96525210 |+| 0x14e8f35fbfa1b68b |+| 0x1651774fe8f410e2 |+| 0x17b9fb4012496115 |+| 0x19227f303ba1a724 |+| 0x1a8b032064fce30f |+| 0x1bf387108e5b14d6 |+| 0x1d5c0b00b7bc3c79 |+| 0x1ec48ef0e12059f8 |+| done
private theorem cost_4_2 : Band 2 23 4 2 :=
  0x69cdf30bd2cb9fc |+| 0x69a8c0d4c60b473 |+| 0x69838e9db9629d8 |+| 0x8a70a0789d88279 |+| 0xab5db253829a866 |+| 0xcc4ac42e6899b9f |+| 0xed37d6094f85c24 |+| 0x10e24e7e4375e9f5 |+| 0x12f11f9bf2024512 |+| 0x14fff0b9a09d6d7b |+| 0x170ec1d74f476330 |+| 0x191d92f4fe002631 |+| 0x1b2c6412acc7b67e |+| 0x1d3b35305b9e1417 |+| 0x1f4a064e0a833efc |+| 0x2158d76bb977372d |+| 0x2367a8896879fcaa |+| 0x257679a7178b8f73 |+| 0x27854ac4c6abef88 |+| 0x29941be275db1ce9 |+| 0x2ba2ed0025191796 |+| done
private theorem cost_5_0 : Band 5 20 5 0 :=
  0x2cead1dd3d2d928 |+| 0x2cc5aa0b1369af0 |+| 0x2ca08238e9d5294 |+| 0x2c7b5a66c070014 |+| 0x2c563294973a370 |+| 0x2c310ac26e33ca8 |+| 0x2c0be2f0455cbbc |+| 0x2be6bb1e1cb50ac |+| 0x2bc1934bf43cb78 |+| 0x2b9c6b79cbf3c20 |+| 0x2b7743a7a3da2a4 |+| 0x2b521bd57beff04 |+| 0x2b2cf4035435140 |+| 0x2b07cc312ca9958 |+| 0x2ae2a45f054d74c |+| done
private theorem cost_5_1 : Band 4 20 5 1 :=
  0x78a76e1d7283292 |+| 0x7882434d4404a1b |+| 0x991ebbf2cea263a |+| 0xb9bb3498596f835 |+| 0xda57ad3de46c00c |+| 0xfaf425e36f97dbf |+| 0x11b909e88faf314e |+| 0x13c2d172e867dab9 |+| 0x15cc98fd41237a00 |+| 0x17d6608799e20f23 |+| 0x19e02811f2a39a22 |+| 0x1be9ef9c4b681afd |+| 0x1df3b726a42f91b4 |+| 0x1ffd7eb0fcf9fe47 |+| 0x2207463b55c760b6 |+| 0x24110dc5ae97b901 |+| done
private theorem cost_5_2 : Band 3 20 5 2 :=
  0xb34b3dfb143ac99 |+| 0xb32614451c6c9ba |+| 0xb300ea8f24b61c9 |+| 0xeccfdc9e93f999e |+| 0x1269eceae0429ebf |+| 0x1606dc0bd754712c |+| 0x19a3cb2cce7510e5 |+| 0x1d40ba4dc5a47dea |+| 0x20dda96ebce2b83b |+| 0x247a988fb42fbfd8 |+| 0x281787b0ab8b94c1 |+| 0x2bb476d1a2f636f6 |+| 0x2f5165f29a6fa677 |+| 0x32ee551391f7e344 |+| 0x368b4434898eed5d |+| 0x3a2833558134c4c2 |+| 0x3dc5227678e96973 |+| done
private theorem cost_6_0 : Band 6 15 6 0 :=
  0x2c12d6b65614412 |+| 0x2bedb920bc58a94 |+| 0x2bc89b8b22cc6f2 |+| 0x2ba37df5896f92c |+| 0x2b7e605ff042142 |+| 0x2b5942ca5743f34 |+| 0x2b342534be75302 |+| 0x2b0f079f25d5cac |+| 0x2ae9ea098d65c32 |+| done
private theorem cost_6_1 : Band 5 15 6 1 :=
  0xa48901c45d6872f |+| 0xa463e08f7aa41e8 |+| 0xcf1493f2338b0c9 |+| 0xf9c54754eca1586 |+| 0x12475fab7a5e701f |+| 0x14f26ae1a5f5c094 |+| 0x179d7617d19006e5 |+| 0x1a48814dfd2d4312 |+| 0x1cf38c8428cd751b |+| 0x1f9e97ba54709d00 |+| done
private theorem cost_6_2 : Band 4 15 6 2 :=
  0x1169bb4de0d8a158 |+| 0x1167694c361761a9 |+| 0x1165174a8b579ce8 |+| 0x16952e994ffc48c7 |+| 0x1bc545e814afc1f2 |+| 0x20f55d36d9720869 |+| 0x262574859e431c2c |+| 0x2b558bd46322fd3b |+| 0x3085a3232811ab96 |+| 0x35b5ba71ed0f273d |+| 0x3ae5d1c0b21b7030 |+| done
private theorem cost_6_3 : Band 3 15 6 3 :=
  0x133f4db5b2be2a3e |+| 0x133cfbc5ab67f027 |+| 0x133aa9d5a41330fe |+| 0x133857e59cbfecc3 |+| 0x190ebd3fa4858a7a |+| 0x1ee52299ac71a45d |+| 0x24bb87f3b4843a6c |+| 0x2a91ed4dbcbd4ca7 |+| 0x306852a7c51cdb0e |+| 0x363eb801cda2e5a1 |+| 0x3c151d5bd64f6c60 |+| 0x41eb82b5df226f4b |+| done
private theorem cost_7_0 : Band 7 7 7 0 :=
  done
private theorem cost_7_1 : Band 6 7 7 1 :=
  0xda689aee9b08bd0 |+| done
private theorem cost_7_2 : Band 5 7 7 2 :=
  0x1931f62f00a0d9d9 |+| 0x192fa4b5672ebcd4 |+| done
private theorem cost_7_3 : Band 4 7 7 3 :=
  0x1e6f5d992d3f8e6f |+| 0x1e6d0c3137387702 |+| 0x1e6abac94132da83 |+| done
private theorem total_le {b j c : ℕ} (hj : j ≤ 7) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 4750033949636587339 := by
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
