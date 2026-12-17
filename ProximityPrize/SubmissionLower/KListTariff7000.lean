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
    (hv : 48253 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

private theorem cutoff_0 : (gap A + 2) * Gq ⟨40, 0, 0⟩ < donorMargin := by
  refine excluded (n := 156) (v := 333464899586) (cofactor_zero 40) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨39, 1, 0⟩ < donorMargin := by
  refine excluded (n := 160) (v := 330176037958) (cofactor_index 39 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨38, 2, 0⟩ < donorMargin := by
  refine excluded (n := 164) (v := 326017385381) (cofactor_index 38 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨36, 3, 0⟩ < donorMargin := by
  refine excluded (n := 173) (v := 328726339879) (cofactor_index 36 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨34, 4, 0⟩ < donorMargin := by
  refine excluded (n := 183) (v := 329825464898) (cofactor_index 34 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨32, 5, 0⟩ < donorMargin := by
  refine excluded (n := 195) (v := 328739346491) (cofactor_index 32 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨29, 6, 0⟩ < donorMargin := by
  refine excluded (n := 215) (v := 331870207074) (cofactor_index 29 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨26, 7, 0⟩ < donorMargin := by
  refine excluded (n := 240) (v := 329443415340) (cofactor_index 26 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨21, 8, 0⟩ < donorMargin := by
  refine excluded (n := 244) (v := 329804885060) (cofactor_index 21 8 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_9 : (gap A + 2) * Gq ⟨13, 9, 0⟩ < donorMargin := by
  refine excluded (n := 217) (v := 333290887040) (cofactor_index 13 9 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_10 : (gap A + 2) * Gq ⟨5, 10, 0⟩ < donorMargin := by
  refine excluded (n := 195) (v := 328805226750) (cofactor_index 5 10 (by decide)) ?_ (by decide)
  decide +kernel

private def cutoff : ℕ → ℕ
  | 0 => 40
  | 1 => 39
  | 2 => 38
  | 3 => 36
  | 4 => 34
  | 5 => 32
  | 6 => 29
  | 7 => 26
  | 8 => 21
  | _ => 13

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
    chartCaps = ⟨41941921, 12713647, 5635947⟩ := by
  have ha : a₀ small = 41941921 := rfl
  have hd : D small = 12713647 := rfl
  have he : e small = 5635947 := by
    have hx : t * (small.C - 1) + k - 2 = 5635947 := rfl
    have hy : D small / 2 = 6356823 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 300065015077693723 := by decide +kernel

private def fee (r n : ℕ) := 82822 * r + 48251 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨41941921, 12713647, 5635947⟩) (componentCap a) + 300065015077693723

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82822 := rfl
  have hgap : gap A = 48251 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 13827920765817012728

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 13827920765817012728)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 40 0 0 :=
  0xa0369d4d7c46f68|+|0x9ffa83b3c3c97e7|+|0x9fbe6a1a0b6395c|+|0x9f82519b674c9ce|+|0x9f46391cc364c2c|+|0x9f0a209e1fac076|+|0x9ece081f7c226ac|+|0x9e91efa0d8c7ece|+|0x9e55d722359c8dc|+|0x9e19bea392a04d6|+|0x9ddda624efd32bc|+|0x9da18da64d3528e|+|0x9d657527aac644c|+|0x9d295ca908867f6|+|0x9ced442a6675d8c|+|0x9cb12babc49450e|+|0x9c75132d22e1e7c|+|0x9c38faae815e9d6|+|0x9bfce22fe00a71c|+|0x9bc0c9b13ee564e|+|0x9b84b1329def76c|+|0x9b4898b3fd28a76|+|0x9b0c80355c90f6c|+|0x9ad067b6bc2864e|+|0x9a944f381beef1c|+|0x9a5836b97be49d6|+|0x9a1c1e3adc0967c|+|0x99e005bc3c5d50e|+|0x99a3ed3d9ce058c|+|0x9967d4befd927f6|+|0x992bbc405e73c4c|+|0x98efa3c1bf8428e|+|0x98b38b4320c3abc|+|0x987772c482324d6|+|0x983b5a45e3d00dc|+|0x97ff41c7459cece|+|0x97c32948a798eac|+|0x978710ca09c4076|+|0x974af84b6c1e42c|+|0x970edfcccea79ce|+|done
private theorem cost_1_0 : Band 1 39 1 0 :=
  0x9ee169df0acd025|+|0x9ea55ddb1b5d79e|+|0x9e6952f2403ce14|+|0x9e2d4809654b676|+|0x9df13d208a890c4|+|0x9db53237aff5cfe|+|0x9d79274ed591b24|+|0x9d3d1c65fb5cb36|+|0x9d01117d2156d34|+|0x9cc50694478011e|+|0x9c88fbab6dd86f4|+|0x9c4cf0c2945feb6|+|0x9c10e5d9bb16864|+|0x9bd4daf0e1fc3fe|+|0x9b98d0080911184|+|0x9b5cc51f30550f6|+|0x9b20ba3657c8254|+|0x9ae4af4d7f6a59e|+|0x9aa8a464a73bad4|+|0x9a6c997bcf3c1f6|+|0x9a308e92f76bb04|+|0x99f483aa1fca5fe|+|0x99b878c148582e4|+|0x997c6dd871151b6|+|0x994062ef9a01274|+|0x99045806c31c51e|+|0x98c84d1dec669b4|+|0x988c423515e0036|+|0x9850374c3f888a4|+|0x98142c6369602fe|+|0x97d8217a9366f44|+|0x979c1691bd9cd76|+|0x97600ba8e801d94|+|0x972400c01295f9e|+|0x96e7f5d73d59394|+|0x96abeaee684b976|+|0x966fe005936d144|+|0x9633d51cbebdafe|+|done
private theorem cost_2_0 : Band 2 38 2 0 :=
  0x9d8aade4d649ade|+|0x9d4eb24e994adee|+|0x9d12b6b85c7b2ea|+|0x9cd6bb221fda9d2|+|0x9c9abf8be3692a6|+|0x9c5ec3f5a726d66|+|0x9c22c85f6b13a12|+|0x9be6ccc92f2f8aa|+|0x9baad132f37a92e|+|0x9b6ed59cb7f4b9e|+|0x9b32da067c9dffa|+|0x9af6de704176642|+|0x9abae2da067de76|+|0x9a7ee743cbb4896|+|0x9a42ebad911a4a2|+|0x9a06f01756af29a|+|0x99caf4811c7327e|+|0x998ef8eae26644e|+|0x9952fd54a88880a|+|0x991701be6ed9db2|+|0x98db0628355a546|+|0x989f0a91fc09ec6|+|0x98630efbc2e8a32|+|0x9827136589f678a|+|0x97eb17cf51336ce|+|0x97af1c39189f7fe|+|0x977320a2e03ab1a|+|0x9737250ca805022|+|0x96fb29766ffe716|+|0x96bf2de03826ff6|+|0x9683324a007eac2|+|0x964736b3c90577a|+|0x960b3b1d91bb61e|+|0x95cf3f875aa06ae|+|0x959343f123b492a|+|0x9557485aecf7d92|+|done
private theorem cost_2_1 : Band 1 38 2 1 :=
  0x9fd8dd8e1ef2c87|+|0x9f9ce299a2d0730|+|0xa238d03f80beff9|+|0xa4d4bde55edcaae|+|0xa770ab8b3d2974f|+|0xaa0c99311ba55dc|+|0xaca886d6fa50655|+|0xaf44747cd92a8ba|+|0xb1e06222b833d0b|+|0xb47c4fc8976c348|+|0xb7183d6e76d3b71|+|0xb9b42b14566a586|+|0xbc5018ba3630187|+|0xbeec06601624f74|+|0xc187f405f648f4d|+|0xc423e1abd69c112|+|0xc6bfcf51b71e4c3|+|0xc95bbcf797cfa60|+|0xcbf7aa9d78b01e9|+|0xce93984359bfb5e|+|0xd12f85e93afe6bf|+|0xd3cb738f1c6c40c|+|0xd6676134fe09345|+|0xd9034edadfd546a|+|0xdb9f3c80c1d077b|+|0xde3b2a26a3fac78|+|0xe0d717cc8654361|+|0xe373057268dcc36|+|0xe60ef3184b946f7|+|0xe8aae0be2e7b3a4|+|0xeb46ce64119123d|+|0xede2bc09f4d62c2|+|0xf07ea9afd84a533|+|0xf31a9755bbed990|+|0xf5b684fb9fbffd9|+|0xf85272a183c180e|+|0xfaee604767f222f|+|done
private theorem cost_3_0 : Band 3 36 3 0 :=
  0x9c35c2a72ec8b48|+|0x9bf9d5487d2530c|+|0x9bbde7e9cbb0cbc|+|0x9b81fa8b1a6b858|+|0x9b460d2c69555e0|+|0x9b0a1fcdb86e554|+|0x9ace326f07b66b4|+|0x9a924510572da00|+|0x9a5657b1a6d3f38|+|0x9a1a6a52f6a965c|+|0x99de7cf446adf6c|+|0x99a28f9596e1a68|+|0x9966a236e744750|+|0x992ab4d837d6624|+|0x98eec77988976e4|+|0x98b2da1ad987990|+|0x9876ecbc2aa6e28|+|0x983aff5d7bf54ac|+|0x97ff11fecd72d1c|+|0x97c324a01f1f778|+|0x9787374170fb3c0|+|0x974b49e2c3061f4|+|0x970f5c841540214|+|0x96d36f2567a9420|+|0x969781c6ba41818|+|0x965b94680d08dfc|+|0x961fa7095fff5cc|+|0x95e3b9aab324f88|+|0x95a7cc4c0679b30|+|0x956bdeed59fd8c4|+|0x952ff18eadb0844|+|0x94f4043001929b0|+|0x94b816d155a3d08|+|done
private theorem cost_3_1 : Band 2 36 3 1 :=
  0xacbb88b3d474552|+|0xac7f9b55215fef5|+|0xb8e6c70d30dbd7a|+|0xc54df2c54086deb|+|0xd1b51e7d5061048|+|0xde1c4a35606a491|+|0xea8375ed70a2ac6|+|0xf6eaa1a5810a2e7|+|0x10351cd5d91a0cf4|+|0x10fb8f915a2668ed|+|0x11c2024cdb35b6d2|+|0x128875085c47f6a3|+|0x134ee7c3dd5d2860|+|0x14155a7f5e754c09|+|0x14dbcd3adf90619e|+|0x15a23ff660ae691f|+|0x1668b2b1e1cf628c|+|0x172f256d62f34de5|+|0x17f59828e41a2b2a|+|0x18bc0ae46543fa5b|+|0x19827d9fe670bb78|+|0x1a48f05b67a06e81|+|0x1b0f6316e8d31376|+|0x1bd5d5d26a08aa57|+|0x1c9c488deb413324|+|0x1d62bb496c7caddd|+|0x1e292e04edbb1a82|+|0x1eefa0c06efc7913|+|0x1fb6137bf040c990|+|0x207c863771880bf9|+|0x2142f8f2f2d2404e|+|0x22096bae741f668f|+|0x22cfde69f56f7ebc|+|0x2396512576c288d5|+|done
private theorem cost_4_0 : Band 4 34 4 0 :=
  0x9adfa702ecd07f0|+|0x9aa3c9989bb3afe|+|0x9a67ec2e4ac5ff8|+|0x9a2c0ec3fa076de|+|0x99f03159a977fb0|+|0x99b453ef5917a6e|+|0x9978768508e6718|+|0x993c991ab8e45ae|+|0x9900bbb06911630|+|0x98c4de46196d89e|+|0x988900dbc9f8cf8|+|0x984d23717ab333e|+|0x981146072b9cb70|+|0x97d5689cdcb558e|+|0x97998b328dfd198|+|0x975dadc83f73f8e|+|0x9721d05df119f70|+|0x96e5f2f3a2ef13e|+|0x96aa158954f34f8|+|0x966e381f0726a9e|+|0x96325ab4b989230|+|0x95f67d4a6c1abae|+|0x95ba9fe01edb718|+|0x957ec275d1cb46e|+|0x9542e50b84ea3b0|+|0x950707a138384de|+|0x94cb2a36ebb57f8|+|0x948f4ccc9f61cfe|+|0x94536f62533d3f0|+|0x941791f80747cce|+|done
private theorem cost_4_1 : Band 3 34 4 1 :=
  0xc4099ce4e7af73b|+|0xc3cdbed8d2d466e|+|0xda510aed452ad75|+|0xf0d45701b7b0668|+|0x10757a3162a65147|+|0x11ddaef2a9d48e12|+|0x1345e3b3f105bcc9|+|0x14ae18753839dd6c|+|0x16164d367f70effb|+|0x177e81f7c6aaf476|+|0x18e6b6b90de7eadd|+|0x1a4eeb7a5527d330|+|0x1bb7203b9c6aad6f|+|0x1d1f54fce3b0799a|+|0x1e8789be2af937b1|+|0x1fefbe7f7244e7b4|+|0x2157f340b99389a3|+|0x22c0280200e51d7e|+|0x24285cc34839a345|+|0x259091848f911af8|+|0x26f8c645d6eb8497|+|0x2860fb071e48e022|+|0x29c92fc865a92d99|+|0x2b316489ad0c6cfc|+|0x2c99994af4729e4b|+|0x2e01ce0c3bdbc186|+|0x2f6a02cd8347d6ad|+|0x30d2378ecab6ddc0|+|0x323a6c501228d6bf|+|0x33a2a111599dc1aa|+|0x350ad5d2a1159e81|+|done
private theorem cost_4_2 : Band 2 34 4 2 :=
  0xd71626c0c3e4b74|+|0xd6da4a71841d847|+|0xd69e6e22446de10|+|0xf78eac980e43915|+|0x1187eeb0dd904db6|+|0x1396f2983a4b1bf3|+|0x15a5f67f9714a3cc|+|0x17b4fa66f3ece541|+|0x19c3fe4e50d3e052|+|0x1bd30235adc994ff|+|0x1de2061d0ace0348|+|0x1ff10a0467e12b2d|+|0x22000debc5030cae|+|0x240f11d32233a7cb|+|0x261e15ba7f72fc84|+|0x282d19a1dcc10ad9|+|0x2a3c1d893a1dd2ca|+|0x2c4b217097895457|+|0x2e5a2557f5038f80|+|0x3069293f528c8445|+|0x32782d26b02432a6|+|0x3487310e0dca9aa3|+|0x369634f56b7fbc3c|+|0x38a538dcc9439771|+|0x3ab43cc427162c42|+|0x3cc340ab84f77aaf|+|0x3ed24492e2e782b8|+|0x40e1487a40e6445d|+|0x42f04c619ef3bf9e|+|0x44ff5048fd0ff47b|+|0x470e54305b3ae2f4|+|0x491d5817b9748b09|+|done
private theorem cost_5_0 : Band 5 32 5 0 :=
  0x998b03f60f28806|+|0x994f34c34966fc8|+|0x9913659083d4976|+|0x98d7965dbe71510|+|0x989bc72af93d296|+|0x985ff7f83438208|+|0x982428c56f62366|+|0x97e85992aabb6b0|+|0x97ac8a5fe643be6|+|0x9770bb2d21fb308|+|0x9734ebfa5de1c16|+|0x96f91cc799f7710|+|0x96bd4d94d63c3f6|+|0x96817e6212b02c8|+|0x9645af2f4f53386|+|0x9609dffc8c25630|+|0x95ce10c9c926ac6|+|0x959241970657148|+|0x9556726443b69b6|+|0x951aa3318145410|+|0x94ded3febf03056|+|0x94a304cbfcefe88|+|0x946735993b0bea6|+|0x942b666679570b0|+|0x93ef9733b7d14a6|+|0x93b3c800f67aa88|+|0x9377f8ce3553256|+|done
private theorem cost_5_1 : Band 4 32 5 1 :=
  0xe5759198c7d3652|+|0xe539c1227c0647f|+|0x105d92bd67c0bd72|+|0x12678968a7c40851|+|0x14718013e7ca451c|+|0x167b76bf27d373d3|+|0x18856d6a67df9476|+|0x1a8f6415a7eea705|+|0x1c995ac0e800ab80|+|0x1ea3516c2815a1e7|+|0x20ad4817682d8a3a|+|0x22b73ec2a8486479|+|0x24c1356de86630a4|+|0x26cb2c192886eebb|+|0x28d522c468aa9ebe|+|0x2adf196fa8d140ad|+|0x2ce9101ae8fad488|+|0x2ef306c629275a4f|+|0x30fcfd716956d202|+|0x3306f41ca9893ba1|+|0x3510eac7e9be972c|+|0x371ae17329f6e4a3|+|0x3924d81e6a322406|+|0x3b2ecec9aa705555|+|0x3d38c574eab17890|+|0x3f42bc202af58db7|+|0x414cb2cb6b3c94ca|+|0x4356a976ab868dc9|+|done
private theorem cost_5_2 : Band 3 32 5 2 :=
  0x12050b840a31c495|+|0x12014e9872c63062|+|0x11fd91acdb5c1525|+|0x159beaf4ff600b7e|+|0x193a443d2372bb73|+|0x1cd89d8547942504|+|0x2076f6cd6bc44831|+|0x24155015900324fa|+|0x27b3a95db450bb5f|+|0x2b5202a5d8ad0b60|+|0x2ef05bedfd1814fd|+|0x328eb5362191d836|+|0x362d0e7e461a550b|+|0x39cb67c66ab18b7c|+|0x3d69c10e8f577b89|+|0x41081a56b40c2532|+|0x44a6739ed8cf8877|+|0x4844cce6fda1a558|+|0x4be3262f22827bd5|+|0x4f817f7747720bee|+|0x531fd8bf6c7055a3|+|0x56be3207917d58f4|+|0x5a5c8b4fb69915e1|+|0x5dfae497dbc38c6a|+|0x61993de000fcbc8f|+|0x653797282644a650|+|0x68d5f0704b9b49ad|+|0x6c7449b87100a6a6|+|0x7012a3009674bd3b|+|done
private theorem cost_6_0 : Band 6 29 6 0 :=
  0x98358805fd4e0e2|+|0x97f9c8c798133ee|+|0x97be098933078e6|+|0x97824a4ace2afca|+|0x97468b0c697d89a|+|0x970acbce04ff356|+|0x96cf0c8fa0afffe|+|0x96934d513c8fe92|+|0x96578e12d89ef12|+|0x961bced474dd17e|+|0x95e00f96114a5d6|+|0x95a45057ade6c1a|+|0x956891194ab244a|+|0x952cd1dae7ace66|+|0x94f1129c84d6a6e|+|0x94b5535e222f862|+|0x9479941fbfb7842|+|0x943dd4e15d6ea0e|+|0x940215a2fb54dc6|+|0x93c65664996a36a|+|0x938a972637aeafa|+|0x934ed7e7d622476|+|0x931318a974c4fde|+|done
private theorem cost_6_1 : Band 5 29 6 1 :=
  0x110fc664e0fd3edf|+|0x110c0a52a624029c|+|0x13b7c303ac520411|+|0x16637bb4b282f772|+|0x190f3465b8b6dcbf|+|0x1bbaed16beedb3f8|+|0x1e66a5c7c5277d1d|+|0x21125e78cb64382e|+|0x23be1729d1a3e52b|+|0x2669cfdad7e68414|+|0x2915888bde2c14e9|+|0x2bc1413ce47497aa|+|0x2e6cf9edeac00c57|+|0x3118b29ef10e72f0|+|0x33c46b4ff75fcb75|+|0x36702400fdb415e6|+|0x391bdcb2040b5243|+|0x3bc795630a65808c|+|0x3e734e1410c2a0c1|+|0x411f06c51722b2e2|+|0x43cabf761d85b6ef|+|0x4676782723ebace8|+|0x492230d82a5494cd|+|0x4bcde98930c06e9e|+|done
private theorem cost_6_2 : Band 4 29 6 2 :=
  0x18371ab53810b89c|+|0x18335ebeca88b9f9|+|0x182fa2c85d02344c|+|0x1d625f95eb8198bf|+|0x22951c637a0fb6ce|+|0x27c7d93108ac8e79|+|0x2cfa95fe97581fc0|+|0x322d52cc26126aa3|+|0x37600f99b4db6f22|+|0x3c92cc6743b32d3d|+|0x41c58934d299a4f4|+|0x46f84602618ed647|+|0x4c2b02cff092c136|+|0x515dbf9d7fa565c1|+|0x56907c6b0ec6c3e8|+|0x5bc339389df6dbab|+|0x60f5f6062d35ad0a|+|0x6628b2d3bc833805|+|0x6b5b6fa14bdf7c9c|+|0x708e2c6edb4a7acf|+|0x75c0e93c6ac4329e|+|0x7af3a609fa4ca409|+|0x802662d789e3cf10|+|0x85591fa51989b3b3|+|0x8a8bdc72a93e51f2|+|done
private theorem cost_6_3 : Band 3 29 6 3 :=
  0x1a0eb30696a55262|+|0x1a0af72bf66e915f|+|0x1a073b5156394952|+|0x1a037f76b6057a3b|+|0x1fdd0c48c54c00ae|+|0x25b6991ad4b8d01d|+|0x2b9025ece44be888|+|0x3169b2bef40549ef|+|0x37433f9103e4f452|+|0x3d1ccc6313eae7b1|+|0x42f659352417240c|+|0x48cfe6073469a963|+|0x4ea972d944e277b6|+|0x5482ffab55818f05|+|0x5a5c8c7d6646ef50|+|0x6036194f77329897|+|0x660fa62188448ada|+|0x6be932f3997cc619|+|0x71c2bfc5aadb4a54|+|0x779c4c97bc60178b|+|0x7d75d969ce0b2dbe|+|0x834f663bdfdc8ced|+|0x8928f30df1d43518|+|0x8f027fe003f2263f|+|0x94dc0cb216366062|+|0x9ab5998428a0e381|+|done
private theorem cost_7_0 : Band 7 26 7 0 :=
  0x96bd6b57482a9ec|+|0x9681bc0d4376842|+|0x96460cc33ef1884|+|0x960a5d793a9bab2|+|0x95ceae2f3674ecc|+|0x9592fee5327d4d2|+|0x95574f9b2eb4cc4|+|0x951ba0512b1b6a2|+|0x94dff10727b126c|+|0x94a441bd2476022|+|0x946892732169fc4|+|0x942ce3291e8d152|+|0x93f133df1bdf4cc|+|0x93b584951960a32|+|0x9379d54b1711184|+|0x933e260114f0ac2|+|0x930276b712ff5ec|+|0x92c6c76d113d302|+|0x928b18230faa204|+|done
private theorem cost_7_1 : Band 6 26 7 1 :=
  0x146a0c402be78812|+|0x146651074d9f2ac9|+|0x17b3cba24ca81e2a|+|0x1b01463d4bb40377|+|0x1e4ec0d84ac2dab0|+|0x219c3b7349d4a3d5|+|0x24e9b60e48e95ee6|+|0x283730a948010be3|+|0x2b84ab44471baacc|+|0x2ed225df46393ba1|+|0x321fa07a4559be62|+|0x356d1b15447d330f|+|0x38ba95b043a399a8|+|0x3c08104b42ccf22d|+|0x3f558ae641f93c9e|+|0x42a30581412878fb|+|0x45f0801c405aa744|+|0x493dfab73f8fc779|+|0x4c8b75523ec7d99a|+|0x4fd8efed3e02dda7|+|done
private theorem cost_7_2 : Band 5 26 7 2 :=
  0x1ffda96e370bff69|+|0x1ff9ee512614dfc0|+|0x1ff63334151f390d|+|0x26bd536b40c75504|+|0x2d8473a26c7e2a97|+|0x344b93d99843b9c6|+|0x3b12b410c4180291|+|0x41d9d447effb04f8|+|0x48a0f47f1becc0fb|+|0x4f6814b647ed369a|+|0x562f34ed73fc65d5|+|0x5cf65524a01a4eac|+|0x63bd755bcc46f11f|+|0x6a849592f8824d2e|+|0x714bb5ca24cc62d9|+|0x7812d60151253220|+|0x7ed9f6387d8cbb03|+|0x85a1166faa02fd82|+|0x8c6836a6d687f99d|+|0x932f56de031baf54|+|0x99f677152fbe1ea7|+|done
private theorem cost_7_3 : Band 4 26 7 3 :=
  0x253fc08d6dba0bf7|+|0x253c058c2a1429ee|+|0x25384a8ae66fc0db|+|0x25348f89a2ccd0be|+|0x2d90138cfeee65ed|+|0x35eb97905b364418|+|0x3e471b93b7a46b3f|+|0x46a29f971438db62|+|0x4efe239a70f39481|+|0x5759a79dcdd4969c|+|0x5fb52ba12adbe1b3|+|0x6810afa4880975c6|+|0x706c33a7e55d52d5|+|0x78c7b7ab42d778e0|+|0x81233baea077e7e7|+|0x897ebfb1fe3e9fea|+|0x91da43b55c2ba0e9|+|0x9a35c7b8ba3eeae4|+|0xa2914bbc18787ddb|+|0xaaeccfbf76d859ce|+|0xb34853c2d55e7ebd|+|0xbba3d7c6340aeca8|+|done
private theorem cost_8_0 : Band 8 21 8 0 :=
  0x956865168876f4e|+|0x952cc5c0e4498ee|+|0x94f1266b404b47a|+|0x94b587159c7c1f2|+|0x9479e7bff8dc156|+|0x943e486a556b2a6|+|0x9402a914b2295e2|+|0x93c709bf0f16b0a|+|0x938b6a696c3321e|+|0x934fcb13c97eb1e|+|0x93142bbe26f960a|+|0x92d88c6884a32e2|+|0x929ced12e27c1a6|+|done
private theorem cost_8_1 : Band 7 21 8 1 :=
  0x18660593c3b3e743|+|0x18624b500f4f1f8a|+|0x1c5187f0d485bb6d|+|0x2040c49199bf493c|+|0x243001325efbc8f7|+|0x281f3dd3243b3a9e|+|0x2c0e7a73e97d9e31|+|0x2ffdb714aec2f3b0|+|0x33ecf3b5740b3b1b|+|0x37dc305639567472|+|0x3bcb6cf6fea49fb5|+|0x3fbaa997c3f5bce4|+|0x43a9e6388949cbff|+|0x479922d94ea0cd06|+|done
private theorem cost_8_2 : Band 6 21 8 2 :=
  0x295887a6f0d2d544|+|0x2954cd7f09bf4b2b|+|0x2951135722ad3a08|+|0x31ac9713b8d0c419|+|0x3a081ad04f0307c6|+|0x42639e8ce544050f|+|0x4abf22497b93bbf4|+|0x531aa60611f22c75|+|0x5b7629c2a85f5692|+|0x63d1ad7f3edb3a4b|+|0x6c2d313bd565d7a0|+|0x7488b4f86bff2e91|+|0x7ce438b502a73f1e|+|0x853fbc71995e0947|+|0x8d9b402e30238d0c|+|done
private theorem cost_8_3 : Band 5 21 8 3 :=
  0x3306e406cff0d00a|+|0x330329fab62e8391|+|0x32ff6fee9c6db00e|+|0x32fbb5e282ae5581|+|0x3dde3f3bcebfcc32|+|0x48c0c8951af78bdf|+|0x53a351ee67559488|+|0x5e85db47b3d9e62d|+|0x696864a1008480ce|+|0x744aedfa4d55646b|+|0x7f2d77539a4c9104|+|0x8a1000ace76a0699|+|0x94f28a0634adc52a|+|0x9fd5135f8217ccb7|+|0xaab79cb8cfa81d40|+|0xb59a26121d5eb6c5|+|done
private theorem cost_8_4 : Band 4 21 8 4 :=
  0x35854ec2de6641e4|+|0x358194d291f5330b|+|0x357ddae245859d28|+|0x357a20f1f917803b|+|0x35766701acaadc44|+|0x40ffc17a8dc2c9d1|+|0x4c891bf36f24576a|+|0x5812766c50cf850f|+|0x639bd0e532c452c0|+|0x6f252b5e1502c07d|+|0x7aae85d6f78ace46|+|0x8637e04fda5c7c1b|+|0x91c13ac8bd77c9fc|+|0x9d4a9541a0dcb7e9|+|0xa8d3efba848b45e2|+|0xb45d4a33688373e7|+|0xbfe6a4ac4cc541f8|+|done
private theorem cost_9_0 : Band 9 13 9 0 :=
  0x93f0be17257a4de|+|0x93b52eb5e1d39c8|+|0x93799f549e5c09e|+|0x933e0ff35b13960|+|done
private theorem cost_9_1 : Band 8 13 9 1 :=
  0x1d0195e1f170f3da|+|0x1cfddc9366efc1b1|+|0x218edb39f2540616|+|0x261fd9e07dbb3c67|+|0x2ab0d887092564a4|+|done
private theorem cost_9_2 : Band 7 13 9 2 :=
  0x3447dfef4551b15d|+|0x344426a0bacf063e|+|0x34406d52304dd415|+|0x3e305478639a15aa|+|0x48203b9e96f510db|+|0x521022c4ca5ec5a8|+|done
private theorem cost_9_3 : Band 6 13 9 3 :=
  0x435528d888b85a4b|+|0x43516fa5cb86eccc|+|0x434db6730e56f843|+|0x4349fd4051287cb0|+|0x50b38bd3bfd71e4d|+|0x5e1d1a672eac08e6|+|0x6b86a8fa9da73c7b|+|done
private theorem cost_9_4 : Band 5 13 9 4 :=
  0x4a2ba8239e2b5479|+|0x4a27ef0cae4b249a|+|0x4a2435f5be6c6db1|+|0x4a207cdece8f2fbe|+|0x4a1cc3c7deb36ac1|+|0x591ab79373418842|+|0x6818ab5f081945cf|+|0x77169f2a9d3aa368|+|done

private theorem total_le {b j c : ℕ} (hj : j ≤ 9) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 13827920765817012728 := by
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
