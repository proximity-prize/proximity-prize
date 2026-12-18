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
    (hv : 48185 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

private theorem cutoff_0 : (gap A + 2) * Gq ⟨45, 0, 0⟩ < donorMargin := by
  refine excluded (n := 138) (v := 296132396532) (cofactor_zero 45) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨43, 1, 0⟩ < donorMargin := by
  refine excluded (n := 145) (v := 300233376399) (cofactor_index 43 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨42, 2, 0⟩ < donorMargin := by
  refine excluded (n := 148) (v := 296900204502) (cofactor_index 42 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨40, 3, 0⟩ < donorMargin := by
  refine excluded (n := 156) (v := 299399675587) (cofactor_index 40 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨38, 4, 0⟩ < donorMargin := by
  refine excluded (n := 164) (v := 300773316989) (cofactor_index 38 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨36, 5, 0⟩ < donorMargin := by
  refine excluded (n := 173) (v := 300648621661) (cofactor_index 36 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨34, 6, 0⟩ < donorMargin := by
  refine excluded (n := 183) (v := 298571979454) (cofactor_index 34 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨31, 7, 0⟩ < donorMargin := by
  refine excluded (n := 201) (v := 299646824625) (cofactor_index 31 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨27, 8, 0⟩ < donorMargin := by
  refine excluded (n := 231) (v := 300924549805) (cofactor_index 27 8 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_9 : (gap A + 2) * Gq ⟨22, 9, 0⟩ < donorMargin := by
  refine excluded (n := 217) (v := 299060079050) (cofactor_index 22 9 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_10 : (gap A + 2) * Gq ⟨14, 10, 0⟩ < donorMargin := by
  refine excluded (n := 195) (v := 301078432200) (cofactor_index 14 10 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_11 : (gap A + 2) * Gq ⟨6, 11, 0⟩ < donorMargin := by
  refine excluded (n := 178) (v := 297411344767) (cofactor_index 6 11 (by decide)) ?_ (by decide)
  decide +kernel

private def cutoff : ℕ → ℕ
  | 0 => 45
  | 1 => 43
  | 2 => 42
  | 3 => 40
  | 4 => 38
  | 5 => 36
  | 6 => 34
  | 7 => 31
  | 8 => 27
  | 9 => 22
  | _ => 14

private theorem reject {a : Jn}
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (dNb hp hB hJ (Nat.zero_le a.C))))

private theorem limits {b j c : ℕ}
    (capacity : 0 < b → donorMargin ≤ (gap A + 2) * Gq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 10 ∧ b < cutoff j := by
  have hj : j ≤ 10 := by
    by_contra! h
    exact reject (a := ⟨b, j, c⟩) capacity (by decide : 0 < 6)
      (show 6 ≤ b by omega) (show 11 ≤ j by omega) cutoff_11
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
  have hp : 0 < cutoff j := by interval_cases j <;> decide
  exact ⟨hj, Nat.lt_of_not_ge fun hb => reject (a := ⟨b, j, c⟩) capacity hp hb le_rfl hc⟩

def lowFee (s : Source) : ℕ := errors A * R₁ s + gap A * H s ^ 2
def regularFee (s : Source) : ℕ := errors A * (2 * R₂ s) + gap A * s.B
def commonFee (a : Jn) : ℕ :=
  lowFee (tariffShape a) + if a.C = 0 then 0 else regularFee (tariffShape a)

def offCommonFee (a : Jn) : ℕ :=
  errors A * properDegree a + gap A * componentCap a

private theorem exact_chart :
    chartCaps = ⟨47708935, 14548606, 6422358⟩ := by
  have ha : a₀ small = 47708935 := rfl
  have hd : D small = 14548606 := rfl
  have he : e small = 6422358 := by
    have hx : t * (small.C - 1) + k - 2 = 6422358 := rfl
    have hy : D small / 2 = 7274303 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 507534122478186402 := by decide +kernel

private def fee (r n : ℕ) := 82890 * r + 48183 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨47708935, 14548606, 6422358⟩) (componentCap a) + 507534122478186402

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82890 := rfl
  have hgap : gap A = 48183 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 19154602165041185703

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 19154602165041185703)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 45 0 0 :=
  0xea69f31b457d631 |+| 0xea24e24901c61aa |+| 0xe9dfd176be26591 |+| 0xe99ac1bfca55259 |+| 0xe955b208d6b2ffd |+| 0xe910a251e33fe7d |+| 0xe8cb929aeffbdd9 |+| 0xe88682e3fce6e11 |+| 0xe841732d0a00f25 |+| 0xe7fc6376174a115 |+| 0xe7b753bf24c23e1 |+| 0xe77244083269789 |+| 0xe72d3451403fc0d |+| 0xe6e8249a4e4516d |+| 0xe6a314e35c797a9 |+| 0xe65e052c6adcec1 |+| 0xe618f575796f6b5 |+| 0xe5d3e5be8830f85 |+| 0xe58ed6079721931 |+| 0xe549c650a6413b9 |+| 0xe504b699b58ff1d |+| 0xe4bfa6e2c50db5d |+| 0xe47a972bd4ba879 |+| 0xe4358774e496671 |+| 0xe3f077bdf4a1545 |+| 0xe3ab680704db4f5 |+| 0xe36658501544581 |+| 0xe321489925dc6e9 |+| 0xe2dc38e236a392d |+| 0xe297292b4799c4d |+| 0xe252197458bf049 |+| 0xe20d09bd6a13521 |+| 0xe1c7fa067b96ad5 |+| 0xe182ea4f8d49165 |+| 0xe13dda989f2a8d1 |+| 0xe0f8cae1b13b119 |+| 0xe0b3bb2ac37aa3d |+| 0xe06eab73d5e943d |+| 0xe0299bbce886f19 |+| 0xdfe48c05fb53ad1 |+| 0xdf9f7c4f0e4f765 |+| 0xdf5a6c98217a4d5 |+| 0xdf155ce134d4321 |+| 0xded04d2a485d249 |+| 0xde8b3d735c1524d |+| done
private theorem cost_1_0 : Band 1 43 1 0 :=
  0xe8e3f9298a91606 |+| 0xe89ef7d596911a5 |+| 0xe859f79cf25f625 |+| 0xe814f7644e5cb81 |+| 0xe7cff72baa891b9 |+| 0xe78af6f306e48cd |+| 0xe745f6ba636f0bd |+| 0xe700f681c028989 |+| 0xe6bbf6491d11331 |+| 0xe676f6107a28db5 |+| 0xe631f5d7d76f915 |+| 0xe5ecf59f34e5551 |+| 0xe5a7f566928a269 |+| 0xe562f52df05e05d |+| 0xe51df4f54e60f2d |+| 0xe4d8f4bcac92ed9 |+| 0xe493f4840af3f61 |+| 0xe44ef44b69840c5 |+| 0xe409f412c843305 |+| 0xe3c4f3da2731621 |+| 0xe37ff3a1864ea19 |+| 0xe33af368e59aeed |+| 0xe2f5f330451649d |+| 0xe2b0f2f7a4c0b29 |+| 0xe26bf2bf049a291 |+| 0xe226f28664a2ad5 |+| 0xe1e1f24dc4da3f5 |+| 0xe19cf2152540df1 |+| 0xe157f1dc85d68c9 |+| 0xe112f1a3e69b47d |+| 0xe0cdf16b478f10d |+| 0xe088f132a8b1e79 |+| 0xe043f0fa0a03cc1 |+| 0xdffef0c16b84be5 |+| 0xdfb9f088cd34be5 |+| 0xdf74f0502f13cc1 |+| 0xdf2ff0179121e79 |+| 0xdeeaefdef35f10d |+| 0xdea5efa655cb47d |+| 0xde60ef6db8668c9 |+| 0xde1bef351b30df1 |+| 0xddd6eefc7e2a3f5 |+| done
private theorem cost_2_0 : Band 2 42 2 0 :=
  0xe75bdf5e41e7583 |+| 0xe716f0b211f236f |+| 0xe6d20205e22c237 |+| 0xe68d1359b2951db |+| 0xe64824ad832d25b |+| 0xe603360153f43b7 |+| 0xe5be475524ea5ef |+| 0xe57958a8f60f903 |+| 0xe53469fcc763cf3 |+| 0xe4ef7b5098e71bf |+| 0xe4aa8ca46a99767 |+| 0xe4659df83c7adeb |+| 0xe420af4c0e8b54b |+| 0xe3dbc09fe0cad87 |+| 0xe396d1f3b33969f |+| 0xe351e34785d7093 |+| 0xe30cf49b58a3b63 |+| 0xe2c805ef2b9f70f |+| 0xe2831742feca397 |+| 0xe23e2896d2240fb |+| 0xe1f939eaa5acf3b |+| 0xe1b44b3e7964e57 |+| 0xe16f5c924d4be4f |+| 0xe12a6de62161f23 |+| 0xe0e57f39f5a70d3 |+| 0xe0a0908dca1b35f |+| 0xe05ba1e19ebe6c7 |+| 0xe016b3357390b0b |+| 0xdfd1c489489202b |+| 0xdf8cd5dd1dc2627 |+| 0xdf47e730f321cff |+| 0xdf02f884c8b04b3 |+| 0xdebe09d89e6dd43 |+| 0xde791b2c745a6af |+| 0xde342c804a760f7 |+| 0xddef3dd420c0c1b |+| 0xddaa4f27f73a81b |+| 0xdd65607bcde34f7 |+| 0xdd2071cfa4bb2af |+| 0xdcdb83237bc2143 |+| done
private theorem cost_2_1 : Band 1 42 2 1 :=
  0xe9ace8e6d4a4e6c |+| 0xe967fb2d797e52b |+| 0xebfb8f0d70e8b1a |+| 0xee8f22ed68821e5 |+| 0xf122b6cd604a98c |+| 0xf3b64aad584220f |+| 0xf649de8d5068b6e |+| 0xf8dd726d48be5a9 |+| 0xfb71064d41430c0 |+| 0xfe049a2d39f6cb3 |+| 0x100982e0d32d9982 |+| 0x1032bc1ed2beb72d |+| 0x105bf55cd252c5b4 |+| 0x10852e9ad1e9c517 |+| 0x10ae67d8d183b556 |+| 0x10d7a116d1209671 |+| 0x1100da54d0c06868 |+| 0x112a1392d0632b3b |+| 0x11534cd0d008deea |+| 0x117c860ecfb18375 |+| 0x11a5bf4ccf5d18dc |+| 0x11cef88acf0b9f1f |+| 0x11f831c8cebd163e |+| 0x12216b06ce717e39 |+| 0x124aa444ce28d710 |+| 0x1273dd82cde320c3 |+| 0x129d16c0cda05b52 |+| 0x12c64ffecd6086bd |+| 0x12ef893ccd23a304 |+| 0x1318c27acce9b027 |+| 0x1341fbb8ccb2ae26 |+| 0x136b34f6cc7e9d01 |+| 0x13946e34cc4d7cb8 |+| 0x13bda772cc1f4d4b |+| 0x13e6e0b0cbf40eba |+| 0x141019eecbcbc105 |+| 0x1439532ccba6642c |+| 0x14628c6acb83f82f |+| 0x148bc5a8cb647d0e |+| 0x14b4fee6cb47f2c9 |+| 0x14de3824cb2e5960 |+| done
private theorem cost_3_0 : Band 3 40 3 0 :=
  0xe5d63779c9b2763 |+| 0xe59158edcdc17ff |+| 0xe54c7a61d1ff977 |+| 0xe5079bd5d66cbcb |+| 0xe4c2bd49db08efb |+| 0xe47ddebddfd4307 |+| 0xe4390031e4ce7ef |+| 0xe3f421a5e9f7db3 |+| 0xe3af4319ef50453 |+| 0xe36a648df4d7bcf |+| 0xe3258601fa8e427 |+| 0xe2e0a7760073d5b |+| 0xe29bc8ea068876b |+| 0xe256ea5e0ccc257 |+| 0xe2120bd2133ee1f |+| 0xe1cd2d4619e0ac3 |+| 0xe1884eba20b1843 |+| 0xe143702e27b169f |+| 0xe0fe91a22ee05d7 |+| 0xe0b9b316363e5eb |+| 0xe074d48a3dcb6db |+| 0xe02ff5fe45878a7 |+| 0xdfeb17724d72b4f |+| 0xdfa638e6558ced3 |+| 0xdf615a5a5dd6333 |+| 0xdf1c7bce664e86f |+| 0xded79d426ef5e87 |+| 0xde92beb677cc57b |+| 0xde4de02a80d1d4b |+| 0xde09019e8a065f7 |+| 0xddc423129369f7f |+| 0xdd7f44869cfc9e3 |+| 0xdd3a65faa6be523 |+| 0xdcf5876eb0af13f |+| 0xdcb0a8e2bacee37 |+| 0xdc6bca56c51dc0b |+| 0xdc26ebcacf9babb |+| done
private theorem cost_3_1 : Band 2 40 3 1 :=
  0xf661d87f413ca8b |+| 0xf61cfa4435cd170 |+| 0x1027ddd189672ac7 |+| 0x10edebfecf7474fa |+| 0x11b3fa2c1584b009 |+| 0x127a08595b97dbf4 |+| 0x13401686a1adf8bb |+| 0x140624b3e7c7065e |+| 0x14cc32e12de304dd |+| 0x1592410e7401f438 |+| 0x16584f3bba23d46f |+| 0x171e5d690048a582 |+| 0x17e46b9646706771 |+| 0x18aa79c38c9b1a3c |+| 0x197087f0d2c8bde3 |+| 0x1a36961e18f95266 |+| 0x1afca44b5f2cd7c5 |+| 0x1bc2b278a5634e00 |+| 0x1c88c0a5eb9cb517 |+| 0x1d4eced331d90d0a |+| 0x1e14dd00781855d9 |+| 0x1edaeb2dbe5a8f84 |+| 0x1fa0f95b049fba0b |+| 0x206707884ae7d56e |+| 0x212d15b59132e1ad |+| 0x21f323e2d780dec8 |+| 0x22b932101dd1ccbf |+| 0x237f403d6425ab92 |+| 0x24454e6aaa7c7b41 |+| 0x250b5c97f0d63bcc |+| 0x25d16ac53732ed33 |+| 0x269778f27d928f76 |+| 0x275d871fc3f52295 |+| 0x2823954d0a5aa690 |+| 0x28e9a37a50c31b67 |+| 0x29afb1a7972e811a |+| 0x2a75bfd4dd9cd7a9 |+| 0x2b3bce02240e1f14 |+| done
private theorem cost_4_0 : Band 4 38 4 0 :=
  0xe44ed3f75d2a4c9 |+| 0xe40a0799b9da9c9 |+| 0xe3c53b3c16b9fa5 |+| 0xe3806ede73c865d |+| 0xe33ba280d105df1 |+| 0xe2f6d6232e72661 |+| 0xe2b209c58c0dfad |+| 0xe26d3d67e9d89d5 |+| 0xe228710a47d24d9 |+| 0xe1e3a4aca5fb0b9 |+| 0xe19ed84f0452d75 |+| 0xe15a0bf162d9b0d |+| 0xe1153f93c18f981 |+| 0xe0d0733620748d1 |+| 0xe08ba6d87f888fd |+| 0xe046da7adecba05 |+| 0xe0020e1d3e3dbe9 |+| 0xdfbd41bf9ddeea9 |+| 0xdf787561fdaf245 |+| 0xdf33a9045dae6bd |+| 0xdeeedca6bddcc11 |+| 0xdeaa10491e3a241 |+| 0xde6543eb7ec694d |+| 0xde20778ddf82135 |+| 0xdddbab30406c9f9 |+| 0xdd96ded2a186399 |+| 0xdd52127502cee15 |+| 0xdd0d4617644696d |+| 0xdcc879b9c5ed5a1 |+| 0xdc83ad5c27c32b1 |+| 0xdc3ee0fe89c809d |+| 0xdbfa14a0ebfbf65 |+| 0xdbb548434e5ef09 |+| 0xdb707be5b0f0f89 |+| done
private theorem cost_4_1 : Band 3 38 4 1 :=
  0x10d83cace8bde634 |+| 0x10d3efe1ff4c2ef3 |+| 0x123be23840c62bb6 |+| 0x13a3d48e82431955 |+| 0x150bc6e4c3c2f7d0 |+| 0x1673b93b0545c727 |+| 0x17dbab9146cb875a |+| 0x19439de788543869 |+| 0x1aab903dc9dfda54 |+| 0x1c1382940b6e6d1b |+| 0x1d7b74ea4cfff0be |+| 0x1ee367408e94653d |+| 0x204b5996d02bca98 |+| 0x21b34bed11c620cf |+| 0x231b3e43536367e2 |+| 0x2483309995039fd1 |+| 0x25eb22efd6a6c89c |+| 0x27531546184ce243 |+| 0x28bb079c59f5ecc6 |+| 0x2a22f9f29ba1e825 |+| 0x2b8aec48dd50d460 |+| 0x2cf2de9f1f02b177 |+| 0x2e5ad0f560b77f6a |+| 0x2fc2c34ba26f3e39 |+| 0x312ab5a1e429ede4 |+| 0x3292a7f825e78e6b |+| 0x33fa9a4e67a81fce |+| 0x35628ca4a96ba20d |+| 0x36ca7efaeb321528 |+| 0x383271512cfb791f |+| 0x399a63a76ec7cdf2 |+| 0x3b0255fdb09713a1 |+| 0x3c6a4853f2694a2c |+| 0x3dd23aaa343e7193 |+| 0x3f3a2d00761689d6 |+| done
private theorem cost_4_2 : Band 2 38 4 2 :=
  0x12096af0a88fc219 |+| 0x12051e46a166641e |+| 0x1200d19c9a3e7e91 |+| 0x140fb62d97a7dc40 |+| 0x161e9abe951fee3b |+| 0x182d7f4f92a6b482 |+| 0x1a3c63e0903c2f15 |+| 0x1c4b48718de05df4 |+| 0x1e5a2d028b93411f |+| 0x206911938954d896 |+| 0x2277f62487252459 |+| 0x2486dab585042468 |+| 0x2695bf4682f1d8c3 |+| 0x28a4a3d780ee416a |+| 0x2ab388687ef95e5d |+| 0x2cc26cf97d132f9c |+| 0x2ed1518a7b3bb527 |+| 0x30e0361b7972eefe |+| 0x32ef1aac77b8dd21 |+| 0x34fdff3d760d7f90 |+| 0x370ce3ce7470d64b |+| 0x391bc85f72e2e152 |+| 0x3b2aacf07163a0a5 |+| 0x3d3991816ff31444 |+| 0x3f4876126e913c2f |+| 0x41575aa36d3e1866 |+| 0x43663f346bf9a8e9 |+| 0x457523c56ac3edb8 |+| 0x47840856699ce6d3 |+| 0x4992ece76884943a |+| 0x4ba1d178677af5ed |+| 0x4db0b60966800bec |+| 0x4fbf9a9a6593d637 |+| 0x51ce7f2b64b654ce |+| 0x53dd63bc63e787b1 |+| 0x55ec484d63276ee0 |+| done
private theorem cost_5_0 : Band 5 36 5 0 :=
  0xe2c97e20278c8b3 |+| 0xe284c1e2b841063 |+| 0xe24005a549248ef |+| 0xe1fb4967da37257 |+| 0xe1b68d2a6b78c9b |+| 0xe171d0ecfce97bb |+| 0xe12d14af8e893b7 |+| 0xe0e85872205808f |+| 0xe0a39c34b255e43 |+| 0xe05edff74482cd3 |+| 0xe01a23b9d6dec3f |+| 0xdfd5677c6969c87 |+| 0xdf90ab3efc23dab |+| 0xdf4bef018f0cfab |+| 0xdf0732c42225287 |+| 0xdec27686b56c63f |+| 0xde7dba4948e2ad3 |+| 0xde38fe0bdc88043 |+| 0xddf441ce705c68f |+| 0xddaf8591045fdb7 |+| 0xdd6ac95398925bb |+| 0xdd260d162cf3e9b |+| 0xdce150d8c184857 |+| 0xdc9c949b56442ef |+| 0xdc57d85deb32e63 |+| 0xdc131c208050ab3 |+| 0xdbce5fe3159d7df |+| 0xdb89a3a5ab195e7 |+| 0xdb44e76840c44cb |+| 0xdb002b2ad69e48b |+| 0xdabb6eed6ca7527 |+| done
private theorem cost_5_1 : Band 4 36 5 1 :=
  0x12ec65ec420e10bd |+| 0x12e81a193d97c9a2 |+| 0x14f1f0779837981d |+| 0x16fbc6d5f2da5774 |+| 0x19059d344d8007a7 |+| 0x1b0f7392a828a8b6 |+| 0x1d1949f102d43aa1 |+| 0x1f23204f5d82bd68 |+| 0x212cf6adb834310b |+| 0x2336cd0c12e8958a |+| 0x2540a36a6d9feae5 |+| 0x274a79c8c85a311c |+| 0x295450272317682f |+| 0x2b5e26857dd7901e |+| 0x2d67fce3d89aa8e9 |+| 0x2f71d3423360b290 |+| 0x317ba9a08e29ad13 |+| 0x33857ffee8f59872 |+| 0x358f565d43c474ad |+| 0x37992cbb9e9641c4 |+| 0x39a30319f96affb7 |+| 0x3bacd9785442ae86 |+| 0x3db6afd6af1d4e31 |+| 0x3fc0863509fadeb8 |+| 0x41ca5c9364db601b |+| 0x43d432f1bfbed25a |+| 0x45de09501aa53575 |+| 0x47e7dfae758e896c |+| 0x49f1b60cd07ace3f |+| 0x4bfb8c6b2b6a03ee |+| 0x4e0562c9865c2a79 |+| 0x500f3927e15141e0 |+| done
private theorem cost_5_2 : Band 3 36 5 2 :=
  0x169b041d42deb646 |+| 0x1696b86b20b0c871 |+| 0x16926cb8fe84530a |+| 0x1a30fab8454fac69 |+| 0x1dcf88b78c29ba14 |+| 0x216e16b6d3127c0b |+| 0x250ca4b61a09f24e |+| 0x28ab32b561101cdd |+| 0x2c49c0b4a824fbb8 |+| 0x2fe84eb3ef488edf |+| 0x3386dcb3367ad652 |+| 0x37256ab27dbbd211 |+| 0x3ac3f8b1c50b821c |+| 0x3e6286b10c69e673 |+| 0x420114b053d6ff16 |+| 0x459fa2af9b52cc05 |+| 0x493e30aee2dd4d40 |+| 0x4cdcbeae2a7682c7 |+| 0x507b4cad721e6c9a |+| 0x5419daacb9d50ab9 |+| 0x57b868ac019a5d24 |+| 0x5b56f6ab496e63db |+| 0x5ef584aa91511ede |+| 0x629412a9d9428e2d |+| 0x6632a0a92142b1c8 |+| 0x69d12ea8695189af |+| 0x6d6fbca7b16f15e2 |+| 0x710e4aa6f99b5661 |+| 0x74acd8a641d64b2c |+| 0x784b66a58a1ff443 |+| 0x7be9f4a4d27851a6 |+| 0x7f8882a41adf6355 |+| 0x832710a363552950 |+| done
private theorem cost_6_0 : Band 6 34 6 0 :=
  0xe142d044b2b9177 |+| 0xe0fe26359c0ed8b |+| 0xe0b97c268593a7b |+| 0xe074d2176f47847 |+| 0xe0302808592a6ef |+| 0xdfeb7df9433c673 |+| 0xdfa6d3ea2d7d6d3 |+| 0xdf6229db17ed80f |+| 0xdf1d7fcc028ca27 |+| 0xded8d5bced5ad1b |+| 0xde942badd8580eb |+| 0xde4f819ec384597 |+| 0xde0ad78faedfb1f |+| 0xddc62d809a6a183 |+| 0xdd81837186238c3 |+| 0xdd3cd962720c0df |+| 0xdcf82f535e239d7 |+| 0xdcb385444a6a3ab |+| 0xdc6edb3536dfe5b |+| 0xdc2a312623849e7 |+| 0xdbe58717105864f |+| 0xdba0dd07fd5b393 |+| 0xdb5c32f8ea8d1b3 |+| 0xdb1788e9d7ee0af |+| 0xdad2dedac57e087 |+| 0xda8e34cbb33d13b |+| 0xda498abca12b2cb |+| 0xda04e0ad8f48537 |+| done
private theorem cost_6_1 : Band 5 34 6 1 :=
  0x15a25677d1fe95d4 |+| 0x159e0bbd94cd9093 |+| 0x1849c644eadd027a |+| 0x1af580cc40ef653d |+| 0x1da13b539704b8dc |+| 0x204cf5daed1cfd57 |+| 0x22f8b062433832ae |+| 0x25a46ae9995658e1 |+| 0x28502570ef776ff0 |+| 0x2afbdff8459b77db |+| 0x2da79a7f9bc270a2 |+| 0x30535506f1ec5a45 |+| 0x32ff0f8e481934c4 |+| 0x35aaca159e49001f |+| 0x3856849cf47bbc56 |+| 0x3b023f244ab16969 |+| 0x3dadf9aba0ea0758 |+| 0x4059b432f7259623 |+| 0x43056eba4d6415ca |+| 0x45b12941a3a5864d |+| 0x485ce3c8f9e9e7ac |+| 0x4b089e50503139e7 |+| 0x4db458d7a67b7cfe |+| 0x5060135efcc8b0f1 |+| 0x530bcde65318d5c0 |+| 0x55b7886da96beb6b |+| 0x586342f4ffc1f1f2 |+| 0x5b0efd7c561ae955 |+| 0x5dbab803ac76d194 |+| done
private theorem cost_6_2 : Band 4 34 6 2 :=
  0x1ccb510d206eb095 |+| 0x1cc70673c586049a |+| 0x1cc2bbda6a9ed10d |+| 0x21f60281afa81620 |+| 0x27294928f4c00f7f |+| 0x2c5c8fd039e6bd2a |+| 0x318fd6777f1c1f21 |+| 0x36c31d1ec4603564 |+| 0x3bf663c609b2fff3 |+| 0x4129aa6d4f147ece |+| 0x465cf1149484b1f5 |+| 0x4b9037bbda039968 |+| 0x50c37e631f913527 |+| 0x55f6c50a652d8532 |+| 0x5b2a0bb1aad88989 |+| 0x605d5258f092422c |+| 0x65909900365aaf1b |+| 0x6ac3dfa77c31d056 |+| 0x6ff7264ec217a5dd |+| 0x752a6cf6080c2fb0 |+| 0x7a5db39d4e0f6dcf |+| 0x7f90fa449421603a |+| 0x84c440ebda4206f1 |+| 0x89f78793207161f4 |+| 0x8f2ace3a66af7143 |+| 0x945e14e1acfc34de |+| 0x99915b88f357acc5 |+| 0x9ec4a23039c1d8f8 |+| 0xa3f7e8d7803ab977 |+| 0xa92b2f7ec6c24e42 |+| done
private theorem cost_6_3 : Band 3 34 6 3 :=
  0x1ea371cd6275f5f7 |+| 0x1e9f2754e9d5a342 |+| 0x1e9adcdc7136c8fb |+| 0x1e969263f8996722 |+| 0x2470cc2493a0e7bb |+| 0x2a4b05e52ecea380 |+| 0x30253fa5ca229a71 |+| 0x35ff7966659ccc8e |+| 0x3bd9b327013d39d7 |+| 0x41b3ece79d03e24c |+| 0x478e26a838f0c5ed |+| 0x4d686068d503e4ba |+| 0x53429a29713d3eb3 |+| 0x591cd3ea0d9cd3d8 |+| 0x5ef70daaaa22a429 |+| 0x64d1476b46ceafa6 |+| 0x6aab812be3a0f64f |+| 0x7085baec80997824 |+| 0x765ff4ad1db83525 |+| 0x7c3a2e6dbafd2d52 |+| 0x8214682e586860ab |+| 0x87eea1eef5f9cf30 |+| 0x8dc8dbaf93b178e1 |+| 0x93a31570318f5dbe |+| 0x997d4f30cf937dc7 |+| 0x9f5788f16dbdd8fc |+| 0xa531c2b20c0e6f5d |+| 0xab0bfc72aa8540ea |+| 0xb0e6363349224da3 |+| 0xb6c06ff3e7e59588 |+| 0xbc9aa9b486cf1899 |+| done
private theorem cost_7_0 : Band 7 31 7 0 :=
  0xdfbdcc7abfb276b |+| 0xdf79328bdd0c62f |+| 0xdf34989cfa955cf |+| 0xdeeffeae184d64b |+| 0xdeab64bf36347a3 |+| 0xde66cad0544a9d7 |+| 0xde2230e1728fce7 |+| 0xdddd96f291040d3 |+| 0xdd98fd03afa759b |+| 0xdd546314ce79b3f |+| 0xdd0fc925ed7b1bf |+| 0xdccb2f370cab91b |+| 0xdc8695482c0b153 |+| 0xdc41fb594b99a67 |+| 0xdbfd616a6b57457 |+| 0xdbb8c77b8b43f23 |+| 0xdb742d8cab5facb |+| 0xdb2f939dcbaa74f |+| 0xdaeaf9aeec244af |+| 0xdaa65fc00ccd2eb |+| 0xda61c5d12da5203 |+| 0xda1d2be24eac1f7 |+| 0xd9d891f36fe22c7 |+| 0xd993f8049147473 |+| done
private theorem cost_7_1 : Band 6 31 7 1 :=
  0x18fa4ae42b435077 |+| 0x18f60121d30dbb5c |+| 0x1c439fb14242fefb |+| 0x1f913e40b17b3376 |+| 0x22dedcd020b658cd |+| 0x262c7b5f8ff46f00 |+| 0x297a19eeff35760f |+| 0x2cc7b87e6e796dfa |+| 0x3015570dddc056c1 |+| 0x3362f59d4d0a3064 |+| 0x36b0942cbc56fae3 |+| 0x39fe32bc2ba6b63e |+| 0x3d4bd14b9af96275 |+| 0x40996fdb0a4eff88 |+| 0x43e70e6a79a78d77 |+| 0x4734acf9e9030c42 |+| 0x4a824b8958617be9 |+| 0x4dcfea18c7c2dc6c |+| 0x511d88a837272dcb |+| 0x546b2737a68e7006 |+| 0x57b8c5c715f8a31d |+| 0x5b0664568565c710 |+| 0x5e5402e5f4d5dbdf |+| 0x61a1a1756448e18a |+| 0x64ef4004d3bed811 |+| done
private theorem cost_7_2 : Band 5 31 7 2 :=
  0x24907c966573020c |+| 0x248c32f4ef85c637 |+| 0x2487e953799a02d0 |+| 0x2b4fe881da9761e3 |+| 0x3217e7b03ba37542 |+| 0x38dfe6de9cbe3ced |+| 0x3fa7e60cfde7b8e4 |+| 0x466fe53b5f1fe927 |+| 0x4d37e469c066cdb6 |+| 0x53ffe39821bc6691 |+| 0x5ac7e2c68320b3b8 |+| 0x618fe1f4e493b52b |+| 0x6857e12346156aea |+| 0x6f1fe051a7a5d4f5 |+| 0x75e7df800944f34c |+| 0x7cafdeae6af2c5ef |+| 0x8377dddcccaf4cde |+| 0x8a3fdd0b2e7a8819 |+| 0x9107dc39905477a0 |+| 0x97cfdb67f23d1b73 |+| 0x9e97da9654347392 |+| 0xa55fd9c4b63a7ffd |+| 0xac27d8f3184f40b4 |+| 0xb2efd8217a72b5b7 |+| 0xb9b7d74fdca4df06 |+| 0xc07fd67e3ee5bca1 |+| done
private theorem cost_7_3 : Band 4 31 7 3 :=
  0x29d3d434b5314e10 |+| 0x29cf8ab4218c6b81 |+| 0x29cb41338de90160 |+| 0x29c6f7b2fa470fad |+| 0x3223afb1d3a5688e |+| 0x3a8067b0ad29fc9b |+| 0x42dd1faf86d4cbd4 |+| 0x4b39d7ae60a5d639 |+| 0x53968fad3a9d1bca |+| 0x5bf347ac14ba9c87 |+| 0x644fffaaeefe5870 |+| 0x6cacb7a9c9684f85 |+| 0x75096fa8a3f881c6 |+| 0x7d6627a77eaeef33 |+| 0x85c2dfa6598b97cc |+| 0x8e1f97a5348e7b91 |+| 0x967c4fa40fb79a82 |+| 0x9ed907a2eb06f49f |+| 0xa735bfa1c67c89e8 |+| 0xaf9277a0a2185a5d |+| 0xb7ef2f9f7dda65fe |+| 0xc04be79e59c2accb |+| 0xc8a89f9d35d12ec4 |+| 0xd105579c1205ebe9 |+| 0xd9620f9aee60e43a |+| 0xe1bec799cae217b7 |+| 0xea1b7f98a7898660 |+| done
private theorem cost_8_0 : Band 8 27 8 0 :=
  0xde0d597e1bad487 |+| 0xddc8d3cbb645963 |+| 0xdd844e19510cf1b |+| 0xdd3fc866ec035af |+| 0xdcfb42b48728d1f |+| 0xdcb6bd02227d56b |+| 0xdc72374fbe00e93 |+| 0xdc2db19d59b3897 |+| 0xdbe92beaf595377 |+| 0xdba4a63891a5f33 |+| 0xdb6020862de5bcb |+| 0xdb1b9ad3ca5493f |+| 0xdad7152166f278f |+| 0xda928f6f03bf6bb |+| 0xda4e09bca0bb6c3 |+| 0xda09840a3de67a7 |+| 0xd9c4fe57db40967 |+| 0xd98078a578c9c03 |+| 0xd93bf2f31681f7b |+| done
private theorem cost_8_1 : Band 7 27 8 1 :=
  0x1cf40cd6567a3efc |+| 0x1cefc42cc589ebbb |+| 0x20df46e5302ed2c6 |+| 0x24cec99d9ad6aaad |+| 0x28be4c5605817370 |+| 0x2cadcf0e702f2d0f |+| 0x309d51c6dadfd78a |+| 0x348cd47f459372e1 |+| 0x387c5737b049ff14 |+| 0x3c6bd9f01b037c23 |+| 0x405b5ca885bfea0e |+| 0x444adf60f07f48d5 |+| 0x483a62195b419878 |+| 0x4c29e4d1c606d8f7 |+| 0x5019678a30cf0a52 |+| 0x5408ea429b9a2c89 |+| 0x57f86cfb06683f9c |+| 0x5be7efb37139438b |+| 0x5fd7726bdc0d3856 |+| 0x63c6f52446e41dfd |+| done
private theorem cost_8_2 : Band 6 27 8 2 :=
  0x2dea43eae3e5f659 |+| 0x2de5fb62353dfc5e |+| 0x2de1b2d986977ad1 |+| 0x363e6aafe5d2c598 |+| 0x3e9b2286451cc4ab |+| 0x46f7da5ca475780a |+| 0x4f54923303dcdfb5 |+| 0x57b14a096352fbac |+| 0x600e01dfc2d7cbef |+| 0x686ab9b6226b507e |+| 0x70c7718c820d8959 |+| 0x79242962e1be7680 |+| 0x8180e139417e17f3 |+| 0x89dd990fa14c6db2 |+| 0x923a50e6012977bd |+| 0x9a9708bc61153614 |+| 0xa2f3c092c10fa8b7 |+| 0xab5078692118cfa6 |+| 0xb3ad303f8130aae1 |+| 0xbc09e815e1573a68 |+| 0xc4669fec418c7e3b |+| done
private theorem cost_8_3 : Band 5 27 8 3 :=
  0x379ace4812b4a733 |+| 0x379685e04655067e |+| 0x37923d7879f6de37 |+| 0x378df510ad9a2e5e |+| 0x42723a877a2b4f8b |+| 0x4d567ffe46e2abe4 |+| 0x583ac57513c04369 |+| 0x631f0aebe0c4161a |+| 0x6e035062adee23f7 |+| 0x78e795d97b3e6d00 |+| 0x83cbdb5048b4f135 |+| 0x8eb020c71651b096 |+| 0x9994663de414ab23 |+| 0xa478abb4b1fde0dc |+| 0xaf5cf12b800d51c1 |+| 0xba4136a24e42fdd2 |+| 0xc5257c191c9ee50f |+| 0xd009c18feb210778 |+| 0xdaee0706b9c9650d |+| 0xe5d24c7d8897fdce |+| 0xf0b691f4578cd1bb |+| 0xfb9ad76b26a7e0d4 |+| done
private theorem cost_8_4 : Band 4 27 8 4 :=
  0x3a19e43c7817fd85 |+| 0x3a159bf58e00b616 |+| 0x3a1153aea3eae715 |+| 0x3a0d0b67b9d69082 |+| 0x3a08c320cfc3b25d |+| 0x4593fccc4211f67c |+| 0x511f3677b4a9c017 |+| 0x5caa7023278b0f2e |+| 0x6835a9ce9ab5e3c1 |+| 0x73c0e37a0e2a3dd0 |+| 0x7f4c1d2581e81d5b |+| 0x8ad756d0f5ef8262 |+| 0x9662907c6a406ce5 |+| 0xa1edca27dedadce4 |+| 0xad7903d353bed25f |+| 0xb9043d7ec8ec4d56 |+| 0xc48f772a3e634dc9 |+| 0xd01ab0d5b423d3b8 |+| 0xdba5ea812a2ddf23 |+| 0xe731242ca081700a |+| 0xf2bc5dd8171e866d |+| 0xfe4797838e05224c |+| 0x109d2d12f053543a7 |+| done
private theorem cost_9_0 : Band 9 22 9 0 :=
  0xdc88d98e45cc92f |+| 0xdc4463fc14690bb |+| 0xdbffee69e334923 |+| 0xdbbb78d7b22f267 |+| 0xdb7703458158c87 |+| 0xdb328db350b1783 |+| 0xdaee1821203935b |+| 0xdaa9a28eeff000f |+| 0xda652cfcbfd5d9f |+| 0xda20b76a8feac0b |+| 0xd9dc41d8602eb53 |+| 0xd997cc4630a1b77 |+| 0xd95356b40143c77 |+| done
private theorem cost_9_1 : Band 8 22 9 1 :=
  0x218fcc6fafb389b9 |+| 0x218b84be03bea69e |+| 0x261ceb7e87895f61 |+| 0x2aae523f0b570900 |+| 0x2f3fb8ff8f27a37b |+| 0x33d11fc012fb2ed2 |+| 0x3862868096d1ab05 |+| 0x3cf3ed411aab1814 |+| 0x418554019e8775ff |+| 0x4616bac22266c4c6 |+| 0x4aa82182a6490469 |+| 0x4f3988432a2e34e8 |+| 0x53caef03ae165643 |+| 0x585c55c43201687a |+| done
private theorem cost_9_2 : Band 7 22 9 2 :=
  0x38d8e39f2e7b687a |+| 0x38d49c0e64cedea5 |+| 0x38d0547d9b23cd3e |+| 0x42c1c4db16533205 |+| 0x4cb3353891914b18 |+| 0x56a4a5960cde1877 |+| 0x609615f388399a22 |+| 0x6a87865103a3d019 |+| 0x7478f6ae7f1cba5c |+| 0x7e6a670bfaa458eb |+| 0x885bd769763aabc6 |+| 0x924d47c6f1dfb2ed |+| 0x9c3eb8246d936e60 |+| 0xa6302881e955de1f |+| 0xb02198df6527022a |+| done
private theorem cost_9_3 : Band 6 22 9 3 :=
  0x47e97bc4cca13416 |+| 0x47e53454e53d0387 |+| 0x47e0ece4fdda4b66 |+| 0x47dca57516790bb3 |+| 0x55487842f3f32378 |+| 0x62b44b10d1937669 |+| 0x70201ddeaf5a0486 |+| 0x7d8bf0ac8d46cdcf |+| 0x8af7c37a6b59d244 |+| 0x98639648499311e5 |+| 0xa5cf691627f28cb2 |+| 0xb33b3be4067842ab |+| 0xc0a70eb1e52433d0 |+| 0xce12e17fc3f66021 |+| 0xdb7eb44da2eec79e |+| 0xe8ea871b820d6a47 |+| done
private theorem cost_9_4 : Band 5 22 9 4 :=
  0x4ec190484b8f6e46 |+| 0x4ebd48f9467396fd |+| 0x4eb901aa41593822 |+| 0x4eb4ba5b3c4051b5 |+| 0x4eb0730c3728e3b6 |+| 0x5db10016cee97105 |+| 0x6cb18d2166f383d0 |+| 0x7bb21a2bff471c17 |+| 0x8ab2a73697e439da |+| 0x99b3344130cadd19 |+| 0xa8b3c14bc9fb05d4 |+| 0xb7b44e566374b40b |+| 0xc6b4db60fd37e7be |+| 0xd5b5686b9744a0ed |+| 0xe4b5f576319adf98 |+| 0xf3b68280cc3aa3bf |+| 0x102b70f8b6723ed62 |+| done
private theorem cost_10_0 : Band 10 14 10 0 :=
  0xdad8ee880827867 |+| 0xda948d32540260b |+| 0xda502bdca00c48b |+| 0xda0bca86ec453e7 |+| done
private theorem cost_10_1 : Band 9 14 10 1 :=
  0x26cab81bf3c27aa6 |+| 0x26c671a3f15cab19 |+| 0x2bf9bcae52e0d8fc |+| 0x312d07b8b467f7bb |+| 0x366052c315f20756 |+| done
private theorem cost_10_2 : Band 8 14 10 2 :=
  0x455c25584dd156c5 |+| 0x4557dee04b6a0eca |+| 0x4553986849043f3d |+| 0x50d9c16dc2718fb8 |+| 0x5c5fea733bed947f |+| 0x67e61378b5784d92 |+| done
private theorem cost_10_3 : Band 7 14 10 3 :=
  0x5abf99dcb4f14067 |+| 0x5abb538594d251b2 |+| 0x5ab70d2e74b4db6b |+| 0x5ab2c6d75498dd92 |+| 0x6aa6271d2545bda3 |+| 0x7a998762f618d8e0 |+| 0x8a8ce7a8c7122f49 |+| done
private theorem cost_10_4 : Band 6 14 10 4 :=
  0x66f7b839e37c6f49 |+| 0x66f37203a5a5d9da |+| 0x66ef2bcd67d0bcd9 |+| 0x66eae59729fd1846 |+| 0x66e69f60ec2aec21 |+| 0x79618f045e39b2a4 |+| 0x8bdc7ea7d091fea3 |+| 0x9e576e4b4333d01e |+| done
private theorem cost_10_5 : Band 5 14 10 5 :=
  0x6a1dc72dc6488c57 |+| 0x6a1981186aba502e |+| 0x6a153b030f2d8c73 |+| 0x6a10f4edb3a24126 |+| 0x6a0caed858186e47 |+| 0x6a0868c2fc9013d6 |+| 0x7d2a4e0756531e2f |+| 0x904c334bb08ebbc4 |+| 0xa36e18900b42ec95 |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 10) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 19154602165041185703 := by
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
