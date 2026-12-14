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
private theorem cutoff_4 : (gap A + 2) * Gq ⟨21, 4, 0⟩ < donorMargin := by
  refine excluded (n := 297) (v := 473078398526) (cofactor_index 21 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨18, 5, 0⟩ < donorMargin := by
  refine excluded (n := 347) (v := 469188786451) (cofactor_index 18 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨12, 6, 0⟩ < donorMargin := by
  refine excluded (n := 326) (v := 472673587806) (cofactor_index 12 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨4, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 467661315940) (cofactor_index 4 7 (by decide)) ?_ (by decide)
  decide +kernel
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

private theorem low_eq : lowFee small = 49037348364176868 := by decide +kernel

private def fee (r n : ℕ) := 82521 * r + 48552 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨27262249, 7995181, 3538851⟩) (componentCap a) + 49037348364176868

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82521 := rfl
  have hgap : gap A = 48552 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 3927977705833122660

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 3927977705833122660)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail


private theorem cost_0_0 : Band 0 29 0 0 :=
  0x3132d1a04b92e20 |+| 0x310d7ea8827d04c |+| 0x30e82bb0b97edc8 |+| 0x30c2d9d2fd7154c |+| 0x309d87f54193370 |+| 0x3078361785e4834 |+| 0x3052e439ca65398 |+| 0x302d925c0f1559c |+| 0x3008407e53f4e40 |+| 0x2fe2eea09903d84 |+| 0x2fbd9cc2de42368 |+| 0x2f984ae523affec |+| 0x2f72f907694d310 |+| 0x2f4da729af19cd4 |+| 0x2f28554bf515d38 |+| 0x2f03036e3b4143c |+| 0x2eddb190819c1e0 |+| 0x2eb85fb2c826624 |+| 0x2e930dd50ee0108 |+| 0x2e6dbbf755c928c |+| 0x2e486a199ce1ab0 |+| 0x2e23183be429974 |+| 0x2dfdc65e2ba0ed8 |+| 0x2dd874807347adc |+| 0x2db322a2bb1dd80 |+| 0x2d8dd0c503236c4 |+| 0x2d687ee74b586a8 |+| 0x2d432d0993bcd2c |+| 0x2d1ddb2bdc50a50 |+| done
private theorem cost_1_0 : Band 1 27 1 0 :=
  0x305ad2eda1bb3e1 |+| 0x30358875a2d9cb3 |+| 0x30103f17b0e8f8d |+| 0x2feaf5b9bf27907 |+| 0x2fc5ac5bcd95921 |+| 0x2fa062fddc32fdb |+| 0x2f7b199feaffd35 |+| 0x2f55d041f9fc12f |+| 0x2f3086e40927bc9 |+| 0x2f0b3d861882d03 |+| 0x2ee5f428280d4dd |+| 0x2ec0aaca37c7357 |+| 0x2e9b616c47b0871 |+| 0x2e76180e57c942b |+| 0x2e50ceb06811685 |+| 0x2e2b85527888f7f |+| 0x2e063bf4892ff19 |+| 0x2de0f2969a06553 |+| 0x2dbba938ab0c22d |+| 0x2d965fdabc415a7 |+| 0x2d71167ccda5fc1 |+| 0x2d4bcd1edf3a07b |+| 0x2d2683c0f0fd7d5 |+| 0x2d013a6302f05cf |+| 0x2cdbf1051512a69 |+| 0x2cb6a7a727645a3 |+| done
private theorem cost_2_0 : Band 2 26 2 0 :=
  0x2f8243e6dead343 |+| 0x2f5d0422c2c16c2 |+| 0x2f37c45ea7050e1 |+| 0x2f12849a8b781a0 |+| 0x2eed44d6701a8ff |+| 0x2ec8051254ec6fe |+| 0x2ea2c54e39edb9d |+| 0x2e7d858a1f1e6dc |+| 0x2e5845c6047e8bb |+| 0x2e330601ea0e13a |+| 0x2e0dc63dcfcd059 |+| 0x2de88679b5bb618 |+| 0x2dc346b59bd9277 |+| 0x2d9e06f18226576 |+| 0x2d78c72d68a2f15 |+| 0x2d5387694f4ef54 |+| 0x2d2e47a5362a633 |+| 0x2d0907e11d353b2 |+| 0x2ce3c81d046f7d1 |+| 0x2cbe8858ebd9290 |+| 0x2c994894d3723ef |+| 0x2c7408d0bb3abee |+| 0x2c4ec90ca332a8d |+| 0x2c2989488b59fcc |+| done
private theorem cost_2_1 : Band 1 26 2 1 :=
  0x31c4d0042334b93 |+| 0x319f90400640a59 |+| 0x344f93dad1bd28b |+| 0x36ff97759d6915d |+| 0x39af9b1069446cf |+| 0x3c5f9eab354f2e1 |+| 0x3f0fa2460189593 |+| 0x41bfa5e0cdf2ee5 |+| 0x446fa97b9a8bed7 |+| 0x471fad166754569 |+| 0x49cfb0b1344c29b |+| 0x4c7fb44c017366d |+| 0x4f2fb7e6ceca0df |+| 0x51dfbb819c501f1 |+| 0x548fbf1c6a059a3 |+| 0x573fc2b737ea7f5 |+| 0x59efc65205fece7 |+| 0x5c9fc9ecd442879 |+| 0x5f4fcd87a2b5aab |+| 0x61ffd122715837d |+| 0x64afd4bd402a2ef |+| 0x675fd8580f2b901 |+| 0x6a0fdbf2de5c5b3 |+| 0x6cbfdf8dadbc905 |+| 0x6f6fe3287d4c2f7 |+| done
private theorem cost_3_0 : Band 3 24 3 0 :=
  0x2eaa73f30cb5d93 |+| 0x2e853d4fe6ccb8e |+| 0x2e6006acc113029 |+| 0x2e3ad0099b88b64 |+| 0x2e159966762dd3f |+| 0x2df062c351025ba |+| 0x2dcb2c202c064d5 |+| 0x2da5f57d0739a90 |+| 0x2d80bed9e29c6eb |+| 0x2d5b8836be2e9e6 |+| 0x2d36519399f0381 |+| 0x2d111af075e13bc |+| 0x2cebe44d5201a97 |+| 0x2cc6adaa2e51812 |+| 0x2ca177070ad0c2d |+| 0x2c7c4063e77f6e8 |+| 0x2c5709c0c45d843 |+| 0x2c31d31da16b03e |+| 0x2c0c9c7a7ea7ed9 |+| 0x2be765d75c14414 |+| 0x2bc22f3439affef |+| done
private theorem cost_3_1 : Band 2 24 3 1 :=
  0x3f17522d2ad3f05 |+| 0x3ef21ae8d814471 |+| 0x4b643adbc2ef76b |+| 0x57d65aceadfa105 |+| 0x64487ac1993413f |+| 0x70ba9ab4849d819 |+| 0x7d2cbaa77036593 |+| 0x899eda9a5bfe9ad |+| 0x9610fa8d47f6467 |+| 0xa2831a80341d5c1 |+| 0xaef53a732073dbb |+| 0xbb675a660cf9c55 |+| 0xc7d97a58f9af18f |+| 0xd44b9a4be693d69 |+| 0xe0bdba3ed3a7fe3 |+| 0xed2fda31c0eb8fd |+| 0xf9a1fa24ae5e8b7 |+| 0x106141a179c00f11 |+| 0x112863a0a89d2c0b |+| 0x11ef859fd77d3fa5 |+| 0x12b6a79f066049df |+| 0x137dc99e35464ab9 |+| done
private theorem cost_4_0 : Band 4 21 4 0 :=
  0x2dd24d4624cc486 |+| 0x2dad20de00ce24c |+| 0x2d87f475dcff6b2 |+| 0x2d62c80db9601b8 |+| 0x2d3d9ba595f035e |+| 0x2d186f3d72afba4 |+| 0x2cf342d54f9ea8a |+| 0x2cce166d2cbd010 |+| 0x2ca8ea050a0ac36 |+| 0x2c83bd9ce787efc |+| 0x2c5e9134c534862 |+| 0x2c3964cca310868 |+| 0x2c143864811bf0e |+| 0x2bef0bfc5f56c54 |+| 0x2bc9df943dc103a |+| 0x2ba4b32c1c5aac0 |+| 0x2b7f86c3fb23be6 |+| done
private theorem cost_4_1 : Band 3 21 4 1 :=
  0x56cc8276ea295ca |+| 0x56a754cc6d8672b |+| 0x6d2c277fc189d04 |+| 0x83b0fa3315bc97d |+| 0x9a35cce66a1ec96 |+| 0xb0ba9f99beb064f |+| 0xc73f724d13716a8 |+| 0xddc445006861da1 |+| 0xf44917b3bd81b3a |+| 0x10acdea6712d0f73 |+| 0x12152bd1a684fa4c |+| 0x137d78fcdbdfdbc5 |+| 0x14e5c628113db3de |+| 0x164e1353469e8297 |+| 0x17b6607e7c0247f0 |+| 0x191eada9b16903e9 |+| 0x1a86fad4e6d2b682 |+| 0x1bef48001c3f5fbb |+| done
private theorem cost_4_2 : Band 2 21 4 2 :=
  0x69bde02b2c8bea0 |+| 0x6998b39abbb9a00 |+| 0x6973870a4aff0b0 |+| 0x8a5b985abf27f1c |+| 0xab43a9ab343dea8 |+| 0xcc2bbafbaa40f54 |+| 0xed13cc4c2131120 |+| 0x10dfbdd9c990e40c |+| 0x12ee3eeed11d8818 |+| 0x14fcc003d8b8fd44 |+| 0x170b4118e0634390 |+| 0x1919c22de81c5afc |+| 0x1b284342efe44388 |+| 0x1d36c457f7bafd34 |+| 0x1f45456cffa08800 |+| 0x2153c6820794e3ec |+| 0x236247970f9810f8 |+| 0x2570c8ac17aa0f24 |+| 0x277f49c11fcade70 |+| done
private theorem cost_5_0 : Band 5 18 5 0 :=
  0x2ce3fefa15b9069 |+| 0x2cbedcccf3a5dfa |+| 0x2c99ba9fd1c222b |+| 0x2c749872b00dcfc |+| 0x2c4f76458e88e6d |+| 0x2c2a54186d3367e |+| 0x2c0531eb4c0d52f |+| 0x2be00fbe2b16a80 |+| 0x2bbaed910a4f671 |+| 0x2b95cb63e9b7902 |+| 0x2b70a936c94f233 |+| 0x2b4b8709a916204 |+| 0x2b2664dc890c875 |+| done
private theorem cost_5_1 : Band 4 18 5 1 :=
  0x789519b7d5e46ba |+| 0x786ff48d2375ec1 |+| 0x990778e6d4b922a |+| 0xb99efd40862bc33 |+| 0xda36819a37cdcdc |+| 0xface05f3e99f425 |+| 0x11b658a4d9ba020e |+| 0x13bfd0ea74dd0697 |+| 0x15c94930100301c0 |+| 0x17d2c175ab2bf389 |+| 0x19dc39bb4657dbf2 |+| 0x1be5b200e186bafb |+| 0x1def2a467cb890a4 |+| 0x1ff8a28c17ed5ced |+| done
private theorem cost_5_2 : Band 3 18 5 2 :=
  0xb33000fee26ce08 |+| 0xb30adcee3bcf00e |+| 0xb2e5b8dd9548d64 |+| 0xecabe2ad1b889b4 |+| 0x126720c7ca2b5724 |+| 0x16038364c2acf5b4 |+| 0x199fe601bb3d6564 |+| 0x1d3c489eb3dca634 |+| 0x20d8ab3bac8ab824 |+| 0x24750dd8a5479b34 |+| 0x281170759e134f64 |+| 0x2badd31296edd4b4 |+| 0x2f4a35af8fd72b24 |+| 0x32e6984c88cf52b4 |+| 0x3682fae981d64b64 |+| done
private theorem cost_6_0 : Band 6 12 6 0 :=
  0x2c0c24a2fd330cf |+| 0x2be70cb0dd0ae2b |+| 0x2bc1f4bebd12227 |+| 0x2b9cdccc9d48cc3 |+| 0x2b77c4da7daedff |+| 0x2b52ace85e445db |+| done
private theorem cost_6_1 : Band 5 12 6 1 :=
  0xa47002c512ea761 |+| 0xa44ae7343698b5d |+| 0xcef51e4e51041a5 |+| 0xf99f55686b9ee8d |+| 0x124498c828669215 |+| 0x14ef3c39ca162c3d |+| 0x1799dfab6bc8bd05 |+| done
private theorem cost_6_2 : Band 4 12 6 2 :=
  0x116716168809d6a7 |+| 0x1164c46f1b01c4a2 |+| 0x116272c7adfb2ded |+| 0x1691c0531c1d3038 |+| 0x1bc10dde8a4e03a3 |+| 0x20f05b69f88da82e |+| 0x261fa8f566dc1dd9 |+| 0x2b4ef680d53964a4 |+| done
private theorem cost_6_3 : Band 3 12 6 3 :=
  0x133c612809651e43 |+| 0x133a0f923d1a163d |+| 0x1337bdfc70d08987 |+| 0x13356c66a4887821 |+| 0x190aeeb9810d7233 |+| 0x1ee0710c5db8f265 |+| 0x24b5f35f3a8af8b7 |+| 0x2a8b75b217838529 |+| 0x3060f804f4a297bb |+| done
private theorem total_le {b j c : ℕ} (hj : j ≤ 6) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 3927977705833122660 := by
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
