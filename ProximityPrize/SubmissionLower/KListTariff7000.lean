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
    (hv : 48195 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

private theorem cutoff_0 : (gap A + 2) * Gq ⟨44, 0, 0⟩ < donorMargin := by
  refine excluded (n := 142) (v := 302920117044) (cofactor_zero 44) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨43, 1, 0⟩ < donorMargin := by
  refine excluded (n := 145) (v := 300233376399) (cofactor_index 43 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨41, 2, 0⟩ < donorMargin := by
  refine excluded (n := 152) (v := 303687674536) (cofactor_index 41 2 (by decide)) ?_ (by decide)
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
private theorem cutoff_6 : (gap A + 2) * Gq ⟨33, 6, 0⟩ < donorMargin := by
  refine excluded (n := 189) (v := 304801485975) (cofactor_index 33 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨30, 7, 0⟩ < donorMargin := by
  refine excluded (n := 208) (v := 305386158837) (cofactor_index 30 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨26, 8, 0⟩ < donorMargin := by
  refine excluded (n := 240) (v := 305736288399) (cofactor_index 26 8 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_9 : (gap A + 2) * Gq ⟨21, 9, 0⟩ < donorMargin := by
  refine excluded (n := 217) (v := 302863502160) (cofactor_index 21 9 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_10 : (gap A + 2) * Gq ⟨13, 10, 0⟩ < donorMargin := by
  refine excluded (n := 195) (v := 304159187150) (cofactor_index 13 10 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_11 : (gap A + 2) * Gq ⟨6, 11, 0⟩ < donorMargin := by
  refine excluded (n := 178) (v := 297411344767) (cofactor_index 6 11 (by decide)) ?_ (by decide)
  decide +kernel

private def cutoff : ℕ → ℕ
  | 0 => 44
  | 1 => 43
  | 2 => 41
  | 3 => 40
  | 4 => 38
  | 5 => 36
  | 6 => 33
  | 7 => 30
  | 8 => 26
  | 9 => 21
  | _ => 13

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
    chartCaps = ⟨46136113, 14286469, 6422358⟩ := by
  have ha : a₀ small = 46136113 := rfl
  have hd : D small = 14286469 := rfl
  have he : e small = 6422358 := by
    have hx : t * (small.C - 1) + k - 2 = 6422358 := rfl
    have hy : D small / 2 = 7143234 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 473862339184634112 := by decide +kernel

private def fee (r n : ℕ) := 82880 * r + 48193 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨46136113, 14286469, 6422358⟩) (componentCap a) + 473862339184634112

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82880 := rfl
  have hgap : gap A = 48193 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 18263726314968547786

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 18263726314968547786)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 44 0 0 :=
  0xdd557ece97f9cff |+| 0xdd11b54862d4ea4 |+| 0xdccdebc22dc78cb |+| 0xdc8a23573fc8cb9 |+| 0xdc465aec51f91ab |+| 0xdc02928164587a1 |+| 0xdbbeca1676e6e9b |+| 0xdb7b01ab89a4699 |+| 0xdb3739409c90f9b |+| 0xdaf370d5afac9a1 |+| 0xdaafa86ac2f74ab |+| 0xda6bdfffd6710b9 |+| 0xda281794ea19dcb |+| 0xd9e44f29fdf1be1 |+| 0xd9a086bf11f8afb |+| 0xd95cbe54262eb19 |+| 0xd918f5e93a93c3b |+| 0xd8d52d7e4f27e61 |+| 0xd891651363eb18b |+| 0xd84d9ca878dd5b9 |+| 0xd809d43d8dfeaeb |+| 0xd7c60bd2a34f121 |+| 0xd7824367b8ce85b |+| 0xd73e7afcce7d099 |+| 0xd6fab291e45a9db |+| 0xd6b6ea26fa67421 |+| 0xd67321bc10a2f6b |+| 0xd62f5951270dbb9 |+| 0xd5eb90e63da790b |+| 0xd5a7c87b5470761 |+| 0xd56400106b686bb |+| 0xd52037a5828f719 |+| 0xd4dc6f3a99e587b |+| 0xd498a6cfb16aae1 |+| 0xd454de64c91ee4b |+| 0xd41115f9e1022b9 |+| 0xd3cd4d8ef91482b |+| 0xd38985241155ea1 |+| 0xd345bcb929c661b |+| 0xd301f44e4265e99 |+| 0xd2be2be35b3481b |+| 0xd27a637874322a1 |+| 0xd2369b0d8d5ee2b |+| 0xd1f2d2a2a6baab9 |+| done
private theorem cost_1_0 : Band 1 43 1 0 :=
  0xdbd72fe424ecea4 |+| 0xdb9375dbc4ffdcb |+| 0xdb4fbceeac216b9 |+| 0xdb0c040193720ab |+| 0xdac84b147af1ba1 |+| 0xda84922762a079b |+| 0xda40d93a4a7e499 |+| 0xd9fd204d328b29b |+| 0xd9b967601ac71a1 |+| 0xd975ae7303321ab |+| 0xd931f585ebcc2b9 |+| 0xd8ee3c98d4954cb |+| 0xd8aa83abbd8d7e1 |+| 0xd866cabea6b4bfb |+| 0xd82311d1900b119 |+| 0xd7df58e4799073b |+| 0xd79b9ff76344e61 |+| 0xd757e70a4d2868b |+| 0xd7142e1d373afb9 |+| 0xd6d07530217c9eb |+| 0xd68cbc430bed521 |+| 0xd6490355f68d15b |+| 0xd6054a68e15be99 |+| 0xd5c1917bcc59cdb |+| 0xd57dd88eb786c21 |+| 0xd53a1fa1a2e2c6b |+| 0xd4f666b48e6ddb9 |+| 0xd4b2adc77a2800b |+| 0xd46ef4da6611361 |+| 0xd42b3bed52297bb |+| 0xd3e783003e70d19 |+| 0xd3a3ca132ae737b |+| 0xd3601126178cae1 |+| 0xd31c5839046134b |+| 0xd2d89f4bf164cb9 |+| 0xd294e65ede9772b |+| 0xd2512d71cbf92a1 |+| 0xd20d7484b989f1b |+| 0xd1c9bb97a749c99 |+| 0xd18602aa9538b1b |+| 0xd14249bd8356aa1 |+| 0xd0fe90d071a3b2b |+| done
private theorem cost_2_0 : Band 2 41 2 0 :=
  0xda573301a89914b |+| 0xda138b4f89c5cf9 |+| 0xd9cfe39d6b219ab |+| 0xd98c3beb4cac761 |+| 0xd94894392e6661b |+| 0xd904ec87104f5d9 |+| 0xd8c144d4f26769b |+| 0xd87d9d22d4ae861 |+| 0xd839f570b724b2b |+| 0xd7f64dbe99c9ef9 |+| 0xd7b2a60c7c9e3cb |+| 0xd76efe5a5fa19a1 |+| 0xd72b56a842d407b |+| 0xd6e7aef62635859 |+| 0xd6a4074409c613b |+| 0xd6605f91ed85b21 |+| 0xd61cb7dfd17460b |+| 0xd5d9102db5921f9 |+| 0xd595687b99deeeb |+| 0xd551c0c97e5ace1 |+| 0xd50e19176305bdb |+| 0xd4ca716547dfbd9 |+| 0xd486c9b32ce8cdb |+| 0xd44322011220ee1 |+| 0xd3ff7a4ef7881eb |+| 0xd3bbd29cdd1e5f9 |+| 0xd3782aeac2e3b0b |+| 0xd3348338a8d8121 |+| 0xd2f0db868efb83b |+| 0xd2ad33d4754e059 |+| 0xd2698c225bcf97b |+| 0xd225e47042803a1 |+| 0xd1e23cbe295fecb |+| 0xd19e950c106eaf9 |+| 0xd15aed59f7ac82b |+| 0xd11745a7df19661 |+| 0xd0d39df5c6b559b |+| 0xd08ff643ae805d9 |+| 0xd04c4e91967a71b |+| done
private theorem cost_2_1 : Band 1 41 2 1 :=
  0xdcad69b82c748e6 |+| 0xdc69c2a7eb7d88d |+| 0xdefe86b123d773c |+| 0xe1934aba5c606ef |+| 0xe4280ec395187a6 |+| 0xe6bcd2cccdff961 |+| 0xe95196d60715c20 |+| 0xebe65adf405afe3 |+| 0xee7b1ee879cf4aa |+| 0xf10fe2f1b372a75 |+| 0xf3a4a6faed45144 |+| 0xf6396b042746917 |+| 0xf8ce2f0d61771ee |+| 0xfb62f3169bd6bc9 |+| 0xfdf7b71fd6656a8 |+| 0x1008c7b29112328b |+| 0x103213f324c0ff72 |+| 0x105b6033b872bd5d |+| 0x1084ac744c276c4c |+| 0x10adf8b4dfdf0c3f |+| 0x10d744f573999d36 |+| 0x1100913607571f31 |+| 0x1129dd769b179230 |+| 0x115329b72edaf633 |+| 0x117c75f7c2a14b3a |+| 0x11a5c238566a9145 |+| 0x11cf0e78ea36c854 |+| 0x11f85ab97e05f067 |+| 0x1221a6fa11d8097e |+| 0x124af33aa5ad1399 |+| 0x12743f7b39850eb8 |+| 0x129d8bbbcd5ffadb |+| 0x12c6d7fc613dd802 |+| 0x12f0243cf51ea62d |+| 0x1319707d8902655c |+| 0x1342bcbe1ce9158f |+| 0x136c08feb0d2b6c6 |+| 0x1395553f44bf4901 |+| 0x13bea17fd8aecc40 |+| 0x13e7edc06ca14083 |+| done
private theorem cost_3_0 : Band 3 40 3 0 :=
  0xd8d9343c52d9939 |+| 0xd8959ca9e88b56b |+| 0xd85205177e6c2a1 |+| 0xd80e6d85147c0db |+| 0xd7cad5f2aabb019 |+| 0xd7873e60412905b |+| 0xd743a6cdd7c61a1 |+| 0xd7000f3b6e923eb |+| 0xd6bc77a9058d739 |+| 0xd678e0169cb7b8b |+| 0xd635488434110e1 |+| 0xd5f1b0f1cb9973b |+| 0xd5ae195f6350e99 |+| 0xd56a81ccfb376fb |+| 0xd526ea3a934d061 |+| 0xd4e352a82b91acb |+| 0xd49fbb15c405639 |+| 0xd45c23835ca82ab |+| 0xd4188bf0f57a021 |+| 0xd3d4f45e8e7ae9b |+| 0xd3915ccc27aae19 |+| 0xd34dc539c109e9b |+| 0xd30a2da75a98021 |+| 0xd2c69614f4552ab |+| 0xd282fe828e41639 |+| 0xd23f66f0285cacb |+| 0xd1fbcf5dc2a7061 |+| 0xd1b837cb5d206fb |+| 0xd174a038f7c8e99 |+| 0xd13108a692a073b |+| 0xd0ed71142da70e1 |+| 0xd0a9d981c8dcb8b |+| 0xd06641ef6441739 |+| 0xd022aa5cffd53eb |+| 0xcfdf12ca9b981a1 |+| 0xcf9b7b38378a05b |+| 0xcf57e3a5d3ab019 |+| done
private theorem cost_3_1 : Band 2 40 3 1 :=
  0xe969900a6614653 |+| 0xe925f877fa5537c |+| 0xf587bdf60eea7af |+| 0x101e9837423aece6 |+| 0x10e4b48f238a2321 |+| 0x11aad0e704dc4a60 |+| 0x1270ed3ee63162a3 |+| 0x13370996c7896bea |+| 0x13fd25eea8e46635 |+| 0x14c342468a425184 |+| 0x15895e9e6ba32dd7 |+| 0x164f7af64d06fb2e |+| 0x1715974e2e6db989 |+| 0x17dbb3a60fd768e8 |+| 0x18a1cffdf144094b |+| 0x1967ec55d2b39ab2 |+| 0x1a2e08adb4261d1d |+| 0x1af42505959b908c |+| 0x1bba415d7713f4ff |+| 0x1c805db5588f4a76 |+| 0x1d467a0d3a0d90f1 |+| 0x1e0c96651b8ec870 |+| 0x1ed2b2bcfd12f0f3 |+| 0x1f98cf14de9a0a7a |+| 0x205eeb6cc0241505 |+| 0x212507c4a1b11094 |+| 0x21eb241c8340fd27 |+| 0x22b1407464d3dabe |+| 0x23775ccc4669a959 |+| 0x243d7924280268f8 |+| 0x2503957c099e199b |+| 0x25c9b1d3eb3cbb42 |+| 0x268fce2bccde4ded |+| 0x2755ea83ae82d19c |+| 0x281c06db902a464f |+| 0x28e2233371d4ac06 |+| 0x29a83f8b538202c1 |+| 0x2a6e5be335324a80 |+| done
private theorem cost_4_0 : Band 4 38 4 0 :=
  0xd759e7ec3b66fab |+| 0xd7166236aa88a21 |+| 0xd6d2dc8119d959b |+| 0xd68f56cb8959219 |+| 0xd64bd115f907f9b |+| 0xd6084b6068e5e21 |+| 0xd5c4c5aad8f2dab |+| 0xd5813ff5492ee39 |+| 0xd53dba3fb999fcb |+| 0xd4fa348a2a34261 |+| 0xd4b6aed49afd5fb |+| 0xd473291f0bf5a99 |+| 0xd42fa3697d1d03b |+| 0xd3ec1db3ee736e1 |+| 0xd3a897fe5ff8e8b |+| 0xd3651248d1ad739 |+| 0xd3218c9343910eb |+| 0xd2de06ddb5a3ba1 |+| 0xd29a812827e575b |+| 0xd256fb729a56419 |+| 0xd21375bd0cf61db |+| 0xd1cff0077fc50a1 |+| 0xd18c6a51f2c306b |+| 0xd148e49c65f0139 |+| 0xd1055ee6d94c30b |+| 0xd0c1d9314cd75e1 |+| 0xd07e537bc0919bb |+| 0xd03acdc6347ae99 |+| 0xcff74810a89347b |+| 0xcfb3c25b1cdab61 |+| 0xcf703ca5915134b |+| 0xcf2cb6f005f6c39 |+| 0xcee9313a7acb62b |+| 0xcea5ab84efcf121 |+| done
private theorem cost_4_1 : Band 3 38 4 1 :=
  0x10092d875feb48c4 |+| 0x1004f521e8d1812f |+| 0x116cf09dbd3756a6 |+| 0x12d4ec1991a01d21 |+| 0x143ce795660bd4a0 |+| 0x15a4e3113a7a7d23 |+| 0x170cde8d0eec16aa |+| 0x1874da08e360a135 |+| 0x19dcd584b7d81cc4 |+| 0x1b44d1008c528957 |+| 0x1caccc7c60cfe6ee |+| 0x1e14c7f835503589 |+| 0x1f7cc37409d37528 |+| 0x20e4beefde59a5cb |+| 0x224cba6bb2e2c772 |+| 0x23b4b5e7876eda1d |+| 0x251cb1635bfdddcc |+| 0x2684acdf308fd27f |+| 0x27eca85b0524b836 |+| 0x2954a3d6d9bc8ef1 |+| 0x2abc9f52ae5756b0 |+| 0x2c249ace82f50f73 |+| 0x2d8c964a5795b93a |+| 0x2ef491c62c395405 |+| 0x305c8d4200dfdfd4 |+| 0x31c488bdd5895ca7 |+| 0x332c8439aa35ca7e |+| 0x34947fb57ee52959 |+| 0x35fc7b3153977938 |+| 0x376476ad284cba1b |+| 0x38cc7228fd04ec02 |+| 0x3a346da4d1c00eed |+| 0x3b9c6920a67e22dc |+| 0x3d04649c7b3f27cf |+| 0x3e6c601850031dc6 |+| done
private theorem cost_4_2 : Band 2 38 4 2 :=
  0x113aa660491d1a0b |+| 0x11366e16a45087b4 |+| 0x113235ccff856ddf |+| 0x13411e56901f7446 |+| 0x155006e020c82fc1 |+| 0x175eef69b17fa050 |+| 0x196dd7f34245c5f3 |+| 0x1b7cc07cd31aa0aa |+| 0x1d8ba90663fe3075 |+| 0x1f9a918ff4f07554 |+| 0x21a97a1985f16f47 |+| 0x23b862a317011e4e |+| 0x25c74b2ca81f8269 |+| 0x27d633b6394c9b98 |+| 0x29e51c3fca8869db |+| 0x2bf404c95bd2ed32 |+| 0x2e02ed52ed2c259d |+| 0x3011d5dc7e94131c |+| 0x3220be66100ab5af |+| 0x342fa6efa1900d56 |+| 0x363e8f7933241a11 |+| 0x384d7802c4c6dbe0 |+| 0x3a5c608c567852c3 |+| 0x3c6b4915e8387eba |+| 0x3e7a319f7a075fc5 |+| 0x40891a290be4f5e4 |+| 0x429802b29dd14117 |+| 0x44a6eb3c2fcc415e |+| 0x46b5d3c5c1d5f6b9 |+| 0x48c4bc4f53ee6128 |+| 0x4ad3a4d8e61580ab |+| 0x4ce28d62784b5542 |+| 0x4ef175ec0a8fdeed |+| 0x51005e759ce31dac |+| 0x530f46ff2f45117f |+| 0x551e2f88c1b5ba66 |+| done
private theorem cost_5_0 : Band 5 36 5 0 :=
  0xd5dc394c02d4de1 |+| 0xd598c3b6267b8db |+| 0xd5554e204a514d9 |+| 0xd511d88a6e561db |+| 0xd4ce62f49289fe1 |+| 0xd48aed5eb6eceeb |+| 0xd44777c8db7eef9 |+| 0xd4040233004000b |+| 0xd3c08c9d2530221 |+| 0xd37d17074a4f53b |+| 0xd339a1716f9d959 |+| 0xd2f62bdb951ae7b |+| 0xd2b2b645bac74a1 |+| 0xd26f40afe0a2bcb |+| 0xd22bcb1a06ad3f9 |+| 0xd1e855842ce6d2b |+| 0xd1a4dfee534f761 |+| 0xd1616a5879e729b |+| 0xd11df4c2a0aded9 |+| 0xd0da7f2cc7a3c1b |+| 0xd0970996eec8a61 |+| 0xd0539401161c9ab |+| 0xd0101e6b3d9f9f9 |+| 0xcfcca8d56551b4b |+| 0xcf89333f8d32da1 |+| 0xcf45bda9b5430fb |+| 0xcf024813dd82559 |+| 0xcebed27e05f0abb |+| 0xce7b5ce82e8e121 |+| 0xce37e752575a88b |+| 0xcdf471bc80560f9 |+| done
private theorem cost_5_1 : Band 4 36 5 1 :=
  0x121dbfebf36d4079 |+| 0x1219887e59a6f666 |+| 0x142363024eda9f61 |+| 0x162d3d8644113960 |+| 0x1837180a394ac463 |+| 0x1a40f28e2e87406a |+| 0x1c4acd1223c6ad75 |+| 0x1e54a79619090b84 |+| 0x205e821a0e4e5a97 |+| 0x22685c9e03969aae |+| 0x24723721f8e1cbc9 |+| 0x267c11a5ee2fede8 |+| 0x2885ec29e381010b |+| 0x2a8fc6add8d50532 |+| 0x2c99a131ce2bfa5d |+| 0x2ea37bb5c385e08c |+| 0x30ad5639b8e2b7bf |+| 0x32b730bdae427ff6 |+| 0x34c10b41a3a53931 |+| 0x36cae5c5990ae370 |+| 0x38d4c0498e737eb3 |+| 0x3ade9acd83df0afa |+| 0x3ce87551794d8845 |+| 0x3ef24fd56ebef694 |+| 0x40fc2a59643355e7 |+| 0x430604dd59aaa63e |+| 0x450fdf614f24e799 |+| 0x4719b9e544a219f8 |+| 0x492394693a223d5b |+| 0x4b2d6eed2fa551c2 |+| 0x4d374971252b572d |+| 0x4f4123f51ab44d9c |+| done
private theorem cost_5_2 : Band 3 36 5 2 :=
  0x15cc94e3f15ee3ae |+| 0x15c85d9229e5ced9 |+| 0x15c42640626e3286 |+| 0x1962abe05b5a2381 |+| 0x1d0131805454c990 |+| 0x209fb7204d5e24b3 |+| 0x243e3cc0467634ea |+| 0x27dcc2603f9cfa35 |+| 0x2b7b480038d27494 |+| 0x2f19cda03216a407 |+| 0x32b853402b69888e |+| 0x3656d8e024cb2229 |+| 0x39f55e801e3b70d8 |+| 0x3d93e42017ba749b |+| 0x413269c011482d72 |+| 0x44d0ef600ae49b5d |+| 0x486f7500048fbe5c |+| 0x4c0dfa9ffe49966f |+| 0x4fac803ff8122396 |+| 0x534b05dff1e965d1 |+| 0x56e98b7febcf5d20 |+| 0x5a88111fe5c40983 |+| 0x5e2696bfdfc76afa |+| 0x61c51c5fd9d98185 |+| 0x6563a1ffd3fa4d24 |+| 0x6902279fce29cdd7 |+| 0x6ca0ad3fc868039e |+| 0x703f32dfc2b4ee79 |+| 0x73ddb87fbd108e68 |+| 0x777c3e1fb77ae36b |+| 0x7b1ac3bfb1f3ed82 |+| 0x7eb9495fac7bacad |+| 0x8257ceffa71220ec |+| done
private theorem cost_6_0 : Band 6 33 6 0 :=
  0xd45d9cec70d651b |+| 0xd41a39336dece59 |+| 0xd3d6d57a6b3289b |+| 0xd39371c168a73e1 |+| 0xd3500e08664b02b |+| 0xd30caa4f641dd79 |+| 0xd2c94696621fbcb |+| 0xd285e2dd6050b21 |+| 0xd2427f245eb0b7b |+| 0xd1ff1b6b5d3fcd9 |+| 0xd1bbb7b25bfdf3b |+| 0xd17853f95aeb2a1 |+| 0xd134f0405a0770b |+| 0xd0f18c875952c79 |+| 0xd0ae28ce58cd2eb |+| 0xd06ac5155876a61 |+| 0xd027615c584f2db |+| 0xcfe3fda35856c59 |+| 0xcfa099ea588d6db |+| 0xcf5d363158f3261 |+| 0xcf19d2785987eeb |+| 0xced66ebf5a4bc79 |+| 0xce930b065b3eb0b |+| 0xce4fa74d5c60aa1 |+| 0xce0c43945db1b3b |+| 0xcdc8dfdb5f31cd9 |+| 0xcd857c2260e0f7b |+| done
private theorem cost_6_1 : Band 5 33 6 1 :=
  0x14d41b7e005989b2 |+| 0x14cfe52416356ae1 |+| 0x177b9ecbfe859520 |+| 0x1a275873e6d8b063 |+| 0x1cd3121bcf2ebcaa |+| 0x1f7ecbc3b787b9f5 |+| 0x222a856b9fe3a844 |+| 0x24d63f1388428797 |+| 0x2781f8bb70a457ee |+| 0x2a2db26359091949 |+| 0x2cd96c0b4170cba8 |+| 0x2f8525b329db6f0b |+| 0x3230df5b12490372 |+| 0x34dc9902fab988dd |+| 0x378852aae32cff4c |+| 0x3a340c52cba366bf |+| 0x3cdfc5fab41cbf36 |+| 0x3f8b7fa29c9908b1 |+| 0x4237394a85184330 |+| 0x44e2f2f26d9a6eb3 |+| 0x478eac9a561f8b3a |+| 0x4a3a66423ea798c5 |+| 0x4ce61fea27329754 |+| 0x4f91d9920fc086e7 |+| 0x523d9339f851677e |+| 0x54e94ce1e0e53919 |+| 0x57950689c97bfbb8 |+| 0x5a40c031b215af5b |+| done
private theorem cost_6_2 : Band 4 33 6 2 :=
  0x1bfd31791d290565 |+| 0x1bf8fb3b05521bd2 |+| 0x1bf4c4fced7caac1 |+| 0x2127f6bff4135210 |+| 0x265b2882fab8ae73 |+| 0x2b8e5a46016cbfea |+| 0x30c18c09082f8675 |+| 0x35f4bdcc0f010214 |+| 0x3b27ef8f15e132c7 |+| 0x405b21521cd0188e |+| 0x458e531523cdb369 |+| 0x4ac184d82ada0358 |+| 0x4ff4b69b31f5085b |+| 0x5527e85e391ec272 |+| 0x5a5b1a214057319d |+| 0x5f8e4be4479e55dc |+| 0x64c17da74ef42f2f |+| 0x69f4af6a5658bd96 |+| 0x6f27e12d5dcc0111 |+| 0x745b12f0654df9a0 |+| 0x798e44b36cdea743 |+| 0x7ec17676747e09fa |+| 0x83f4a8397c2c21c5 |+| 0x8927d9fc83e8eea4 |+| 0x8e5b0bbf8bb47097 |+| 0x938e3d82938ea79e |+| 0x98c16f459b7793b9 |+| 0x9df4a108a36f34e8 |+| 0xa327d2cbab758b2b |+| done
private theorem cost_6_3 : Band 3 33 6 3 :=
  0x1dd597b0b3b280af |+| 0x1dd1618e6e28cc5a |+| 0x1dcd2b6c28a09087 |+| 0x1dc8f549e319cd36 |+| 0x23a314f939138c53 |+| 0x297d34a88f3388a4 |+| 0x2f575457e579c229 |+| 0x353174073be638e2 |+| 0x3b0b93b69278eccf |+| 0x40e5b365e931ddf0 |+| 0x46bfd31540110c45 |+| 0x4c99f2c4971677ce |+| 0x52741273ee42208b |+| 0x584e32234594067c |+| 0x5e2851d29d0c29a1 |+| 0x64027181f4aa89fa |+| 0x69dc91314c6f2787 |+| 0x6fb6b0e0a45a0248 |+| 0x7590d08ffc6b1a3d |+| 0x7b6af03f54a26f66 |+| 0x81450feead0001c3 |+| 0x871f2f9e0583d154 |+| 0x8cf94f4d5e2dde19 |+| 0x92d36efcb6fe2812 |+| 0x98ad8eac0ff4af3f |+| 0x9e87ae5b691173a0 |+| 0xa461ce0ac2547535 |+| 0xaa3bedba1bbdb3fe |+| 0xb0160d69754d2ffb |+| 0xb5f02d18cf02e92c |+| done
private theorem cost_7_0 : Band 7 30 7 0 :=
  0xd2bc7635a47a699 |+| 0xd27924597b00e1b |+| 0xd235d27d51b66a1 |+| 0xd1f280a1289b02b |+| 0xd1af2ec4ffaeab9 |+| 0xd16bdce8d6f164b |+| 0xd1288b0cae632e1 |+| 0xd0e53930860407b |+| 0xd0a1e7545dd3f19 |+| 0xd05e957835d2ebb |+| 0xd01b439c0e00f61 |+| 0xcfd7f1bfe65e10b |+| 0xcf949fe3beea3b9 |+| 0xcf514e0797a576b |+| 0xcf0dfc2b708fc21 |+| 0xcecaaa4f49a91db |+| 0xce87587322f1899 |+| 0xce440696fc6905b |+| 0xce00b4bad60f921 |+| 0xcdbd62deafe52eb |+| 0xcd7a110289e9db9 |+| 0xcd36bf26641d98b |+| 0xccf36d4a3e80661 |+| done
private theorem cost_7_1 : Band 6 30 7 1 :=
  0x182c6ef130b95daf |+| 0x1828398f23e8bc60 |+| 0x1b75d23f2d06ba23 |+| 0x1ec36aef3627a8ea |+| 0x2211039f3f4b88b5 |+| 0x255e9c4f48725984 |+| 0x28ac34ff519c1b57 |+| 0x2bf9cdaf5ac8ce2e |+| 0x2f47665f63f87209 |+| 0x3294ff0f6d2b06e8 |+| 0x35e297bf76608ccb |+| 0x3930306f7f9903b2 |+| 0x3c7dc91f88d46b9d |+| 0x3fcb61cf9212c48c |+| 0x4318fa7f9b540e7f |+| 0x4666932fa4984976 |+| 0x49b42bdfaddf7571 |+| 0x4d01c48fb7299270 |+| 0x504f5d3fc076a073 |+| 0x539cf5efc9c69f7a |+| 0x56ea8e9fd3198f85 |+| 0x5a38274fdc6f7094 |+| 0x5d85bfffe5c842a7 |+| 0x60d358afef2405be |+| done
private theorem cost_7_2 : Band 5 30 7 2 :=
  0x23c298eb3d795170 |+| 0x23be63a502f5e55f |+| 0x23ba2e5ec873f1d0 |+| 0x2a820c290a66a1b3 |+| 0x3149e9f34c6806aa |+| 0x3811c7bd8e7820b5 |+| 0x3ed9a587d096efd4 |+| 0x45a1835212c47407 |+| 0x4c69611c5500ad4e |+| 0x53313ee6974b9ba9 |+| 0x59f91cb0d9a53f18 |+| 0x60c0fa7b1c0d979b |+| 0x6788d8455e84a532 |+| 0x6e50b60fa10a67dd |+| 0x751893d9e39edf9c |+| 0x7be071a426420c6f |+| 0x82a84f6e68f3ee56 |+| 0x89702d38abb48551 |+| 0x90380b02ee83d160 |+| 0x96ffe8cd3161d283 |+| 0x9dc7c697744e88ba |+| 0xa48fa461b749f405 |+| 0xab57822bfa541464 |+| 0xb21f5ff63d6ce9d7 |+| 0xb8e73dc08094745e |+| done
private theorem cost_7_3 : Band 4 30 7 3 :=
  0x29061adac092db06 |+| 0x2901e5b0585ca433 |+| 0x28fdb085f027e5e2 |+| 0x28f97b5b87f4a013 |+| 0x31560571507516e4 |+| 0x39b28f87191bcae9 |+| 0x420f199ce1e8bc22 |+| 0x4a6ba3b2aadbea8f |+| 0x52c82dc873f55630 |+| 0x5b24b7de3d34ff05 |+| 0x638141f4069ae50e |+| 0x6bddcc09d027084b |+| 0x743a561f99d968bc |+| 0x7c96e03563b20661 |+| 0x84f36a4b2db0e13a |+| 0x8d4ff460f7d5f947 |+| 0x95ac7e76c2214e88 |+| 0x9e09088c8c92e0fd |+| 0xa66592a2572ab0a6 |+| 0xaec21cb821e8bd83 |+| 0xb71ea6cdeccd0794 |+| 0xbf7b30e3b7d78ed9 |+| 0xc7d7baf983085352 |+| 0xd034450f4e5f54ff |+| 0xd890cf2519dc93e0 |+| 0xe0ed593ae5800ff5 |+| done
private theorem cost_8_0 : Band 8 26 8 0 :=
  0xd13e5b9e08b771b |+| 0xd0fb1b9eb8adce1 |+| 0xd0b7db9f68d33ab |+| 0xd0749ba01927b79 |+| 0xd0315ba0c9ab44b |+| 0xcfee1ba17a5de21 |+| 0xcfaadba22b3f8fb |+| 0xcf679ba2dc504d9 |+| 0xcf245ba38d901bb |+| 0xcee11ba43efefa1 |+| 0xce9ddba4f09ce8b |+| 0xce5a9ba5a269e79 |+| 0xce175ba65465f6b |+| 0xcdd41ba70691161 |+| 0xcd90dba7b8eb45b |+| 0xcd4d9ba86b74859 |+| 0xcd0a5ba91e2cd5b |+| 0xccc71ba9d114361 |+| done
private theorem cost_8_1 : Band 7 26 8 1 :=
  0x1c26918e9107edb0 |+| 0x1c225d4033d977a3 |+| 0x2011d5143013f6aa |+| 0x24014ce82c5166b5 |+| 0x27f0c4bc2891c7c4 |+| 0x2be03c9024d519d7 |+| 0x2fcfb464211b5cee |+| 0x33bf2c381d649109 |+| 0x37aea40c19b0b628 |+| 0x3b9e1be015ffcc4b |+| 0x3f8d93b41251d372 |+| 0x437d0b880ea6cb9d |+| 0x476c835c0afeb4cc |+| 0x4b5bfb3007598eff |+| 0x4f4b730403b75a36 |+| 0x533aead800181671 |+| 0x572a62abfc7bc3b0 |+| 0x5b19da7ff8e261f3 |+| 0x5f095253f54bf13a |+| done
private theorem cost_8_2 : Band 6 26 8 2 :=
  0x2d1c9689f1c2240f |+| 0x2d18625766e0e340 |+| 0x2d142e24dc011af3 |+| 0x3570b8122b9e812a |+| 0x3dcd41ff7b4a9c75 |+| 0x4629cbeccb056cd4 |+| 0x4e8655da1acef247 |+| 0x56e2dfc76aa72cce |+| 0x5f3f69b4ba8e1c69 |+| 0x679bf3a20a83c118 |+| 0x6ff87d8f5a881adb |+| 0x7855077caa9b29b2 |+| 0x80b19169fabced9d |+| 0x890e1b574aed669c |+| 0x916aa5449b2c94af |+| 0x99c72f31eb7a77d6 |+| 0xa223b91f3bd71011 |+| 0xaa80430c8c425d60 |+| 0xb2dcccf9dcbc5fc3 |+| 0xbb3956e72d45173a |+| done
private theorem cost_8_3 : Band 5 26 8 3 :=
  0x36cd28572e3a7891 |+| 0x36c8f44075a66d00 |+| 0x36c4c029bd13d9f1 |+| 0x36c08c130482bf64 |+| 0x41a48f9be4e2b9a9 |+| 0x4c889324c568f122 |+| 0x576c96ada61565cf |+| 0x62509a3686e817b0 |+| 0x6d349dbf67e106c5 |+| 0x7818a1484900330e |+| 0x82fca4d12a459c8b |+| 0x8de0a85a0bb1433c |+| 0x98c4abe2ed432721 |+| 0xa3a8af6bcefb483a |+| 0xae8cb2f4b0d9a687 |+| 0xb970b67d92de4208 |+| 0xc454ba0675091abd |+| 0xcf38bd8f575a30a6 |+| 0xda1cc11839d183c3 |+| 0xe500c4a11c6f1414 |+| 0xefe4c829ff32e199 |+| done
private theorem cost_8_4 : Band 4 26 8 4 :=
  0x394c7ea4fdc667e3 |+| 0x39484aaa177f9190 |+| 0x394416af313a33bf |+| 0x393fe2b44af64e70 |+| 0x393baeb964b3e1a3 |+| 0x44c6a149db75eb3a |+| 0x505193da52817e35 |+| 0x5bdc866ac9d69a94 |+| 0x676778fb41754057 |+| 0x72f26b8bb95d6f7e |+| 0x7e7d5e1c318f2809 |+| 0x8a0850acaa0a69f8 |+| 0x9593433d22cf354b |+| 0xa11e35cd9bdd8a02 |+| 0xaca9285e1535681d |+| 0xb8341aee8ed6cf9c |+| 0xc3bf0d7f08c1c07f |+| 0xcf4a000f82f63ac6 |+| 0xdad4f29ffd743e71 |+| 0xe65fe530783bcb80 |+| 0xf1ead7c0f34ce1f3 |+| 0xfd75ca516ea781ca |+| done
private theorem cost_9_0 : Band 9 21 9 0 :=
  0xcf9db6af32971e1 |+| 0xcf5a888cbbfd5eb |+| 0xcf175a6a4592af9 |+| 0xced42c47cf5710b |+| 0xce90fe25594a821 |+| 0xce4dd002e36d03b |+| 0xce0aa1e06dbe959 |+| 0xcdc773bdf83f37b |+| 0xcd84459b82eeea1 |+| 0xcd4117790dcdacb |+| 0xccfde95698db7f9 |+| 0xccbabb34241862b |+| done
private theorem cost_9_1 : Band 8 21 9 1 :=
  0x20c0698ca3362af5 |+| 0x20bc3651f5a9e02a |+| 0x254d8d49e500e075 |+| 0x29dee441d45ad1c4 |+| 0x2e703b39c3b7b417 |+| 0x33019231b317876e |+| 0x3792e929a27a4bc9 |+| 0x3c24402191e00128 |+| 0x40b597198148a78b |+| 0x4546ee1170b43ef2 |+| 0x49d845096022c75d |+| 0x4e699c014f9440cc |+| 0x52faf2f93f08ab3f |+| done
private theorem cost_9_2 : Band 7 21 9 2 :=
  0x380b5908e40cb682 |+| 0x380725ce367ef335 |+| 0x3802f29388f2a86a |+| 0x41f4288813ec1735 |+| 0x4be55e7c9ef43b14 |+| 0x55d694712a0b1407 |+| 0x5fc7ca65b530a20e |+| 0x69b9005a4064e529 |+| 0x73aa364ecba7dd58 |+| 0x7d9b6c4356f98a9b |+| 0x878ca237e259ecf2 |+| 0x917dd82c6dc9045d |+| 0x9b6f0e20f946d0dc |+| 0xa560441584d3526f |+| done
private theorem cost_9_3 : Band 6 21 9 3 :=
  0x471bce009a9d0d90 |+| 0x47179ae1bf5c7f81 |+| 0x471367c2e41d69f4 |+| 0x470f34a408dfcce9 |+| 0x547ab1842ed09ce2 |+| 0x61e62e6454e7aa0f |+| 0x6f51ab447b24f470 |+| 0x7cbd2824a1887c05 |+| 0x8a28a504c81240ce |+| 0x979421e4eec242cb |+| 0xa4ff9ec5159881fc |+| 0xb26b1ba53c94fe61 |+| 0xbfd6988563b7b7fa |+| 0xcd4215658b00aec7 |+| 0xdaad9245b26fe2c8 |+| done
private theorem cost_9_4 : Band 5 21 9 4 :=
  0x4df4005f67b4f0b2 |+| 0x4defcd5c5ec197e1 |+| 0x4deb9a5955cfb792 |+| 0x4de767564cdf4fc5 |+| 0x4de3345343f0607a |+| 0x5ce35eeb271486f5 |+| 0x6be389830a8236d4 |+| 0x7ae3b41aee397017 |+| 0x89e3deb2d23a32be |+| 0x98e4094ab6847ec9 |+| 0xa7e433e29b185438 |+| 0xb6e45e7a7ff5b30b |+| 0xc5e48912651c9b42 |+| 0xd4e4b3aa4a8d0cdd |+| 0xe3e4de42304707dc |+| 0xf2e508da164a8c3f |+| done
private theorem cost_10_0 : Band 10 13 10 0 :=
  0xce201ddf8d0fbab |+| 0xcddd0199efe5df9 |+| 0xcd99e55452eb14b |+| done
private theorem cost_10_1 : Band 9 13 10 1 :=
  0x25fe5052cdf37a3e |+| 0x25fa1e2bd0095ab5 |+| 0x2b2d5447b27cdc44 |+| 0x30608a6394f34ed7 |+| done
private theorem cost_10_2 : Band 8 13 10 2 :=
  0x448eb7b120d43a09 |+| 0x448a858a22e8a1fe |+| 0x4486536324fe8275 |+| 0x500c357abda2a794 |+| 0x5b921792565581c7 |+| done
private theorem cost_10_3 : Band 7 13 10 3 :=
  0x59f1d726a52cf643 |+| 0x59eda51b798e9376 |+| 0x59e973104df1a92b |+| 0x59e5410522563762 |+| 0x69d8375860268acf |+| 0x79cb2dab9e1d1b70 |+| done
private theorem cost_10_4 : Band 6 13 10 4 :=
  0x6629e8fdff503fe5 |+| 0x6625b70ea5ff1256 |+| 0x6621851f4caf5d49 |+| 0x661d532ff36120be |+| 0x661921409a145cb5 |+| 0x789392ec8ef36bd4 |+| 0x8b0e0498841c0457 |+| done
private theorem cost_10_5 : Band 5 13 10 5 :=
  0x6950332d43eb8953 |+| 0x694c0159bce79102 |+| 0x6947cf8635e51133 |+| 0x69439db2aee409e6 |+| 0x693f6bdf27e47b1b |+| 0x693b3a0ba0e664d2 |+| 0x7c5c9c2b62deb8ef |+| 0x8f7dfe4b254fa6b0 |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 10) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 18263726314968547786 := by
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
