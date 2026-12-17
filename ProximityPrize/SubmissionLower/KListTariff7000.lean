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
    (hv : 48156 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

private theorem cutoff_0 : (gap A + 2) * Gq ⟨47, 0, 0⟩ < donorMargin := by
  refine excluded (n := 133) (v := 283423483217) (cofactor_zero 47) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨45, 1, 0⟩ < donorMargin := by
  refine excluded (n := 138) (v := 287194009858) (cofactor_index 45 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨44, 2, 0⟩ < donorMargin := by
  refine excluded (n := 142) (v := 284185164683) (cofactor_index 44 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨42, 3, 0⟩ < donorMargin := by
  refine excluded (n := 148) (v := 286572569506) (cofactor_index 42 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨41, 4, 0⟩ < donorMargin := by
  refine excluded (n := 152) (v := 282003551551) (cofactor_index 41 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨39, 5, 0⟩ < donorMargin := by
  refine excluded (n := 160) (v := 282296364535) (cofactor_index 39 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨36, 6, 0⟩ < donorMargin := by
  refine excluded (n := 173) (v := 286725456514) (cofactor_index 36 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨34, 7, 0⟩ < donorMargin := by
  refine excluded (n := 183) (v := 283219195341) (cofactor_index 34 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨30, 8, 0⟩ < donorMargin := by
  refine excluded (n := 208) (v := 286595427451) (cofactor_index 30 8 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_9 : (gap A + 2) * Gq ⟨26, 9, 0⟩ < donorMargin := by
  refine excluded (n := 217) (v := 283846386610) (cofactor_index 26 9 (by decide)) ?_ (by decide)
  decide +kernel

private theorem cutoff_10 : (gap A + 2) * Gq ⟨19, 10, 0⟩ < donorMargin := by
  refine excluded (n := 195) (v := 285674657450) (cofactor_index 19 10 (by decide)) ?_ (by decide)
  decide +kernel

private theorem cutoff_11 : (gap A + 2) * Gq ⟨10, 11, 0⟩ < donorMargin := by
  refine excluded (n := 178) (v := 287227078683) (cofactor_index 10 11 (by decide)) ?_ (by decide)
  decide +kernel

private theorem cutoff_12 : (gap A + 2) * Gq ⟨6, 12, 0⟩ < donorMargin := by
  refine excluded (n := 163) (v := 273583529280) (cofactor_index 6 12 (by decide)) ?_ (by decide)
  decide +kernel

private def cutoff : ℕ → ℕ
  | 0 => 47
  | 1 => 45
  | 2 => 44
  | 3 => 42
  | 4 => 41
  | 5 => 39
  | 6 => 36
  | 7 => 34
  | 8 => 30
  | 9 => 26
  | 10 => 19
  | _ => 10

private theorem reject {a : Jn}
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (dNb hp hB hJ (Nat.zero_le a.C))))

private theorem limits {b j c : ℕ}
    (capacity : 0 < b → donorMargin ≤ (gap A + 2) * Gq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 11 ∧ b < cutoff j := by
  have hj : j ≤ 11 := by
    by_contra! h
    exact reject (a := ⟨b, j, c⟩) capacity (by decide : 0 < 6)
      (show 6 ≤ b by omega) (show 12 ≤ j by omega) cutoff_12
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
  have hp : 0 < cutoff j := by interval_cases j <;> decide
  exact ⟨hj, Nat.lt_of_not_ge fun hb => reject (a := ⟨b, j, c⟩) capacity hp hb le_rfl hc⟩

def lowFee (s : Source) : ℕ := errors A * R₁ s + gap A * H s ^ 2
def regularFee (s : Source) : ℕ := errors A * (2 * R₂ s) + gap A * s.B
def commonFee (a : Jn) : ℕ :=
  lowFee (tariffShape a) + if a.C = 0 then 0 else regularFee (tariffShape a)

def offCommonFee (a : Jn) : ℕ :=
  errors A * properDegree a + gap A * componentCap a

private theorem exact_chart :
    chartCaps = ⟨50068168, 15335017, 6946632⟩ := by
  have ha : a₀ small = 50068168 := rfl
  have hd : D small = 15335017 := rfl
  have he : e small = 6946632 := by
    have hx : t * (small.C - 1) + k - 2 = 6946632 := rfl
    have hy : D small / 2 = 7667508 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 642629413359313746 := by decide +kernel

private def fee (r n : ℕ) := 82919 * r + 48154 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨50068168, 15335017, 6946632⟩) (componentCap a) + 642629413359313746

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82919 := rfl
  have hgap : gap A = 48154 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 23164035562887156802

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 23164035562887156802)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 47 0 0 :=
  0x11599f4b8e599999 |+| 0x1155103536f7acfb |+| 0x1150811edf973891 |+| 0x114bf21a3ec9aa6d |+| 0x114763159dff0cb1 |+| 0x1142d410fd375f5d |+| 0x113e450c5c72a271 |+| 0x1139b607bbb0d5ed |+| 0x113527031af1f9d1 |+| 0x113097fe7a360e1d |+| 0x112c08f9d97d12d1 |+| 0x112779f538c707ed |+| 0x1122eaf09813ed71 |+| 0x111e5bebf763c35d |+| 0x1119cce756b689b1 |+| 0x11153de2b60c406d |+| 0x1110aede1564e791 |+| 0x110c1fd974c07f1d |+| 0x110790d4d41f0711 |+| 0x110301d033807f6d |+| 0x10fe72cb92e4e831 |+| 0x10f9e3c6f24c415d |+| 0x10f554c251b68af1 |+| 0x10f0c5bdb123c4ed |+| 0x10ec36b91093ef51 |+| 0x10e7a7b470070a1d |+| 0x10e318afcf7d1551 |+| 0x10de89ab2ef610ed |+| 0x10d9faa68e71fcf1 |+| 0x10d56ba1edf0d95d |+| 0x10d0dc9d4d72a631 |+| 0x10cc4d98acf7636d |+| 0x10c7be940c7f1111 |+| 0x10c32f8f6c09af1d |+| 0x10bea08acb973d91 |+| 0x10ba11862b27bc6d |+| 0x10b582818abb2bb1 |+| 0x10b0f37cea518b5d |+| 0x10ac647849eadb71 |+| 0x10a7d573a9871bed |+| 0x10a3466f09264cd1 |+| 0x109eb76a68c86e1d |+| 0x109a2865c86d7fd1 |+| 0x10959961281581ed |+| 0x10910a5c87c07471 |+| 0x108c7b57e76e575d |+| 0x1087ec53471f2ab1 |+| done
private theorem cost_1_0 : Band 1 45 1 0 :=
  0x113fa8fd3e0eb1a5 |+| 0x113b1af32028a12b |+| 0x11368cfab8d576f7 |+| 0x1131ff0251853d2b |+| 0x112d7109ea37f3c7 |+| 0x1128e31182ed9acb |+| 0x112455191ba63237 |+| 0x111fc720b461ba0b |+| 0x111b39284d203247 |+| 0x1116ab2fe5e19aeb |+| 0x11121d377ea5f3f7 |+| 0x110d8f3f176d3d6b |+| 0x11090146b0377747 |+| 0x1104734e4904a18b |+| 0x10ffe555e1d4bc37 |+| 0x10fb575d7aa7c74b |+| 0x10f6c965137dc2c7 |+| 0x10f23b6cac56aeab |+| 0x10edad7445328af7 |+| 0x10e91f7bde1157ab |+| 0x10e4918376f314c7 |+| 0x10e0038b0fd7c24b |+| 0x10db7592a8bf6037 |+| 0x10d6e79a41a9ee8b |+| 0x10d259a1da976d47 |+| 0x10cdcba97387dc6b |+| 0x10c93db10c7b3bf7 |+| 0x10c4afb8a5718beb |+| 0x10c021c03e6acc47 |+| 0x10bb93c7d766fd0b |+| 0x10b705cf70661e37 |+| 0x10b277d709682fcb |+| 0x10ade9dea26d31c7 |+| 0x10a95be63b75242b |+| 0x10a4cdedd48006f7 |+| 0x10a03ff56d8dda2b |+| 0x109bb1fd069e9dc7 |+| 0x109724049fb251cb |+| 0x1092960c38c8f637 |+| 0x108e0813d1e28b0b |+| 0x10897a1b6aff1047 |+| 0x1084ec23041e85eb |+| 0x10805e2a9d40ebf7 |+| 0x107bd0323666426b |+| done
private theorem cost_2_0 : Band 2 44 2 0 :=
  0x1125956f6b4daa44 |+| 0x1121089f131d8bcf |+| 0x111c7bcebaf05dc2 |+| 0x1117eefe62c6201d |+| 0x1113622e0a9ed2e0 |+| 0x110ed55db27a760b |+| 0x110a488d5a59099e |+| 0x1105bbbd023a8d99 |+| 0x11012eecaa1f01fc |+| 0x10fca21c520666c7 |+| 0x10f8154bf9f0bbfa |+| 0x10f3887ba1de0195 |+| 0x10eefbab49ce3798 |+| 0x10ea6edaf1c15e03 |+| 0x10e5e20a99b774d6 |+| 0x10e1553a41b07c11 |+| 0x10dcc869e9ac73b4 |+| 0x10d83b9991ab5bbf |+| 0x10d3aec939ad3432 |+| 0x10cf21f8e1b1fd0d |+| 0x10ca952889b9b650 |+| 0x10c6085831c45ffb |+| 0x10c17b87d9d1fa0e |+| 0x10bceeb781e28489 |+| 0x10b861e729f5ff6c |+| 0x10b3d516d20c6ab7 |+| 0x10af48467a25c66a |+| 0x10aabb7622421285 |+| 0x10a62ea5ca614f08 |+| 0x10a1a1d572837bf3 |+| 0x109d15051aa89946 |+| 0x10988834c2d0a701 |+| 0x1093fb646afba524 |+| 0x108f6e94132993af |+| 0x108ae1c3bb5a72a2 |+| 0x108654f3638e41fd |+| 0x1081c8230bc501c0 |+| 0x107d3b52b3feb1eb |+| 0x1078ae825c3b527e |+| 0x107421b2047ae379 |+| 0x106f94e1acbd64dc |+| 0x106b08115502d6a7 |+| done
private theorem cost_2_1 : Band 1 44 2 1 :=
  0x114b4eecda666574 |+| 0x1146c226a14c0888 |+| 0x116fc18df654bb40 |+| 0x1198c0f54b605e60 |+| 0x11c1c05ca06ef1e8 |+| 0x11eabfc3f58075d8 |+| 0x1213bf2b4a94ea30 |+| 0x123cbe929fac4ef0 |+| 0x1265bdf9f4c6a418 |+| 0x128ebd6149e3e9a8 |+| 0x12b7bcc89f041fa0 |+| 0x12e0bc2ff4274600 |+| 0x1309bb97494d5cc8 |+| 0x1332bafe9e7663f8 |+| 0x135bba65f3a25b90 |+| 0x1384b9cd48d14390 |+| 0x13adb9349e031bf8 |+| 0x13d6b89bf337e4c8 |+| 0x13ffb803486f9e00 |+| 0x1428b76a9daa47a0 |+| 0x1451b6d1f2e7e1a8 |+| 0x147ab63948286c18 |+| 0x14a3b5a09d6be6f0 |+| 0x14ccb507f2b25230 |+| 0x14f5b46f47fbadd8 |+| 0x151eb3d69d47f9e8 |+| 0x1547b33df2973660 |+| 0x1570b2a547e96340 |+| 0x1599b20c9d3e8088 |+| 0x15c2b173f2968e38 |+| 0x15ebb0db47f18c50 |+| 0x1614b0429d4f7ad0 |+| 0x163dafa9f2b059b8 |+| 0x1666af1148142908 |+| 0x168fae789d7ae8c0 |+| 0x16b8addff2e498e0 |+| 0x16e1ad4748513968 |+| 0x170aacae9dc0ca58 |+| 0x1733ac15f3334bb0 |+| 0x175cab7d48a8bd70 |+| 0x1785aae49e211f98 |+| 0x17aeaa4bf39c7228 |+| 0x17d7a9b3491ab520 |+| done
private theorem cost_3_0 : Band 3 42 3 0 :=
  0x110ba48e4e628d75 |+| 0x110718d44edb1c52 |+| 0x11028d1a4f569b97 |+| 0x10fe01604fd50b44 |+| 0x10f975a650566b59 |+| 0x10f4e9ec50dabbd6 |+| 0x10f05e325161fcbb |+| 0x10ebd27851ec2e08 |+| 0x10e746be52794fbd |+| 0x10e2bb04530961da |+| 0x10de2f4a539c645f |+| 0x10d9a3905432574c |+| 0x10d517d654cb3aa1 |+| 0x10d08c1c55670e5e |+| 0x10cc00625605d283 |+| 0x10c774a856a78710 |+| 0x10c2e8ee574c2c05 |+| 0x10be5d3457f3c162 |+| 0x10b9d17a589e4727 |+| 0x10b545c0594bbd54 |+| 0x10b0ba0659fc23e9 |+| 0x10ac2e4c5aaf7ae6 |+| 0x10a7a2925b65c24b |+| 0x10a316d85c1efa18 |+| 0x109e8b1e5cdb224d |+| 0x1099ff645d9a3aea |+| 0x109573aa5e5c43ef |+| 0x1090e7f05f213d5c |+| 0x108c5c365fe92731 |+| 0x1087d07c60b4016e |+| 0x108344c26181cc13 |+| 0x107eb90862528720 |+| 0x107a2d4e63263295 |+| 0x1075a19463fcce72 |+| 0x107115da64d65ab7 |+| 0x106c8a2065b2d764 |+| 0x1067fe6666924479 |+| 0x106372ac6774a1f6 |+| 0x105ee6f26859efdb |+| done
private theorem cost_3_1 : Band 2 42 3 1 :=
  0x12151bf6ad975911 |+| 0x1210903cadf8d849 |+| 0x12d672b37309cb07 |+| 0x139c552a381dae2d |+| 0x146237a0fd3481bb |+| 0x15281a17c24e45b1 |+| 0x15edfc8e876afa0f |+| 0x16b3df054c8a9ed5 |+| 0x1779c17c11ad3403 |+| 0x183fa3f2d6d2b999 |+| 0x190586699bfb2f97 |+| 0x19cb68e0612695fd |+| 0x1a914b572654eccb |+| 0x1b572dcdeb863401 |+| 0x1c1d1044b0ba6b9f |+| 0x1ce2f2bb75f193a5 |+| 0x1da8d5323b2bac13 |+| 0x1e6eb7a90068b4e9 |+| 0x1f349a1fc5a8ae27 |+| 0x1ffa7c968aeb97cd |+| 0x20c05f0d503171db |+| 0x21864184157a3c51 |+| 0x224c23fadac5f72f |+| 0x23120671a014a275 |+| 0x23d7e8e865663e23 |+| 0x249dcb5f2abaca39 |+| 0x2563add5f01246b7 |+| 0x2629904cb56cb39d |+| 0x26ef72c37aca10eb |+| 0x27b5553a402a5ea1 |+| 0x287b37b1058d9cbf |+| 0x29411a27caf3cb45 |+| 0x2a06fc9e905cea33 |+| 0x2accdf1555c8f989 |+| 0x2b92c18c1b37f947 |+| 0x2c58a402e0a9e96d |+| 0x2d1e8679a61ec9fb |+| 0x2de468f06b969af1 |+| 0x2eaa4b6731115c4f |+| 0x2f702dddf68f0e15 |+| done
private theorem cost_4_0 : Band 4 41 4 0 :=
  0x10f19cf8d2470367 |+| 0x10ed12710110e765 |+| 0x10e887e92fddbbcb |+| 0x10e3fd615ead8099 |+| 0x10df72d98d8035cf |+| 0x10dae851bc55db6d |+| 0x10d65dc9eb2e7173 |+| 0x10d1d3421a09f7e1 |+| 0x10cd48ba48e86eb7 |+| 0x10c8be3277c9d5f5 |+| 0x10c433aaa6ae2d9b |+| 0x10bfa922d59575a9 |+| 0x10bb1e9b047fae1f |+| 0x10b69413336cd6fd |+| 0x10b2098b625cf043 |+| 0x10ad7f03914ff9f1 |+| 0x10a8f47bc045f407 |+| 0x10a469f3ef3ede85 |+| 0x109fdf6c1e3ab96b |+| 0x109b54e44d3984b9 |+| 0x1096ca5c7c3b406f |+| 0x10923fd4ab3fec8d |+| 0x108db54cda478913 |+| 0x10892ac509521601 |+| 0x1084a03d385f9357 |+| 0x108015b567700115 |+| 0x107b8b2d96835f3b |+| 0x107700a5c599adc9 |+| 0x1072761df4b2ecbf |+| 0x106deb9623cf1c1d |+| 0x1069610e52ee3be3 |+| 0x1064d68682104c11 |+| 0x10604bfeb1354ca7 |+| 0x105bc176e05d3da5 |+| 0x105736ef0f881f0b |+| 0x1052ac673eb5f0d9 |+| 0x104e21df6de6b30f |+| done
private theorem cost_4_1 : Band 3 41 4 1 :=
  0x1385ccddd74acf93 |+| 0x1381424be6d0d2be |+| 0x14e9177ac2c8cc89 |+| 0x1650eca99ec3b6bc |+| 0x17b8c1d87ac19157 |+| 0x1920970756c25c5a |+| 0x1a886c3632c617c5 |+| 0x1bf041650eccc398 |+| 0x1d581693ead65fd3 |+| 0x1ebfebc2c6e2ec76 |+| 0x2027c0f1a2f26981 |+| 0x218f96207f04d6f4 |+| 0x22f76b4f5b1a34cf |+| 0x245f407e37328312 |+| 0x25c715ad134dc1bd |+| 0x272eeadbef6bf0d0 |+| 0x2896c00acb8d104b |+| 0x29fe9539a7b1202e |+| 0x2b666a6883d82079 |+| 0x2cce3f976002112c |+| 0x2e3614c63c2ef247 |+| 0x2f9de9f5185ec3ca |+| 0x3105bf23f49185b5 |+| 0x326d9452d0c73808 |+| 0x33d56981acffdac3 |+| 0x353d3eb0893b6de6 |+| 0x36a513df6579f171 |+| 0x380ce90e41bb6564 |+| 0x3974be3d1dffc9bf |+| 0x3adc936bfa471e82 |+| 0x3c44689ad69163ad |+| 0x3dac3dc9b2de9940 |+| 0x3f1412f88f2ebf3b |+| 0x407be8276b81d59e |+| 0x41e3bd5647d7dc69 |+| 0x434b92852430d39c |+| 0x44b367b4008cbb37 |+| 0x461b3ce2dceb933a |+| done
private theorem cost_4_2 : Band 2 41 4 2 :=
  0x14b7bbeb9ee74acd |+| 0x14b3317584147d93 |+| 0x14aea6ff6943288d |+| 0x16bd7d57c5697c43 |+| 0x18cc53b0219e8201 |+| 0x1adb2a087de239c7 |+| 0x1cea0060da34a395 |+| 0x1ef8d6b93695bf6b |+| 0x2107ad1193058d49 |+| 0x23168369ef840d2f |+| 0x252559c24c113f1d |+| 0x2734301aa8ad2313 |+| 0x294306730557b911 |+| 0x2b51dccb62110117 |+| 0x2d60b323bed8fb25 |+| 0x2f6f897c1bafa73b |+| 0x317e5fd478950559 |+| 0x338d362cd589157f |+| 0x359c0c85328bd7ad |+| 0x37aae2dd8f9d4be3 |+| 0x39b9b935ecbd7221 |+| 0x3bc88f8e49ec4a67 |+| 0x3dd765e6a729d4b5 |+| 0x3fe63c3f0476110b |+| 0x41f5129761d0ff69 |+| 0x4403e8efbf3a9fcf |+| 0x4612bf481cb2f23d |+| 0x482195a07a39f6b3 |+| 0x4a306bf8d7cfad31 |+| 0x4c3f4251357415b7 |+| 0x4e4e18a993273045 |+| 0x505cef01f0e8fcdb |+| 0x526bc55a4eb97b79 |+| 0x547a9bb2ac98ac1f |+| 0x5689720b0a868ecd |+| 0x5898486368832383 |+| 0x5aa71ebbc68e6a41 |+| 0x5cb5f51424a86307 |+| 0x5ec4cb6c82d10dd5 |+| done
private theorem cost_5_0 : Band 5 39 5 0 :=
  0x10d7b184e8b9b1bc |+| 0x10d32813702c430c |+| 0x10ce9ea1f7a1c4c4 |+| 0x10ca15307f1a36e4 |+| 0x10c58bbf0695996c |+| 0x10c1024d8e13ec5c |+| 0x10bc78dc15952fb4 |+| 0x10b7ef6a9d196374 |+| 0x10b365f924a0879c |+| 0x10aedc87ac2a9c2c |+| 0x10aa531633b7a124 |+| 0x10a5c9a4bb479684 |+| 0x10a1403342da7c4c |+| 0x109cb6c1ca70527c |+| 0x10982d5052091914 |+| 0x1093a3ded9a4d014 |+| 0x108f1a6d6143777c |+| 0x108a90fbe8e50f4c |+| 0x1086078a70899784 |+| 0x10817e18f8311024 |+| 0x107cf4a77fdb792c |+| 0x10786b360788d29c |+| 0x1073e1c48f391c74 |+| 0x106f585316ec56b4 |+| 0x106acee19ea2815c |+| 0x10664570265b9c6c |+| 0x1061bbfeae17a7e4 |+| 0x105d328d35d6a3c4 |+| 0x1058a91bbd98900c |+| 0x10541faa455d6cbc |+| 0x104f9638cd2539d4 |+| 0x104b0cc754eff754 |+| 0x10468355dcbda53c |+| 0x1041f9e4648e438c |+| done
private theorem cost_5_1 : Band 4 39 5 1 :=
  0x159891ed803b1164 |+| 0x15940867c93cf0b3 |+| 0x179dd032e67349bc |+| 0x19a797fe03ac932d |+| 0x1bb15fc920e8cd06 |+| 0x1dbb27943e27f747 |+| 0x1fc4ef5f5b6a11f0 |+| 0x21ceb72a78af1d01 |+| 0x23d87ef595f7187a |+| 0x25e246c0b342045b |+| 0x27ec0e8bd08fe0a4 |+| 0x29f5d656ede0ad55 |+| 0x2bff9e220b346a6e |+| 0x2e0965ed288b17ef |+| 0x30132db845e4b5d8 |+| 0x321cf58363414429 |+| 0x3426bd4e80a0c2e2 |+| 0x363085199e033203 |+| 0x383a4ce4bb68918c |+| 0x3a4414afd8d0e17d |+| 0x3c4ddc7af63c21d6 |+| 0x3e57a44613aa5297 |+| 0x40616c11311b73c0 |+| 0x426b33dc4e8f8551 |+| 0x4474fba76c06874a |+| 0x467ec372898079ab |+| 0x48888b3da6fd5c74 |+| 0x4a925308c47d2fa5 |+| 0x4c9c1ad3e1fff33e |+| 0x4ea5e29eff85a73f |+| 0x50afaa6a1d0e4ba8 |+| 0x52b972353a99e079 |+| 0x54c33a00582865b2 |+| 0x56cd01cb75b9db53 |+| 0x58d6c996934e415c |+| done
private theorem cost_5_2 : Band 3 39 5 2 :=
  0x19482a0f337a01d2 |+| 0x1943a0a5522310bc |+| 0x193f173b70cd97da |+| 0x1cddbae1faeaab9a |+| 0x207c5e8885167162 |+| 0x241b022f0f50e932 |+| 0x27b9a5d5999a130a |+| 0x2b58497c23f1eeea |+| 0x2ef6ed22ae587cd2 |+| 0x329590c938cdbcc2 |+| 0x3634346fc351aeba |+| 0x39d2d8164de452ba |+| 0x3d717bbcd885a8c2 |+| 0x41101f636335b0d2 |+| 0x44aec309edf46aea |+| 0x484d66b078c1d70a |+| 0x4bec0a57039df532 |+| 0x4f8aadfd8e88c562 |+| 0x532951a41982479a |+| 0x56c7f54aa48a7bda |+| 0x5a6698f12fa16222 |+| 0x5e053c97bac6fa72 |+| 0x61a3e03e45fb44ca |+| 0x654283e4d13e412a |+| 0x68e1278b5c8fef92 |+| 0x6c7fcb31e7f05002 |+| 0x701e6ed8735f627a |+| 0x73bd127efedd26fa |+| 0x775bb6258a699d82 |+| 0x7afa59cc1604c612 |+| 0x7e98fd72a1aea0aa |+| 0x8237a1192d672d4a |+| 0x85d644bfb92e6bf2 |+| 0x8974e86645045ca2 |+| 0x8d138c0cd0e8ff5a |+| 0x90b22fb35cdc541a |+| done
private theorem cost_6_0 : Band 6 36 6 0 :=
  0x10bdb5dda414d3d2 |+| 0x10b92d9e59d8ba43 |+| 0x10b4a55f0f9f911c |+| 0x10b01d1fc569585d |+| 0x10ab94e07b361006 |+| 0x10a70ca13105b817 |+| 0x10a28461e6d85090 |+| 0x109dfc229cadd971 |+| 0x109973e3528652ba |+| 0x1094eba40861bc6b |+| 0x10906364be401684 |+| 0x108bdb2574216105 |+| 0x108752e62a059bee |+| 0x1082caa6dfecc73f |+| 0x107e426795d6e2f8 |+| 0x1079ba284bc3ef19 |+| 0x107531e901b3eba2 |+| 0x1070a9a9b7a6d893 |+| 0x106c216a6d9cb5ec |+| 0x1067992b239583ad |+| 0x106310ebd99141d6 |+| 0x105e88ac8f8ff067 |+| 0x105a006d45918f60 |+| 0x1055782dfb961ec1 |+| 0x1050efeeb19d9e8a |+| 0x104c67af67a80ebb |+| 0x1047df701db56f54 |+| 0x10435730d3c5c055 |+| 0x103ecef189d901be |+| 0x103a46b23fef338f |+| done
private theorem cost_6_1 : Band 5 36 6 1 :=
  0x184d31ceb29097e2 |+| 0x1848a9710ab6fb24 |+| 0x1af463f43ed45b3a |+| 0x1da01e7772f4abb8 |+| 0x204bd8faa717ec9e |+| 0x22f7937ddb3e1dec |+| 0x25a34e010f673fa2 |+| 0x284f0884439351c0 |+| 0x2afac30777c25446 |+| 0x2da67d8aabf44734 |+| 0x3052380de0292a8a |+| 0x32fdf2911460fe48 |+| 0x35a9ad14489bc26e |+| 0x385567977cd976fc |+| 0x3b01221ab11a1bf2 |+| 0x3dacdc9de55db150 |+| 0x4058972119a43716 |+| 0x430451a44dedad44 |+| 0x45b00c27823a13da |+| 0x485bc6aab6896ad8 |+| 0x4b07812deadbb23e |+| 0x4db33bb11f30ea0c |+| 0x505ef63453891242 |+| 0x530ab0b787e42ae0 |+| 0x55b66b3abc4233e6 |+| 0x586225bdf0a32d54 |+| 0x5b0de0412507172a |+| 0x5db99ac4596df168 |+| 0x606555478dd7bc0e |+| 0x63110fcac244771c |+| 0x65bcca4df6b42292 |+| done
private theorem cost_6_2 : Band 4 36 6 2 :=
  0x1f7775dbadb3daf8 |+| 0x1f72ed99db816dd5 |+| 0x1f6e6558095078e6 |+| 0x24a1e5f5684313b7 |+| 0x29d56692c7446090 |+| 0x2f08e73026545f71 |+| 0x343c67cd8573105a |+| 0x396fe86ae4a0734b |+| 0x3ea3690843dc8844 |+| 0x43d6e9a5a3274f45 |+| 0x490a6a430280c84e |+| 0x4e3deae061e8f35f |+| 0x53716b7dc15fd078 |+| 0x58a4ec1b20e55f99 |+| 0x5dd86cb88079a0c2 |+| 0x630bed55e01c93f3 |+| 0x683f6df33fce392c |+| 0x6d72ee909f8e906d |+| 0x72a66f2dff5d99b6 |+| 0x77d9efcb5f3b5507 |+| 0x7d0d7068bf27c260 |+| 0x8240f1061f22e1c1 |+| 0x877471a37f2cb32a |+| 0x8ca7f240df45369b |+| 0x91db72de3f6c6c14 |+| 0x970ef37b9fa25395 |+| 0x9c427418ffe6ed1e |+| 0xa175f4b6603a38af |+| 0xa6a97553c09c3648 |+| 0xabdcf5f1210ce5e9 |+| 0xb110768e818c4792 |+| 0xb643f72be21a5b43 |+| done
private theorem cost_6_3 : Band 3 36 6 3 :=
  0x2150663b73c9036a |+| 0x214bde15773dc5e2 |+| 0x214755ef7ab4008e |+| 0x2142cdc97e2bb36e |+| 0x271d506f0b4b5f32 |+| 0x2cf7d3149891403e |+| 0x32d255ba25fd5692 |+| 0x38acd85fb38fa22e |+| 0x3e875b0541482312 |+| 0x4461ddaacf26d93e |+| 0x4a3c60505d2bc4b2 |+| 0x5016e2f5eb56e56e |+| 0x55f1659b79a83b72 |+| 0x5bcbe841081fc6be |+| 0x61a66ae696bd8752 |+| 0x6780ed8c25817d2e |+| 0x6d5b7031b46ba852 |+| 0x7335f2d7437c08be |+| 0x7910757cd2b29e72 |+| 0x7eeaf822620f696e |+| 0x84c57ac7f19269b2 |+| 0x8a9ffd6d813b9f3e |+| 0x907a8013110b0a12 |+| 0x965502b8a100aa2e |+| 0x9c2f855e311c7f92 |+| 0xa20a0803c15e8a3e |+| 0xa7e48aa951c6ca32 |+| 0xadbf0d4ee2553f6e |+| 0xb3998ff47309e9f2 |+| 0xb974129a03e4c9be |+| 0xbf4e953f94e5ded2 |+| 0xc52917e5260d292e |+| 0xcb039a8ab75aa8d2 |+| done
private theorem cost_7_0 : Band 7 34 7 0 :=
  0x10a1930e3b481d9f |+| 0x109d0c011f5d5931 |+| 0x109884f40375852b |+| 0x1093fde6e790a18d |+| 0x108f76d9cbaeae57 |+| 0x108aefccafcfab89 |+| 0x108668bf93f39923 |+| 0x1081e1b2781a7725 |+| 0x107d5aa55c44458f |+| 0x1078d39840710461 |+| 0x10744c8b24a0b39b |+| 0x106fc57e08d3533d |+| 0x106b3e70ed08e347 |+| 0x1066b763d14163b9 |+| 0x10623056b57cd493 |+| 0x105da94999bb35d5 |+| 0x1059223c7dfc877f |+| 0x10549b2f6240c991 |+| 0x105014224687fc0b |+| 0x104b8d152ad21eed |+| 0x104706080f1f3237 |+| 0x10427efaf36f35e9 |+| 0x103df7edd7c22a03 |+| 0x103970e0bc180e85 |+| 0x1034e9d3a070e36f |+| 0x103062c684cca8c1 |+| 0x102bdbb9692b5e7b |+| done
private theorem cost_7_1 : Band 6 34 7 1 :=
  0x1ba3df57600a08af |+| 0x1b9f5805f1ac4815 |+| 0x1eed052567080769 |+| 0x223ab244dc66b725 |+| 0x25885f6451c85749 |+| 0x28d60c83c72ce7d5 |+| 0x2c23b9a33c9468c9 |+| 0x2f7166c2b1feda25 |+| 0x32bf13e2276c3be9 |+| 0x360cc1019cdc8e15 |+| 0x395a6e21124fd0a9 |+| 0x3ca81b4087c603a5 |+| 0x3ff5c85ffd3f2709 |+| 0x4343757f72bb3ad5 |+| 0x4691229ee83a3f09 |+| 0x49decfbe5dbc33a5 |+| 0x4d2c7cddd34118a9 |+| 0x507a29fd48c8ee15 |+| 0x53c7d71cbe53b3e9 |+| 0x5715843c33e16a25 |+| 0x5a63315ba97210c9 |+| 0x5db0de7b1f05a7d5 |+| 0x60fe8b9a949c2f49 |+| 0x644c38ba0a35a725 |+| 0x6799e5d97fd20f69 |+| 0x6ae792f8f5716815 |+| 0x6e3540186b13b129 |+| 0x7182ed37e0b8eaa5 |+| done
private theorem cost_7_2 : Band 5 34 7 2 :=
  0x273bc00f6518ff71 |+| 0x273738d9cc626e72 |+| 0x2732b1a433ad55a7 |+| 0x2dfb0f1c91cccfba |+| 0x34c36c94effafbd5 |+| 0x3b8bca0d4e37d9f8 |+| 0x42542785ac836a23 |+| 0x491c84fe0addac56 |+| 0x4fe4e2766946a091 |+| 0x56ad3feec7be46d4 |+| 0x5d759d6726449f1f |+| 0x643dfadf84d9a972 |+| 0x6b065857e37d65cd |+| 0x71ceb5d0422fd430 |+| 0x78971348a0f0f49b |+| 0x7f5f70c0ffc0c70e |+| 0x8627ce395e9f4b89 |+| 0x8cf02bb1bd8c820c |+| 0x93b8892a1c886a97 |+| 0x9a80e6a27b93052a |+| 0xa149441adaac51c5 |+| 0xa811a19339d45068 |+| 0xaed9ff0b990b0113 |+| 0xb5a25c83f85063c6 |+| 0xbc6ab9fc57a47881 |+| 0xc3331774b7073f44 |+| 0xc9fb74ed1678b80f |+| 0xd0c3d26575f8e2e2 |+| 0xd78c2fddd587bfbd |+| done
private theorem cost_7_3 : Band 4 34 7 3 :=
  0x2c8035bfc35cdbe5 |+| 0x2c7baea6004d7a81 |+| 0x2c77278c3d3f9151 |+| 0x2c72a0727a332055 |+| 0x34cfdaf5ec9e9597 |+| 0x3d2d15795f304021 |+| 0x458a4ffcd1e81ff3 |+| 0x4de78a8044c6350d |+| 0x5644c503b7ca7f6f |+| 0x5ea1ff872af4ff19 |+| 0x66ff3a0a9e45b40b |+| 0x6f5c748e11bc9e45 |+| 0x77b9af118559bdc7 |+| 0x8016e994f91d1291 |+| 0x887424186d069ca3 |+| 0x90d15e9be1165bfd |+| 0x992e991f554c509f |+| 0xa18bd3a2c9a87a89 |+| 0xa9e90e263e2ad9bb |+| 0xb24648a9b2d36e35 |+| 0xbaa3832d27a237f7 |+| 0xc300bdb09c973701 |+| 0xcb5df83411b26b53 |+| 0xd3bb32b786f3d4ed |+| 0xdc186d3afc5b73cf |+| 0xe475a7be71e947f9 |+| 0xecd2e241e79d516b |+| 0xf5301cc55d779025 |+| 0xfd8d5748d3780427 |+| 0x105ea91cc499ead71 |+| done
private theorem cost_8_0 : Band 8 30 8 0 :=
  0x1087a03081b62328 |+| 0x10831a55941cb3db |+| 0x107e947aa68634f6 |+| 0x107a0e9fb8f2a679 |+| 0x107588c4cb620864 |+| 0x107102e9ddd45ab7 |+| 0x106c7d0ef0499d72 |+| 0x1067f73402c1d095 |+| 0x10637159153cf420 |+| 0x105eeb7e27bb0813 |+| 0x105a65a33a3c0c6e |+| 0x1055dfc84cc00131 |+| 0x105159ed5f46e65c |+| 0x104cd41271d0bbef |+| 0x10484e37845d81ea |+| 0x1043c85c96ed384d |+| 0x103f4281a97fdf18 |+| 0x103abca6bc15764b |+| 0x103636cbceadfde6 |+| 0x1031b0f0e14975e9 |+| 0x102d2b15f3e7de54 |+| 0x1028a53b06893727 |+| done
private theorem cost_8_1 : Band 7 30 8 1 :=
  0x1f9c6e329b019f29 |+| 0x1f97e8093bc86282 |+| 0x238787e0c80b28e3 |+| 0x277727b85450dfac |+| 0x2b66c78fe09986dd |+| 0x2f5667676ce51e76 |+| 0x3346073ef933a677 |+| 0x3735a71685851ee0 |+| 0x3b2546ee11d987b1 |+| 0x3f14e6c59e30e0ea |+| 0x4304869d2a8b2a8b |+| 0x46f42674b6e86494 |+| 0x4ae3c64c43488f05 |+| 0x4ed36623cfaba9de |+| 0x52c305fb5c11b51f |+| 0x56b2a5d2e87ab0c8 |+| 0x5aa245aa74e69cd9 |+| 0x5e91e58201557952 |+| 0x628185598dc74633 |+| 0x667125311a3c037c |+| 0x6a60c508a6b3b12d |+| 0x6e5064e0332e4f46 |+| 0x724004b7bfabddc7 |+| done
private theorem cost_8_2 : Band 6 30 8 2 :=
  0x3094cf5363d1e89b |+| 0x30904945da3fdb8f |+| 0x308bc33850af46b7 |+| 0x38e8fda783a447db |+| 0x41463816b6a7fb07 |+| 0x49a37285e9ba603b |+| 0x5200acf51cdb7777 |+| 0x5a5de764500b40bb |+| 0x62bb21d38349bc07 |+| 0x6b185c42b696e95b |+| 0x737596b1e9f2c8b7 |+| 0x7bd2d1211d5d5a1b |+| 0x84300b9050d69d87 |+| 0x8c8d45ff845e92fb |+| 0x94ea806eb7f53a77 |+| 0x9d47baddeb9a93fb |+| 0xa5a4f54d1f4e9f87 |+| 0xae022fbc53115d1b |+| 0xb65f6a2b86e2ccb7 |+| 0xbebca49abac2ee5b |+| 0xc719df09eeb1c207 |+| 0xcf77197922af47bb |+| 0xd7d453e856bb7f77 |+| 0xe0318e578ad6693b |+| done
private theorem cost_8_3 : Band 5 30 8 3 :=
  0x3a46dd098122ff2d |+| 0x3a425717cd3821bc |+| 0x3a3dd126194ebc7f |+| 0x3a394b346566cf76 |+| 0x451e4d3e63fcd53d |+| 0x50034f4862b9104c |+| 0x5ae85152619b80a3 |+| 0x65cd535c60a42642 |+| 0x70b255665fd30129 |+| 0x7b9757705f281158 |+| 0x867c597a5ea356cf |+| 0x91615b845e44d18e |+| 0x9c465d8e5e0c8195 |+| 0xa72b5f985dfa66e4 |+| 0xb21061a25e0e817b |+| 0xbcf563ac5e48d15a |+| 0xc7da65b65ea95681 |+| 0xd2bf67c05f3010f0 |+| 0xdda469ca5fdd00a7 |+| 0xe8896bd460b025a6 |+| 0xf36e6dde61a97fed |+| 0xfe536fe862c90f7c |+| 0x1093871f2640ed453 |+| 0x1141d73fc657ace72 |+| 0x11f027606670cfdd9 |+| done
private theorem cost_8_4 : Band 4 30 8 4 :=
  0x3cc6d17325251809 |+| 0x3cc24b9d46e16a33 |+| 0x3cbdc5c7689f3491 |+| 0x3cb93ff18a5e7723 |+| 0x3cb4ba1bac1f31e9 |+| 0x4840bf4942010163 |+| 0x53ccc476d82c4b05 |+| 0x5f58c9a46ea10ecf |+| 0x6ae4ced2055f4cc1 |+| 0x7670d3ff9c6704db |+| 0x81fcd92d33b8371d |+| 0x8d88de5acb52e387 |+| 0x9914e38863370a19 |+| 0xa4a0e8b5fb64aad3 |+| 0xb02cede393dbc5b5 |+| 0xbbb8f3112c9c5abf |+| 0xc744f83ec5a669f1 |+| 0xd2d0fd6c5ef9f34b |+| 0xde5d0299f896f6cd |+| 0xe9e907c7927d7477 |+| 0xf5750cf52cad6c49 |+| 0x101011222c726de43 |+| 0x10c8d175061e9ca65 |+| 0x118191c7dfcf630af |+| 0x123a521ab984c1121 |+| 0x12f3126d933eb6bbb |+| done

private theorem cost_9_0 : Band 9 26 9 0 :=
  0x106b862aa3fc5068 |+| 0x10670181e4b4363c |+| 0x10627cd9256f0c78 |+| 0x105df830662cd31c |+| 0x10597387a6ed8a28 |+| 0x1054eedee7b1319c |+| 0x10506a362877c978 |+| 0x104be58d694151bc |+| 0x104760e4aa0dca68 |+| 0x1042dc3beadd337c |+| 0x103e57932baf8cf8 |+| 0x1039d2ea6c84d6dc |+| 0x10354e41ad5d1128 |+| 0x1030c998ee383bdc |+| 0x102c44f02f1656f8 |+| 0x1027c0476ff7627c |+| 0x10233b9eb0db5e68 |+| done
private theorem cost_9_1 : Band 8 26 9 1 :=
  0x2434c76b9a670f46 |+| 0x2430426a4a525692 |+| 0x28c1d4f9ed7c2400 |+| 0x2d53678990a8e1d6 |+| 0x31e4fa1933d89014 |+| 0x36768ca8d70b2eba |+| 0x3b081f387a40bdc8 |+| 0x3f99b1c81d793d3e |+| 0x442b4457c0b4ad1c |+| 0x48bcd6e763f30d62 |+| 0x4d4e697707345e10 |+| 0x51dffc06aa789f26 |+| 0x56718e964dbfd0a4 |+| 0x5b032125f109f28a |+| 0x5f94b3b5945704d8 |+| 0x6426464537a7078e |+| 0x68b7d8d4daf9faac |+| 0x6d496b647e4fde32 |+| done
private theorem cost_9_2 : Band 7 26 9 2 :=
  0x3b82d67d9b9d3c18 |+| 0x3b7e517c4b870b30 |+| 0x3b79cc7afb72527c |+| 0x456be3c52d9432e2 |+| 0x4f5dfb0f5fc4c550 |+| 0x59501259920409c6 |+| 0x634229a3c4520044 |+| 0x6d3440edf6aea8ca |+| 0x77265838291a0358 |+| 0x81186f825b940fee |+| 0x8b0a86cc8e1cce8c |+| 0x94fc9e16c0b43f32 |+| 0x9eeeb560f35a61e0 |+| 0xa8e0ccab260f3696 |+| 0xb2d2e3f558d2bd54 |+| 0xbcc4fb3f8ba4f61a |+| 0xc6b71289be85e0e8 |+| 0xd0a929d3f1757dbe |+| 0xda9b411e2473cc9c |+| done
private theorem cost_9_3 : Band 6 26 9 3 :=
  0x4a956d4a3369773c |+| 0x4a90e864b8fa75ef |+| 0x4a8c637f3e8cecd6 |+| 0x4a87de99c420dbf1 |+| 0x57f4a80e7938ca6e |+| 0x656171832e76ee33 |+| 0x72ce3af7e3db4740 |+| 0x803b046c9965d595 |+| 0x8da7cde14f169932 |+| 0x9b14975604ed9217 |+| 0xa88160cabaeac044 |+| 0xb5ee2a3f710e23b9 |+| 0xc35af3b42757bc76 |+| 0xd0c7bd28ddc78a7b |+| 0xde34869d945d8dc8 |+| 0xeba150124b19c65d |+| 0xf90e198701fc343a |+| 0x1067ae2fbb904d75f |+| 0x113e7ac707033afcc |+| 0x1215475e52788bd81 |+| done
private theorem cost_9_4 : Band 5 26 9 4 :=
  0x516ec4016c7a0952 |+| 0x516a3f37c7b237a0 |+| 0x5165ba6e22ebde22 |+| 0x516135a47e26fcd8 |+| 0x515cb0dad96393c2 |+| 0x605e58c7054cbf9e |+| 0x6f6000b3317f65a2 |+| 0x7e61a89f5dfb85ce |+| 0x8d63508b8ac12022 |+| 0x9c64f877b7d0349e |+| 0xab66a063e528c342 |+| 0xba68485012cacc0e |+| 0xc969f03c40b64f02 |+| 0xd86b98286eeb4c1e |+| 0xe76d40149d69c362 |+| 0xf66ee800cc31b4ce |+| 0x105708fecfb432062 |+| 0x1147237d92a9e061e |+| 0x12373dfc55a426602 |+| 0x1327587b18a30400e |+| 0x141772f9dba679442 |+| done
private theorem cost_10_0 : Band 10 19 10 0 :=
  0x10519c16757d3964 |+| 0x104d189fe4867459 |+| 0x1048952953929fb6 |+| 0x104411b2c2a1bb7b |+| 0x103f8e3c31b3c7a8 |+| 0x103b0ac5a0c8c43d |+| 0x1036874f0fe0b13a |+| 0x103203d87efb8e9f |+| 0x102d8061ee195c6c |+| done
private theorem cost_10_1 : Band 9 19 10 1 :=
  0x2971421c319ced0b |+| 0x296cbe42f0acb84a |+| 0x2ea0438aaabd8cc5 |+| 0x33d3c8d264d151a8 |+| 0x39074e1a1ee806f3 |+| 0x3e3ad361d901aca6 |+| 0x436e58a9931e42c1 |+| 0x48a1ddf14d3dc944 |+| 0x4dd563390760402f |+| 0x5308e880c185a782 |+| done
private theorem cost_10_2 : Band 8 19 10 2 :=
  0x4805a9391ed53546 |+| 0x4801255fdde38851 |+| 0x47fca1869cf35390 |+| 0x538395c7a3eabb07 |+| 0x5f0a8a08aaf0d486 |+| 0x6a917e49b205a00d |+| 0x7618728ab9291d9c |+| 0x819f66cbc05b4d33 |+| 0x8d265b0cc79c2ed2 |+| 0x98ad4f4dceebc279 |+| 0xa434438ed64a0828 |+| done
private theorem cost_10_3 : Band 7 19 10 3 :=
  0x5d6bad2ae458bd70 |+| 0x5d67296d790e4016 |+| 0x5d62a5b00dc53af0 |+| 0x5d5e21f2a27dadfe |+| 0x6d52b2ede3c02d00 |+| 0x7d4743e92528e14a |+| 0x8d3bd4e466b7cadc |+| 0x9d3065dfa86ce9b6 |+| 0xad24f6daea483dd8 |+| 0xbd1987d62c49c742 |+| 0xcd0e18d16e7185f4 |+| 0xdd02a9ccb0bf79ee |+| done
private theorem cost_10_4 : Band 6 19 10 4 :=
  0x69a588c2a3f2f784 |+| 0x69a105210e4fa9c5 |+| 0x699c817f78add43a |+| 0x6997fddde30d76e3 |+| 0x69937a3c4d6e91c0 |+| 0x7c0fd48fb63de105 |+| 0x8e8c2ee31f56aa72 |+| 0xa108893688b8ee07 |+| 0xb384e389f264abc4 |+| 0xc6013ddd5c59e3a9 |+| 0xd87d9830c69895b6 |+| 0xeaf9f2843120c1eb |+| 0xfd764cd79bf26848 |+| done
private theorem cost_10_5 : Band 5 19 10 5 :=
  0x6ccc8501d6ee2a92 |+| 0x6cc8017c16f20c6e |+| 0x6cc37df656f7667e |+| 0x6cbefa7096fe38c2 |+| 0x6cba76ead706833a |+| 0x6cb5f365171045e6 |+| 0x7fd9524879c2437e |+| 0x92fcb12bdcecc1be |+| 0xa620100f408fc0a6 |+| 0xb9436ef2a4ab4036 |+| 0xcc66cdd6093f406e |+| 0xdf8a2cb96e4bc14e |+| 0xf2ad8b9cd3d0c2d6 |+| 0x105d0ea8039ce4506 |+| done
private theorem cost_11_0 : Band 11 10 11 0 :=
  by intro i hl hu; omega
private theorem cost_11_1 : Band 10 10 11 1 :=
  done
private theorem cost_11_2 : Band 9 10 11 2 :=
  0x561b30912469881b |+| done
private theorem cost_11_3 : Band 8 10 11 3 :=
  0x72c9cf8185af776b |+| 0x72c54cd053e0d635 |+| done
private theorem cost_11_4 : Band 7 10 11 4 :=
  0x8557215b80a7cd61 |+| 0x85529ec624805bc6 |+| 0x854e1c30c85a625f |+| done
private theorem cost_11_5 : Band 6 10 11 5 :=
  0x8dc55dafb5119679 |+| 0x8dc0db362e915479 |+| 0x8dbc58bca8128aad |+| 0x8db7d64321953915 |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 11) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 23164035562887156802 := by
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
