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
    (hv : 48146 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

private theorem cutoff_0 : (gap A + 2) * Gq ⟨48, 0, 0⟩ < donorMargin := by
  refine excluded (n := 130) (v := 277466184814) (cofactor_zero 48) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨46, 1, 0⟩ < donorMargin := by
  refine excluded (n := 135) (v := 281086212707) (cofactor_index 46 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨45, 2, 0⟩ < donorMargin := by
  refine excluded (n := 138) (v := 278222235081) (cofactor_index 45 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨43, 3, 0⟩ < donorMargin := by
  refine excluded (n := 145) (v := 280553598727) (cofactor_index 43 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨41, 4, 0⟩ < donorMargin := by
  refine excluded (n := 152) (v := 282003551551) (cofactor_index 41 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨39, 5, 0⟩ < donorMargin := by
  refine excluded (n := 160) (v := 282296364535) (cofactor_index 39 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨37, 6, 0⟩ < donorMargin := by
  refine excluded (n := 168) (v := 281096248061) (cofactor_index 37 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨35, 7, 0⟩ < donorMargin := by
  refine excluded (n := 178) (v := 278017573831) (cofactor_index 35 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨31, 8, 0⟩ < donorMargin := by
  refine excluded (n := 201) (v := 281894879026) (cofactor_index 31 8 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_9 : (gap A + 2) * Gq ⟨27, 9, 0⟩ < donorMargin := by
  refine excluded (n := 217) (v := 280042963500) (cofactor_index 27 9 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_10 : (gap A + 2) * Gq ⟨20, 10, 0⟩ < donorMargin := by
  refine excluded (n := 195) (v := 282593902500) (cofactor_index 20 10 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_11 : (gap A + 2) * Gq ⟨12, 11, 0⟩ < donorMargin := by
  refine excluded (n := 178) (v := 282134945641) (cofactor_index 12 11 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_12 : (gap A + 2) * Gq ⟨6, 12, 0⟩ < donorMargin := by
  refine excluded (n := 163) (v := 273583529280) (cofactor_index 6 12 (by decide)) ?_ (by decide)
  decide +kernel

private def cutoff : ℕ → ℕ
  | 0 => 48
  | 1 => 46
  | 2 => 45
  | 3 => 43
  | 4 => 41
  | 5 => 39
  | 6 => 37
  | 7 => 35
  | 8 => 31
  | 9 => 27
  | 10 => 20
  | _ => 12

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
    chartCaps = ⟨51903127, 15859291, 6946632⟩ := by
  have ha : a₀ small = 51903127 := rfl
  have hd : D small = 15859291 := rfl
  have he : e small = 6946632 := by
    have hx : t * (small.C - 1) + k - 2 = 6946632 := rfl
    have hy : D small / 2 = 7929645 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 707545807658668464 := by decide +kernel

private def fee (r n : ℕ) := 82929 * r + 48144 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨51903127, 15859291, 6946632⟩) (componentCap a) + 707545807658668464

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82929 := rfl
  have hgap : gap A = 48144 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 24351673727005004688

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 24351673727005004688)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 48 0 0 :=
  0x12d4a133af4a60b3 |+| 0x12cfe9256b1a78a1 |+| 0x12cb311726ec08af |+| 0x12c6791a99dc7e1d |+| 0x12c1c11e0ccfe3cb |+| 0x12bd09217fc639b9 |+| 0x12b85124f2bf7fe7 |+| 0x12b3992865bbb655 |+| 0x12aee12bd8badd03 |+| 0x12aa292f4bbcf3f1 |+| 0x12a57132bec1fb1f |+| 0x12a0b93631c9f28d |+| 0x129c0139a4d4da3b |+| 0x1297493d17e2b229 |+| 0x129291408af37a57 |+| 0x128dd943fe0732c5 |+| 0x12892147711ddb73 |+| 0x1284694ae4377461 |+| 0x127fb14e5753fd8f |+| 0x127af951ca7376fd |+| 0x127641553d95e0ab |+| 0x12718958b0bb3a99 |+| 0x126cd15c23e384c7 |+| 0x1268195f970ebf35 |+| 0x126361630a3ce9e3 |+| 0x125ea9667d6e04d1 |+| 0x1259f169f0a20fff |+| 0x1255396d63d90b6d |+| 0x12508170d712f71b |+| 0x124bc9744a4fd309 |+| 0x12471177bd8f9f37 |+| 0x1242597b30d25ba5 |+| 0x123da17ea4180853 |+| 0x1238e9821760a541 |+| 0x123431858aac326f |+| 0x122f7988fdfaafdd |+| 0x122ac18c714c1d8b |+| 0x1226098fe4a07b79 |+| 0x1221519357f7c9a7 |+| 0x121c9996cb520815 |+| 0x1217e19a3eaf36c3 |+| 0x1213299db20f55b1 |+| 0x120e71a1257264df |+| 0x1209b9a498d8644d |+| 0x120501a80c4153fb |+| 0x120049ab7fad33e9 |+| 0x11fb91aef31c0417 |+| 0x11f6d9b2668dc485 |+| done
private theorem cost_1_0 : Band 1 46 1 0 :=
  0x12ba1b328d194809 |+| 0x12b564308aad2da7 |+| 0x12b0ad403f5ff8a5 |+| 0x12abf64ff415b3e3 |+| 0x12a73f5fa8ce5f61 |+| 0x12a2886f5d89fb1f |+| 0x129dd17f1248871d |+| 0x12991a8ec70a035b |+| 0x1294639e7bce6fd9 |+| 0x128facae3095cc97 |+| 0x128af5bde5601995 |+| 0x12863ecd9a2d56d3 |+| 0x128187dd4efd8451 |+| 0x127cd0ed03d0a20f |+| 0x127819fcb8a6b00d |+| 0x1273630c6d7fae4b |+| 0x126eac1c225b9cc9 |+| 0x1269f52bd73a7b87 |+| 0x12653e3b8c1c4a85 |+| 0x1260874b410109c3 |+| 0x125bd05af5e8b941 |+| 0x1257196aaad358ff |+| 0x1252627a5fc0e8fd |+| 0x124dab8a14b1693b |+| 0x1248f499c9a4d9b9 |+| 0x12443da97e9b3a77 |+| 0x123f86b933948b75 |+| 0x123acfc8e890ccb3 |+| 0x123618d89d8ffe31 |+| 0x123161e852921fef |+| 0x122caaf8079731ed |+| 0x1227f407bc9f342b |+| 0x12233d1771aa26a9 |+| 0x121e862726b80967 |+| 0x1219cf36dbc8dc65 |+| 0x1215184690dc9fa3 |+| 0x1210615645f35321 |+| 0x120baa65fb0cf6df |+| 0x1206f375b0298add |+| 0x12023c8565490f1b |+| 0x11fd85951a6b8399 |+| 0x11f8cea4cf90e857 |+| 0x11f417b484b93d55 |+| 0x11ef60c439e48293 |+| 0x11eaa9d3ef12b811 |+| done
private theorem cost_2_0 : Band 2 45 2 0 :=
  0x129f6993dcb54189 |+| 0x129ab3d5c9255132 |+| 0x1295fe17b598511b |+| 0x12914859a20e4144 |+| 0x128c929b8e8721ad |+| 0x1287dcdd7b02f256 |+| 0x1283271f6781b33f |+| 0x127e716154036468 |+| 0x1279bba3408805d1 |+| 0x127505e52d0f977a |+| 0x12705027199a1963 |+| 0x126b9a6906278b8c |+| 0x1266e4aaf2b7edf5 |+| 0x12622eecdf4b409e |+| 0x125d792ecbe18387 |+| 0x1258c370b87ab6b0 |+| 0x12540db2a516da19 |+| 0x124f57f491b5edc2 |+| 0x124aa2367e57f1ab |+| 0x1245ec786afce5d4 |+| 0x124136ba57a4ca3d |+| 0x123c80fc444f9ee6 |+| 0x1237cb3e30fd63cf |+| 0x123315801dae18f8 |+| 0x122e5fc20a61be61 |+| 0x1229aa03f718540a |+| 0x1224f445e3d1d9f3 |+| 0x12203e87d08e501c |+| 0x121b88c9bd4db685 |+| 0x1216d30baa100d2e |+| 0x12121d4d96d55417 |+| 0x120d678f839d8b40 |+| 0x1208b1d17068b2a9 |+| 0x1203fc135d36ca52 |+| 0x11ff46554a07d23b |+| 0x11fa909736dbca64 |+| 0x11f5dad923b2b2cd |+| 0x11f1251b108c8b76 |+| 0x11ec6f5cfd69545f |+| 0x11e7b99eea490d88 |+| 0x11e303e0d72bb6f1 |+| 0x11de4e22c411509a |+| 0x11d99864b0f9da83 |+| done
private theorem cost_2_1 : Band 1 45 2 1 :=
  0x12c47c73ff75feca |+| 0x12bfc6ca2ac2182e |+| 0x12e89eb5e1c5415e |+| 0x131176a198cb5ace |+| 0x133a4e8d4fd4647e |+| 0x1363267906e05e6e |+| 0x138bfe64bdef489e |+| 0x13b4d6507501230e |+| 0x13ddae3c2c15edbe |+| 0x14068627e32da8ae |+| 0x142f5e139a4853de |+| 0x145835ff5165ef4e |+| 0x14810deb08867afe |+| 0x14a9e5d6bfa9f6ee |+| 0x14d2bdc276d0631e |+| 0x14fb95ae2df9bf8e |+| 0x15246d99e5260c3e |+| 0x154d45859c55492e |+| 0x15761d715387765e |+| 0x159ef55d0abc93ce |+| 0x15c7cd48c1f4a17e |+| 0x15f0a534792f9f6e |+| 0x16197d20306d8d9e |+| 0x1642550be7ae6c0e |+| 0x166b2cf79ef23abe |+| 0x169404e35638f9ae |+| 0x16bcdccf0d82a8de |+| 0x16e5b4bac4cf484e |+| 0x170e8ca67c1ed7fe |+| 0x17376492337157ee |+| 0x17603c7deac6c81e |+| 0x17891469a21f288e |+| 0x17b1ec55597a793e |+| 0x17dac44110d8ba2e |+| 0x18039c2cc839eb5e |+| 0x182c74187f9e0cce |+| 0x18554c0437051e7e |+| 0x187e23efee6f206e |+| 0x18a6fbdba5dc129e |+| 0x18cfd3c75d4bf50e |+| 0x18f8abb314bec7be |+| 0x1921839ecc348aae |+| 0x194a5b8a83ad3dde |+| 0x197333763b28e14e |+| done
private theorem cost_3_0 : Band 3 43 3 0 :=
  0x1284e92386e5a80b |+| 0x1280347bd496561a |+| 0x127b7fd42249f469 |+| 0x1276cb2c700082f8 |+| 0x12721684bdba01c7 |+| 0x126d61dd0b7670d6 |+| 0x1268ad355935d025 |+| 0x1263f88da6f81fb4 |+| 0x125f43e5f4bd5f83 |+| 0x125a8f3e42858f92 |+| 0x1255da969050afe1 |+| 0x125125eede1ec070 |+| 0x124c71472befc13f |+| 0x1247bc9f79c3b24e |+| 0x124307f7c79a939d |+| 0x123e53501574652c |+| 0x12399ea8635126fb |+| 0x1234ea00b130d90a |+| 0x12303558ff137b59 |+| 0x122b80b14cf90de8 |+| 0x1226cc099ae190b7 |+| 0x12221761e8cd03c6 |+| 0x121d62ba36bb6715 |+| 0x1218ae1284acbaa4 |+| 0x1213f96ad2a0fe73 |+| 0x120f44c320983282 |+| 0x120a901b6e9256d1 |+| 0x1205db73bc8f6b60 |+| 0x120126cc0a8f702f |+| 0x11fc72245892653e |+| 0x11f7bd7ca6984a8d |+| 0x11f308d4f4a1201c |+| 0x11ee542d42ace5eb |+| 0x11e99f8590bb9bfa |+| 0x11e4eadddecd4249 |+| 0x11e036362ce1d8d8 |+| 0x11db818e7af95fa7 |+| 0x11d6cce6c913d6b6 |+| 0x11d2183f17313e05 |+| 0x11cd639765519594 |+| done
private theorem cost_3_1 : Band 2 43 3 1 :=
  0x138dc11a03e46605 |+| 0x13890c7c70f44d19 |+| 0x144ecc4f916fb31b |+| 0x15148c22b1ee095d |+| 0x15da4bf5d26f4fdf |+| 0x16a00bc8f2f386a1 |+| 0x1765cb9c137aada3 |+| 0x182b8b6f3404c4e5 |+| 0x18f14b425491cc67 |+| 0x19b70b157521c429 |+| 0x1a7ccae895b4ac2b |+| 0x1b428abbb64a846d |+| 0x1c084a8ed6e34cef |+| 0x1cce0a61f77f05b1 |+| 0x1d93ca35181daeb3 |+| 0x1e598a0838bf47f5 |+| 0x1f1f49db5963d177 |+| 0x1fe509ae7a0b4b39 |+| 0x20aac9819ab5b53b |+| 0x21708954bb630f7d |+| 0x22364927dc1359ff |+| 0x22fc08fafcc694c1 |+| 0x23c1c8ce1d7cbfc3 |+| 0x248788a13e35db05 |+| 0x254d48745ef1e687 |+| 0x261308477fb0e249 |+| 0x26d8c81aa072ce4b |+| 0x279e87edc137aa8d |+| 0x286447c0e1ff770f |+| 0x292a079402ca33d1 |+| 0x29efc7672397e0d3 |+| 0x2ab5873a44687e15 |+| 0x2b7b470d653c0b97 |+| 0x2c4106e086128959 |+| 0x2d06c6b3a6ebf75b |+| 0x2dcc8686c7c8559d |+| 0x2e924659e8a7a41f |+| 0x2f58062d0989e2e1 |+| 0x301dc6002a6f11e3 |+| 0x30e385d34b573125 |+| 0x31a945a66c4240a7 |+| done
private theorem cost_4_0 : Band 4 41 4 0 :=
  0x126a43e7d61c762b |+| 0x1265907c7b08b1bb |+| 0x1260dd111ff7dd8b |+| 0x125c29a5c4e9f99b |+| 0x1257763a69df05eb |+| 0x1252c2cf0ed7027b |+| 0x124e0f63b3d1ef4b |+| 0x12495bf858cfcc5b |+| 0x1244a88cfdd099ab |+| 0x123ff521a2d4573b |+| 0x123b41b647db050b |+| 0x12368e4aece4a31b |+| 0x1231dadf91f1316b |+| 0x122d27743700affb |+| 0x12287408dc131ecb |+| 0x1223c09d81287ddb |+| 0x121f0d322640cd2b |+| 0x121a59c6cb5c0cbb |+| 0x1215a65b707a3c8b |+| 0x1210f2f0159b5c9b |+| 0x120c3f84babf6ceb |+| 0x12078c195fe66d7b |+| 0x1202d8ae05105e4b |+| 0x11fe2542aa3d3f5b |+| 0x11f971d74f6d10ab |+| 0x11f4be6bf49fd23b |+| 0x11f00b0099d5840b |+| 0x11eb57953f0e261b |+| 0x11e6a429e449b86b |+| 0x11e1f0be89883afb |+| 0x11dd3d532ec9adcb |+| 0x11d889e7d40e10db |+| 0x11d3d67c7955642b |+| 0x11cf23111e9fa7bb |+| 0x11ca6fa5c3ecdb8b |+| 0x11c5bc3a693cff9b |+| 0x11c108cf0e9013eb |+| done
private theorem cost_4_1 : Band 3 41 4 1 :=
  0x14fde06743508d9c |+| 0x14f92cfbe81f317b |+| 0x1660e49138cbe2f2 |+| 0x17c89c26897b84a9 |+| 0x193053bbda2e16a0 |+| 0x1a980b512ae398d7 |+| 0x1bffc2e67b9c0b4e |+| 0x1d677a7bcc576e05 |+| 0x1ecf32111d15c0fc |+| 0x2036e9a66dd70433 |+| 0x219ea13bbe9b37aa |+| 0x230658d10f625b61 |+| 0x246e1066602c6f58 |+| 0x25d5c7fbb0f9738f |+| 0x273d7f9101c96806 |+| 0x28a53726529c4cbd |+| 0x2a0ceebba37221b4 |+| 0x2b74a650f44ae6eb |+| 0x2cdc5de645269c62 |+| 0x2e44157b96054219 |+| 0x2fabcd10e6e6d810 |+| 0x311384a637cb5e47 |+| 0x327b3c3b88b2d4be |+| 0x33e2f3d0d99d3b75 |+| 0x354aab662a8a926c |+| 0x36b262fb7b7ad9a3 |+| 0x381a1a90cc6e111a |+| 0x3981d2261d6438d1 |+| 0x3ae989bb6e5d50c8 |+| 0x3c514150bf5958ff |+| 0x3db8f8e610585176 |+| 0x3f20b07b615a3a2d |+| 0x40886810b25f1324 |+| 0x41f01fa60366dc5b |+| 0x4357d73b547195d2 |+| 0x44bf8ed0a57f3f89 |+| 0x46274665f68fd980 |+| 0x478efdfb47a363b7 |+| done
private theorem cost_4_2 : Band 2 41 4 2 :=
  0x162f310b5258afb7 |+| 0x162a7dc5ed20ca91 |+| 0x1625ca8087ea5d8b |+| 0x1834887168d7bc41 |+| 0x1a43466249d3cc37 |+| 0x1c5204532ade8d6d |+| 0x1e60c2440bf7ffe3 |+| 0x206f8034ed202399 |+| 0x227e3e25ce56f88f |+| 0x248cfc16af9c7ec5 |+| 0x269bba0790f0b63b |+| 0x28aa77f872539ef1 |+| 0x2ab935e953c538e7 |+| 0x2cc7f3da3545841d |+| 0x2ed6b1cb16d48093 |+| 0x30e56fbbf8722e49 |+| 0x32f42dacda1e8d3f |+| 0x3502eb9dbbd99d75 |+| 0x3711a98e9da35eeb |+| 0x3920677f7f7bd1a1 |+| 0x3b2f25706162f597 |+| 0x3d3de3614358cacd |+| 0x3f4ca152255d5143 |+| 0x415b5f43077088f9 |+| 0x436a1d33e99271ef |+| 0x4578db24cbc30c25 |+| 0x47879915ae02579b |+| 0x4996570690505451 |+| 0x4ba514f772ad0247 |+| 0x4db3d2e85518617d |+| 0x4fc290d9379271f3 |+| 0x51d14eca1a1b33a9 |+| 0x53e00cbafcb2a69f |+| 0x55eecaabdf58cad5 |+| 0x57fd889cc20da04b |+| 0x5a0c468da4d12701 |+| 0x5c1b047e87a35ef7 |+| 0x5e29c26f6a84482d |+| 0x603880604d73e2a3 |+| done
private theorem cost_5_0 : Band 5 39 5 0 :=
  0x124fc9084cac5bd8 |+| 0x124b16b352d935ce |+| 0x1246645e59090004 |+| 0x1241b2095f3bba7a |+| 0x123cffb465716530 |+| 0x12384d5f6baa0026 |+| 0x12339b0a71e58b5c |+| 0x122ee8b5782406d2 |+| 0x122a36607e657288 |+| 0x1225840b84a9ce7e |+| 0x1220d1b68af11ab4 |+| 0x121c1f61913b572a |+| 0x12176d0c978883e0 |+| 0x1212bab79dd8a0d6 |+| 0x120e0862a42bae0c |+| 0x1209560daa81ab82 |+| 0x1204a3b8b0da9938 |+| 0x11fff163b736772e |+| 0x11fb3f0ebd954564 |+| 0x11f68cb9c3f703da |+| 0x11f1da64ca5bb290 |+| 0x11ed280fd0c35186 |+| 0x11e875bad72de0bc |+| 0x11e3c365dd9b6032 |+| 0x11df1110e40bcfe8 |+| 0x11da5ebbea7f2fde |+| 0x11d5ac66f0f58014 |+| 0x11d0fa11f76ec08a |+| 0x11cc47bcfdeaf140 |+| 0x11c79568046a1236 |+| 0x11c2e3130aec236c |+| 0x11be30be117124e2 |+| 0x11b97e6917f91698 |+| 0x11b4cc141e83f88e |+| done
private theorem cost_5_1 : Band 4 39 5 1 :=
  0x1710275e96c80f72 |+| 0x170b74ff7d5a8101 |+| 0x19152431083d8ed2 |+| 0x1b1ed36293238ce3 |+| 0x1d2882941e0c7b34 |+| 0x1f3231c5a8f859c5 |+| 0x213be0f733e72896 |+| 0x23459028bed8e7a7 |+| 0x254f3f5a49cd96f8 |+| 0x2758ee8bd4c53689 |+| 0x29629dbd5fbfc65a |+| 0x2b6c4ceeeabd466b |+| 0x2d75fc2075bdb6bc |+| 0x2f7fab5200c1174d |+| 0x31895a838bc7681e |+| 0x339309b516d0a92f |+| 0x359cb8e6a1dcda80 |+| 0x37a668182cebfc11 |+| 0x39b01749b7fe0de2 |+| 0x3bb9c67b43130ff3 |+| 0x3dc375acce2b0244 |+| 0x3fcd24de5945e4d5 |+| 0x41d6d40fe463b7a6 |+| 0x43e083416f847ab7 |+| 0x45ea3272faa82e08 |+| 0x47f3e1a485ced199 |+| 0x49fd90d610f8656a |+| 0x4c0740079c24e97b |+| 0x4e10ef3927545dcc |+| 0x501a9e6ab286c25d |+| 0x52244d9c3dbc172e |+| 0x542dfccdc8f45c3f |+| 0x5637abff542f9190 |+| 0x58415b30df6db721 |+| 0x5a4b0a626aaeccf2 |+| done
private theorem cost_5_2 : Band 3 39 5 2 :=
  0x1abf34e9d27cba04 |+| 0x1aba82b0af08a28e |+| 0x1ab5d0778b960338 |+| 0x1e54680e7c2a31fc |+| 0x21f2ffa56ccd1200 |+| 0x2591973c5d7ea344 |+| 0x29302ed34e3ee5c8 |+| 0x2ccec66a3f0dd98c |+| 0x306d5e012feb7e90 |+| 0x340bf59820d7d4d4 |+| 0x37aa8d2f11d2dc58 |+| 0x3b4924c602dc951c |+| 0x3ee7bc5cf3f4ff20 |+| 0x428653f3e51c1a64 |+| 0x4624eb8ad651e6e8 |+| 0x49c38321c79664ac |+| 0x4d621ab8b8e993b0 |+| 0x5100b24faa4b73f4 |+| 0x549f49e69bbc0578 |+| 0x583de17d8d3b483c |+| 0x5bdc79147ec93c40 |+| 0x5f7b10ab7065e184 |+| 0x6319a84262113808 |+| 0x66b83fd953cb3fcc |+| 0x6a56d7704593f8d0 |+| 0x6df56f07376b6314 |+| 0x7194069e29517e98 |+| 0x75329e351b464b5c |+| 0x78d135cc0d49c960 |+| 0x7c6fcd62ff5bf8a4 |+| 0x800e64f9f17cd928 |+| 0x83acfc90e3ac6aec |+| 0x874b9427d5eaadf0 |+| 0x8aea2bbec837a234 |+| 0x8e88c355ba9347b8 |+| 0x92275aecacfd9e7c |+| done
private theorem cost_6_0 : Band 6 37 6 0 :=
  0x123530257bff2de1 |+| 0x12307f0cd9679558 |+| 0x122bcdf436d2ed0f |+| 0x12271cdb94413506 |+| 0x12226bc2f1b26d3d |+| 0x121dbaaa4f2695b4 |+| 0x12190991ac9dae6b |+| 0x121458790a17b762 |+| 0x120fa7606794b099 |+| 0x120af647c5149a10 |+| 0x1206452f229773c7 |+| 0x12019416801d3dbe |+| 0x11fce2fddda5f7f5 |+| 0x11f831e53b31a26c |+| 0x11f380cc98c03d23 |+| 0x11eecfb3f651c81a |+| 0x11ea1e9b53e64351 |+| 0x11e56d82b17daec8 |+| 0x11e0bc6a0f180a7f |+| 0x11dc0b516cb55676 |+| 0x11d75a38ca5592ad |+| 0x11d2a92027f8bf24 |+| 0x11cdf807859edbdb |+| 0x11c946eee347e8d2 |+| 0x11c495d640f3e609 |+| 0x11bfe4bd9ea2d380 |+| 0x11bb33a4fc54b137 |+| 0x11b6828c5a097f2e |+| 0x11b1d173b7c13d65 |+| 0x11ad205b157bebdc |+| 0x11a86f4273398a93 |+| done
private theorem cost_6_1 : Band 5 37 6 1 :=
  0x19c44010683bb6da |+| 0x19bf8ee3868ce534 |+| 0x1c6b35d741a13e7a |+| 0x1f16dccafcb88800 |+| 0x21c283beb7d2c1c6 |+| 0x246e2ab272efebcc |+| 0x2719d1a62e100612 |+| 0x29c57899e9331098 |+| 0x2c711f8da4590b5e |+| 0x2f1cc6815f81f664 |+| 0x31c86d751aadd1aa |+| 0x34741468d5dc9d30 |+| 0x371fbb5c910e58f6 |+| 0x39cb62504c4304fc |+| 0x3c770944077aa142 |+| 0x3f22b037c2b52dc8 |+| 0x41ce572b7df2aa8e |+| 0x4479fe1f39331794 |+| 0x4725a512f47674da |+| 0x49d14c06afbcc260 |+| 0x4c7cf2fa6b060026 |+| 0x4f2899ee26522e2c |+| 0x51d440e1e1a14c72 |+| 0x547fe7d59cf35af8 |+| 0x572b8ec9584859be |+| 0x59d735bd13a048c4 |+| 0x5c82dcb0cefb280a |+| 0x5f2e83a48a58f790 |+| 0x61da2a9845b9b756 |+| 0x6485d18c011d675c |+| 0x6731787fbc8407a2 |+| 0x69dd1f7377ed9828 |+| done
private theorem cost_6_2 : Band 4 37 6 2 :=
  0x20ee14e3048b3771 |+| 0x20e963dc18d5dcc6 |+| 0x20e4b2d52d21fa3b |+| 0x261833ecf41607b0 |+| 0x2b4bb504bb18c665 |+| 0x307f361c822a365a |+| 0x35b2b734494a578f |+| 0x3ae6384c10792a04 |+| 0x4019b963d7b6adb9 |+| 0x454d3a7b9f02e2ae |+| 0x4a80bb93665dc8e3 |+| 0x4fb43cab2dc76058 |+| 0x54e7bdc2f53fa90d |+| 0x5a1b3edabcc6a302 |+| 0x5f4ebff2845c4e37 |+| 0x6482410a4c00aaac |+| 0x69b5c22213b3b861 |+| 0x6ee94339db757756 |+| 0x741cc451a345e78b |+| 0x795045696b250900 |+| 0x7e83c6813312dbb5 |+| 0x83b74798fb0f5faa |+| 0x88eac8b0c31a94df |+| 0x8e1e49c88b347b54 |+| 0x9351cae0535d1309 |+| 0x98854bf81b945bfe |+| 0x9db8cd0fe3da5633 |+| 0xa2ec4e27ac2f01a8 |+| 0xa81fcf3f74925e5d |+| 0xad5350573d046c52 |+| 0xb286d16f05852b87 |+| 0xb7ba5286ce149bfc |+| 0xbcedd39e96b2bdb1 |+| done
private theorem cost_6_3 : Band 3 37 6 3 :=
  0x22c66becc4fb81be |+| 0x22c1bb0bcf3f9e0e |+| 0x22bd0a2ad985327e |+| 0x22b85949e3cc3f0e |+| 0x2892e19befdfa486 |+| 0x2e6d69edfc193d3e |+| 0x3447f24008790936 |+| 0x3a227a9214ff086e |+| 0x3ffd02e421ab3ae6 |+| 0x45d78b362e7da09e |+| 0x4bb213883b763996 |+| 0x518c9bda489505ce |+| 0x5767242c55da0546 |+| 0x5d41ac7e634537fe |+| 0x631c34d070d69df6 |+| 0x68f6bd227e8e372e |+| 0x6ed145748c6c03a6 |+| 0x74abcdc69a70035e |+| 0x7a865618a89a3656 |+| 0x8060de6ab6ea9c8e |+| 0x863b66bcc5613606 |+| 0x8c15ef0ed3fe02be |+| 0x91f07760e2c102b6 |+| 0x97caffb2f1aa35ee |+| 0x9da5880500b99c66 |+| 0xa38010570fef361e |+| 0xa95a98a91f4b0316 |+| 0xaf3520fb2ecd034e |+| 0xb50fa94d3e7536c6 |+| 0xbaea319f4e439d7e |+| 0xc0c4b9f15e383776 |+| 0xc69f42436e5304ae |+| 0xcc79ca957e940526 |+| 0xd25452e78efb38de |+| done
private theorem cost_7_0 : Band 7 35 7 0 :=
  0x121abad6beee92b9 |+| 0x12160ad47d979896 |+| 0x12115ad23c438eb3 |+| 0x120caacffaf27510 |+| 0x1207facdb9a44bad |+| 0x12034acb7859128a |+| 0x11fe9ac93710c9a7 |+| 0x11f9eac6f5cb7104 |+| 0x11f53ac4b48908a1 |+| 0x11f08ac27349907e |+| 0x11ebdac0320d089b |+| 0x11e72abdf0d370f8 |+| 0x11e27abbaf9cc995 |+| 0x11ddcab96e691272 |+| 0x11d91ab72d384b8f |+| 0x11d46ab4ec0a74ec |+| 0x11cfbab2aadf8e89 |+| 0x11cb0ab069b79866 |+| 0x11c65aae28929283 |+| 0x11c1aaabe7707ce0 |+| 0x11bcfaa9a651577d |+| 0x11b84aa76535225a |+| 0x11b39aa5241bdd77 |+| 0x11aeeaa2e30588d4 |+| 0x11aa3aa0a1f22471 |+| 0x11a58a9e60e1b04e |+| 0x11a0da9c1fd42c6b |+| 0x119c2a99dec998c8 |+| done
private theorem cost_7_1 : Band 6 35 7 1 :=
  0x1d1a79a439fe33c3 |+| 0x1d15c9839a132fcd |+| 0x206368138f5de56d |+| 0x23b106a384ab8b4d |+| 0x26fea53379fc216d |+| 0x2a4c43c36f4fa7cd |+| 0x2d99e25364a61e6d |+| 0x30e780e359ff854d |+| 0x34351f734f5bdc6d |+| 0x3782be0344bb23cd |+| 0x3ad05c933a1d5b6d |+| 0x3e1dfb232f82834d |+| 0x416b99b324ea9b6d |+| 0x44b938431a55a3cd |+| 0x4806d6d30fc39c6d |+| 0x4b5475630534854d |+| 0x4ea213f2faa85e6d |+| 0x51efb282f01f27cd |+| 0x553d5112e598e16d |+| 0x588aefa2db158b4d |+| 0x5bd88e32d095256d |+| 0x5f262cc2c617afcd |+| 0x6273cb52bb9d2a6d |+| 0x65c169e2b125954d |+| 0x690f0872a6b0f06d |+| 0x6c5ca7029c3f3bcd |+| 0x6faa459291d0776d |+| 0x72f7e4228764a34d |+| 0x764582b27cfbbf6d |+| done
private theorem cost_7_2 : Band 5 35 7 2 :=
  0x28b20e44f0d3a259 |+| 0x28ad5e4a46e2155e |+| 0x28a8ae4f9cf20083 |+| 0x2f7118c2444afd8e |+| 0x36398334ebb2abd9 |+| 0x3d01eda793290b64 |+| 0x43ca581a3aae1c2f |+| 0x4a92c28ce241de3a |+| 0x515b2cff89e45185 |+| 0x5823977231957610 |+| 0x5eec01e4d9554bdb |+| 0x65b46c578123d2e6 |+| 0x6c7cd6ca29010b31 |+| 0x7345413cd0ecf4bc |+| 0x7a0dabaf78e78f87 |+| 0x80d6162220f0db92 |+| 0x879e8094c908d8dd |+| 0x8e66eb07712f8768 |+| 0x952f557a1964e733 |+| 0x9bf7bfecc1a8f83e |+| 0xa2c02a5f69fbba89 |+| 0xa98894d2125d2e14 |+| 0xb050ff44bacd52df |+| 0xb71969b7634c28ea |+| 0xbde1d42a0bd9b035 |+| 0xc4aa3e9cb475e8c0 |+| 0xcb72a90f5d20d28b |+| 0xd23b138205da6d96 |+| 0xd9037df4aea2b9e1 |+| 0xdfcbe8675779b76c |+| done
private theorem cost_7_3 : Band 4 35 7 3 :=
  0x2df605ca7f64b48b |+| 0x2df155f5cb6c9e8b |+| 0x2deca621177600ab |+| 0x2de7f64c6380daeb |+| 0x36454a542150295d |+| 0x3ea29e5bdf45ab0f |+| 0x46fff2639d616001 |+| 0x4f5d466b5ba34833 |+| 0x57ba9a731a0b63a5 |+| 0x6017ee7ad899b257 |+| 0x68754282974e3449 |+| 0x70d2968a5628e97b |+| 0x792fea921529d1ed |+| 0x818d3e99d450ed9f |+| 0x89ea92a1939e3c91 |+| 0x9247e6a95311bec3 |+| 0x9aa53ab112ab7435 |+| 0xa3028eb8d26b5ce7 |+| 0xab5fe2c0925178d9 |+| 0xb3bd36c8525dc80b |+| 0xbc1a8ad012904a7d |+| 0xc477ded7d2e9002f |+| 0xccd532df9367e921 |+| 0xd53286e7540d0553 |+| 0xdd8fdaef14d854c5 |+| 0xe5ed2ef6d5c9d777 |+| 0xee4a82fe96e18d69 |+| 0xf6a7d706581f769b |+| 0xff052b0e1983930d |+| 0x107627f15db0de2bf |+| 0x10fbfd31d9cbe65b1 |+| done
private theorem cost_8_0 : Band 8 31 8 0 :=
  0x12002e4cce5d68ab |+| 0x11fb7f86e441fc09 |+| 0x11f6d0c0fa297fa7 |+| 0x11f221fb1013f385 |+| 0x11ed7335260157a3 |+| 0x11e8c46f3bf1ac01 |+| 0x11e415a951e4f09f |+| 0x11df66e367db257d |+| 0x11dab81d7dd44a9b |+| 0x11d6095793d05ff9 |+| 0x11d15a91a9cf6597 |+| 0x11ccabcbbfd15b75 |+| 0x11c7fd05d5d64193 |+| 0x11c34e3febde17f1 |+| 0x11be9f7a01e8de8f |+| 0x11b9f0b417f6956d |+| 0x11b541ee2e073c8b |+| 0x11b09328441ad3e9 |+| 0x11abe4625a315b87 |+| 0x11a7359c704ad365 |+| 0x11a286d686673b83 |+| 0x119dd8109c8693e1 |+| 0x1199294ab2a8dc7f |+| done
private theorem cost_8_1 : Band 7 31 8 1 :=
  0x21128bba9d795afc |+| 0x210ddccc354d13d1 |+| 0x24fd731e5ac914e6 |+| 0x28ed09708048063b |+| 0x2cdc9fc2a5c9e7d0 |+| 0x30cc3614cb4eb9a5 |+| 0x34bbcc66f0d67bba |+| 0x38ab62b916612e0f |+| 0x3c9af90b3beed0a4 |+| 0x408a8f5d617f6379 |+| 0x447a25af8712e68e |+| 0x4869bc01aca959e3 |+| 0x4c595253d242bd78 |+| 0x5048e8a5f7df114d |+| 0x54387ef81d7e5562 |+| 0x5828154a432089b7 |+| 0x5c17ab9c68c5ae4c |+| 0x600741ee8e6dc321 |+| 0x63f6d840b418c836 |+| 0x67e66e92d9c6bd8b |+| 0x6bd604e4ff77a320 |+| 0x6fc59b37252b78f5 |+| 0x73b531894ae23f0a |+| 0x77a4c7db709bf55f |+| done
private theorem cost_8_2 : Band 6 31 8 2 :=
  0x320acb200146c60f |+| 0x32061c578f13f5df |+| 0x32016d8f1ce29dcf |+| 0x3a5ec1829a9b798b |+| 0x42bc157618630687 |+| 0x4b196969963944c3 |+| 0x5376bd5d141e343f |+| 0x5bd411509211d4fb |+| 0x64316544101426f7 |+| 0x6c8eb9378e252a33 |+| 0x74ec0d2b0c44deaf |+| 0x7d49611e8a73446b |+| 0x85a6b51208b05b67 |+| 0x8e04090586fc23a3 |+| 0x96615cf905569d1f |+| 0x9ebeb0ec83bfc7db |+| 0xa71c04e00237a3d7 |+| 0xaf7958d380be3113 |+| 0xb7d6acc6ff536f8f |+| 0xc03400ba7df75f4b |+| 0xc89154adfcaa0047 |+| 0xd0eea8a17b6b5283 |+| 0xd94bfc94fa3b55ff |+| 0xe1a95088791a0abb |+| 0xea06a47bf80770b7 |+| done
private theorem cost_8_3 : Band 5 31 8 3 :=
  0x3bbc7d875e8b92ec |+| 0x3bb7cee4e25239b7 |+| 0x3bb32042661a58a2 |+| 0x3bae719fe9e3efad |+| 0x4693a138202835bc |+| 0x5178d0d05692af0b |+| 0x5c5e00688d235b9a |+| 0x67433000c3da3b69 |+| 0x72285f98fab74e78 |+| 0x7d0d8f3131ba94c7 |+| 0x87f2bec968e40e56 |+| 0x92d7ee61a033bb25 |+| 0x9dbd1df9d7a99b34 |+| 0xa8a24d920f45ae83 |+| 0xb3877d2a4707f512 |+| 0xbe6cacc27ef06ee1 |+| 0xc951dc5ab6ff1bf0 |+| 0xd4370bf2ef33fc3f |+| 0xdf1c3b8b278f0fce |+| 0xea016b236010569d |+| 0xf4e69abb98b7d0ac |+| 0xffcbca53d1857dfb |+| 0x10ab0f9ec0a795e8a |+| 0x11596298443937259 |+| 0x1207b591c7cd3b968 |+| 0x12b6088b4b63a33b7 |+| done
private theorem cost_8_4 : Band 4 31 8 4 :=
  0x3e3bddaec554260b |+| 0x3e372f323f1443d1 |+| 0x3e3280b5b8d5d9b7 |+| 0x3e2dd2393298e7bd |+| 0x3e2923bcac5d6de3 |+| 0x49b55baa999fb49d |+| 0x55419398872b7197 |+| 0x60cdcb867500a4d1 |+| 0x6c5a0374631f4e4b |+| 0x77e63b6251876e05 |+| 0x83727350403903ff |+| 0x8efeab3e2f341039 |+| 0x9a8ae32c1e7892b3 |+| 0xa6171b1a0e068b6d |+| 0xb1a35307fdddfa67 |+| 0xbd2f8af5edfedfa1 |+| 0xc8bbc2e3de693b1b |+| 0xd447fad1cf1d0cd5 |+| 0xdfd432bfc01a54cf |+| 0xeb606aadb1611309 |+| 0xf6eca29ba2f14783 |+| 0x10278da8994caf23d |+| 0x10e05127786ee1337 |+| 0x119914a65795aaa71 |+| 0x1251d82536c10b7eb |+| 0x130a9ba415f103ba5 |+| 0x13c35f22f5259359f |+| done
private theorem cost_9_0 : Band 9 27 9 0 :=
  0x11e2b18b03e6e42d |+| 0x11de04017107050c |+| 0x11d95677de2a162b |+| 0x11d4a8ee4b50178a |+| 0x11cffb64b8790929 |+| 0x11cb4ddb25a4eb08 |+| 0x11c6a05192d3bd27 |+| 0x11c1f2c800057f86 |+| 0x11bd453e6d3a3225 |+| 0x11b897b4da71d504 |+| 0x11b3ea2b47ac6823 |+| 0x11af3ca1b4e9eb82 |+| 0x11aa8f18222a5f21 |+| 0x11a5e18e8f6dc300 |+| 0x11a13404fcb4171f |+| 0x119c867b69fd5b7e |+| 0x1197d8f1d749901d |+| 0x11932b684498b4fc |+| done
private theorem cost_9_1 : Band 8 27 9 1 :=
  0x25acb7eaed86d2f8 |+| 0x25a80a08c71e597d |+| 0x2a3997f726d0b6ec |+| 0x2ecb25e58686049b |+| 0x335cb3d3e63e428a |+| 0x37ee41c245f970b9 |+| 0x3c7fcfb0a5b78f28 |+| 0x41115d9f05789dd7 |+| 0x45a2eb8d653c9cc6 |+| 0x4a34797bc5038bf5 |+| 0x4ec6076a24cd6b64 |+| 0x53579558849a3b13 |+| 0x57e92346e469fb02 |+| 0x5c7ab135443cab31 |+| 0x610c3f23a4124ba0 |+| 0x659dcd1203eadc4f |+| 0x6a2f5b0063c65d3e |+| 0x6ec0e8eec3a4ce6d |+| 0x735276dd23862fdc |+| done
private theorem cost_9_2 : Band 7 27 9 2 :=
  0x3cf89a9bb8375282 |+| 0x3cf3ecdf87c85002 |+| 0x3cef3f23575ac5a2 |+| 0x46e17c71b57890f4 |+| 0x50d3b9c013a50d86 |+| 0x5ac5f70e71e03b58 |+| 0x64b8345cd02a1a6a |+| 0x6eaa71ab2e82aabc |+| 0x789caef98ce9ec4e |+| 0x828eec47eb5fdf20 |+| 0x8c81299649e48332 |+| 0x967366e4a877d884 |+| 0xa065a4330719df16 |+| 0xaa57e18165ca96e8 |+| 0xb44a1ecfc489fffa |+| 0xbe3c5c1e23581a4c |+| 0xc82e996c8234e5de |+| 0xd220d6bae12062b0 |+| 0xdc131409401a90c2 |+| 0xe60551579f237014 |+| done
private theorem cost_9_3 : Band 6 27 9 3 :=
  0x4c0b00bc9a0177b4 |+| 0x4c0653265f8bec2f |+| 0x4c01a5902517d8ca |+| 0x4bfcf7f9eaa53d85 |+| 0x596a02fca3638c16 |+| 0x66d70dff5c480de7 |+| 0x744419021552c2f8 |+| 0x81b12404ce83ab49 |+| 0x8f1e2f0787dac6da |+| 0x9c8b3a0a415815ab |+| 0xa9f8450cfafb97bc |+| 0xb765500fb4c54d0d |+| 0xc4d25b126eb5359e |+| 0xd23f661528cb516f |+| 0xdfac7117e307a080 |+| 0xed197c1a9d6a22d1 |+| 0xfa86871d57f2d862 |+| 0x107f3922012a1c133 |+| 0x115609d22cd76dd44 |+| 0x122cda82588722c95 |+| 0x1303ab3284393af26 |+| done
private theorem cost_9_4 : Band 5 27 9 4 :=
  0x52e3e5b4c6a28fa8 |+| 0x52df384482267b1e |+| 0x52da8ad43dabdeb4 |+| 0x52d5dd63f932ba6a |+| 0x52d12ff3b4bb0e40 |+| 0x61d325f7f1b4dc90 |+| 0x70d51bfc2ef82120 |+| 0x7fd712006c84dbf0 |+| 0x8ed90804aa5b0d00 |+| 0x9ddafe08e87ab450 |+| 0xacdcf40d26e3d1e0 |+| 0xbbdeea11659665b0 |+| 0xcae0e015a4926fc0 |+| 0xd9e2d619e3d7f010 |+| 0xe8e4cc1e2366e6a0 |+| 0xf7e6c222633f5370 |+| 0x106e8b826a3613680 |+| 0x115eaae2ae3cc8fd0 |+| 0x124eca42f24815f60 |+| 0x133ee9a33657fa530 |+| 0x142f09037a6c76140 |+| 0x151f2863be8589390 |+| done
private theorem cost_10_0 : Band 10 20 10 0 :=
  0x11c82e1bdf8e6ac4 |+| 0x11c381cea3ea1924 |+| 0x11bed5816848b7c4 |+| 0x11ba29342caa46a4 |+| 0x11b57ce6f10ec5c4 |+| 0x11b0d099b5763524 |+| 0x11ac244c79e094c4 |+| 0x11a777ff3e4de4a4 |+| 0x11a2cbb202be24c4 |+| 0x119e1f64c7315524 |+| done
private theorem cost_10_1 : Band 9 20 10 1 :=
  0x2ae8c365e3097a02 |+| 0x2ae416b5f45fbd52 |+| 0x30179c6684436636 |+| 0x354b22171429ff5a |+| 0x3a7ea7c7a41388be |+| 0x3fb22d7834000262 |+| 0x44e5b328c3ef6c46 |+| 0x4a1938d953e1c66a |+| 0x4f4cbe89e3d710ce |+| 0x5480443a73cf4b72 |+| 0x59b3c9eb03ca7656 |+| done
private theorem cost_10_2 : Band 8 20 10 2 :=
  0x497b3458a70f1c81 |+| 0x497687ceae5ed6cc |+| 0x4971db44b5b00937 |+| 0x54f90213ea2db33a |+| 0x608028e31eba0e7d |+| 0x6c074fb253551b00 |+| 0x778e768187fed8c3 |+| 0x83159d50bcb747c6 |+| 0x8e9cc41ff17e6809 |+| 0x9a23eaef2654398c |+| 0xa5ab11be5b38bc4f |+| 0xb132388d902bf052 |+| done
private theorem cost_10_3 : Band 7 20 10 3 :=
  0x5ee1397a9bb72e36 |+| 0x5edc8d1699005f7c |+| 0x5ed7e0b2964b08e2 |+| 0x5ed3344e93972a68 |+| 0x6ec81ae1c4ca7096 |+| 0x7ebd0174f623ea04 |+| 0x8eb1e80827a396b2 |+| 0x9ea6ce9b594976a0 |+| 0xae9bb52e8b1589ce |+| 0xbe909bc1bd07d03c |+| 0xce858254ef2049ea |+| 0xde7a68e8215ef6d8 |+| 0xee6f4f7b53c3d706 |+| done
private theorem cost_10_4 : Band 6 20 10 4 :=
  0x6b1acdaf5b6862fd |+| 0x6b1621714eab0b3e |+| 0x6b11753341ef2b9f |+| 0x6b0cc8f53534c420 |+| 0x6b081cb7287bd4c1 |+| 0x7d84e0ac7be6394a |+| 0x9001a4a1cf9a1413 |+| 0xa27e68972397651c |+| 0xb4fb2c8c77de2c65 |+| 0xc777f081cc6e69ee |+| 0xd9f4b47721481db7 |+| 0xec71786c766b47c0 |+| 0xfeee3c61cbd7e809 |+| 0x1116b0057218dfe92 |+| done
private theorem cost_10_5 : Band 5 20 10 5 :=
  0x6e413ac03795386e |+| 0x6e3c8ea820d157aa |+| 0x6e37e2900a0eef06 |+| 0x6e333677f34dfe82 |+| 0x6e2e8a5fdc8e861e |+| 0x6e29de47c5d085da |+| 0x814dabff3e0fbae6 |+| 0x947179b6b6c76a32 |+| 0xa795476e2ff793be |+| 0xbab91525a9a0378a |+| 0xcddce2dd23c15596 |+| 0xe100b0949e5aede2 |+| 0xf4247e4c196d006e |+| 0x107484c0394f78d3a |+| 0x11a6c19bb10fa9446 |+| done
private theorem cost_11_0 : Band 11 12 11 0 :=
  0x11aaba74e15096eb |+| done
private theorem cost_11_1 : Band 10 12 11 1 :=
  0x30c3d52ed79c8490 |+| 0x30bf29b120b184ab |+| done
private theorem cost_11_2 : Band 9 12 11 2 :=
  0x5792d9ee28a7ca7f |+| 0x578e2e7071bb527a |+| 0x578982f2bad05295 |+| done
private theorem cost_11_3 : Band 8 12 11 3 :=
  0x743f76e8e5ff6661 |+| 0x743acb91250c6557 |+| 0x74362039641adc6d |+| 0x743174e1a32acba3 |+| done
private theorem cost_11_4 : Band 7 12 11 4 :=
  0x86ccb382ea78db55 |+| 0x86c808511f7f5146 |+| 0x86c35d1f54873f57 |+| 0x86beb1ed8990a588 |+| 0x86ba06bbbe9b83d9 |+| done
private theorem cost_11_5 : Band 6 12 11 5 :=
  0x8f3a8a83f9f640c3 |+| 0x8f35df7824f62daf |+| 0x8f31346c4ff792bb |+| 0x8f2c89607afa6fe7 |+| 0x8f27de54a5fec533 |+| 0x8f233348d104929f |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 11) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 24351673727005004688 := by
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
