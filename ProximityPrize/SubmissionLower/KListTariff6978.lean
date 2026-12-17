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
    (hv : 48428 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

local notation:65 s:65 " +[" len "," val "]" => extendSum (n := len) (y := val) s rfl

private theorem cutoff_0 : (gap A + 2) * Gq ⟨33, 0, 0⟩ < donorMargin := by
  refine excluded (n := 189) (v := 404736245926) (cofactor_zero 33) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨31, 1, 0⟩ < donorMargin := by
  refine excluded (n := 201) (v := 412159432326) (cofactor_index 31 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨30, 2, 0⟩ < donorMargin := by
  refine excluded (n := 208) (v := 405105706632) (cofactor_index 30 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨28, 3, 0⟩ < donorMargin := by
  refine excluded (n := 223) (v := 407872021567) (cofactor_index 28 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨26, 4, 0⟩ < donorMargin := by
  refine excluded (n := 240) (v := 406852589520) (cofactor_index 26 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨23, 5, 0⟩ < donorMargin := by
  refine excluded (n := 271) (v := 411112090231) (cofactor_index 23 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨19, 6, 0⟩ < donorMargin := by
  refine excluded (n := 326) (v := 412769020314) (cofactor_index 19 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨13, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 411075225610) (cofactor_index 13 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨4, 8, 0⟩ < donorMargin := by
  refine excluded (n := 244) (v := 411638205300) (cofactor_index 4 8 (by decide)) ?_ (by decide)
  decide +kernel
private def cutoff : ℕ → ℕ
  | 0 => 33
  | 1 => 31
  | 2 => 30
  | 3 => 28
  | 4 => 26
  | 5 => 23
  | 6 => 19
  | _ => 13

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
    chartCaps = ⟨29883619, 9043729, 4325262⟩ := by
  have ha : a₀ small = 29883619 := rfl
  have hd : D small = 9043729 := rfl
  have he : e small = 4325262 := by
    have hx : t * (small.C - 1) + k - 2 = 4325262 := rfl
    have hy : D small / 2 = 4521864 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 84562607938380720 := by decide +kernel

private def fee (r n : ℕ) := 82647 * r + 48426 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨29883619, 9043729, 4325262⟩) (componentCap a) + 84562607938380720

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82647 := rfl
  have hgap : gap A = 48426 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 6513121111530252582

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 6513121111530252582)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail


private theorem cost_0_0 : Band 0 33 0 0 :=
  0x42aa79a6ba1a957 |+| 0x428018e82735f13 |+| 0x4255b8299468f23 |+| 0x422b58857ccbde9 |+| 0x4200f8e1655e157 |+| 0x41d6993d4e1f96d |+| 0x41ac3999371062b |+| 0x4181d9f52030791 |+| 0x41577a51097fd9f |+| 0x412d1aacf2fe855 |+| 0x4102bb08dcac7b3 |+| 0x40d85b64c689bb9 |+| 0x40adfbc0b096467 |+| 0x40839c1c9ad21bd |+| 0x40593c78853d3bb |+| 0x402edcd46fd7a61 |+| 0x40047d305aa15af |+| 0x3fda1d8c459a5a5 |+| 0x3fafbde830c2a43 |+| 0x3f855e441c1a389 |+| 0x3f5afea007a1177 |+| 0x3f309efbf35740d |+| 0x3f063f57df3cb4b |+| 0x3edbdfb3cb51731 |+| 0x3eb1800fb7957bf |+| 0x3e87206ba408cf5 |+| 0x3e5cc0c790ab6d3 |+| 0x3e3261237d7d559 |+| 0x3e08017f6a7e887 |+| 0x3ddda1db57af05d |+| 0x3db34237450ecdb |+| 0x3d88e293329de01 |+| 0x3d5e82ef205c3cf |+| done
private theorem cost_1_0 : Band 1 31 1 0 :=
  0x41b18c5c3f385ef |+| 0x418736050832e83 |+| 0x415ce0c84c5d5cd |+| 0x41328b8b90b71bf |+| 0x4108364ed540259 |+| 0x40dde11219f879b |+| 0x40b38bd55ee0185 |+| 0x40893698a3f7017 |+| 0x405ee15be93d351 |+| 0x40348c1f2eb2b33 |+| 0x400a36e274577bd |+| 0x3fdfe1a5ba2b8ef |+| 0x3fb58c69002eec9 |+| 0x3f8b372c466194b |+| 0x3f60e1ef8cc3875 |+| 0x3f368cb2d354c47 |+| 0x3f0c37761a154c1 |+| 0x3ee1e23961051e3 |+| 0x3eb78cfca8243ad |+| 0x3e8d37bfef72a1f |+| 0x3e62e28336f0539 |+| 0x3e388d467e9d4fb |+| 0x3e0e3809c679965 |+| 0x3de3e2cd0e85277 |+| 0x3db98d9056c0031 |+| 0x3d8f38539f2a293 |+| 0x3d64e316e7c399d |+| 0x3d3a8dda308c54f |+| 0x3d10389d79845a9 |+| 0x3ce5e360c2abaab |+| done
private theorem cost_2_0 : Band 2 30 2 0 :=
  0x40b87c133770c3f |+| 0x408e31b6e724cd0 |+| 0x4063e75a9708209 |+| 0x40399cfe471abea |+| 0x400f52a1f75ca73 |+| 0x3fe50845a7cdda4 |+| 0x3fbabde9586e57d |+| 0x3f90738d093e1fe |+| 0x3f662930ba3d327 |+| 0x3f3bded46b6b8f8 |+| 0x3f1194781cc9371 |+| 0x3ee74a1bce56292 |+| 0x3ebcffbf801265b |+| 0x3e92b56331fdecc |+| 0x3e686b06e418be5 |+| 0x3e3e20aa9662da6 |+| 0x3e13d64e48dc40f |+| 0x3de98bf1fb84f20 |+| 0x3dbf4195ae5ced9 |+| 0x3d94f739616433a |+| 0x3d6aacdd149ac43 |+| 0x3d406280c8009f4 |+| 0x3d1618247b95c4d |+| 0x3cebcdc82f5a34e |+| 0x3cc1836be34def7 |+| 0x3c97390f9770f48 |+| 0x3c6ceeb34bc3441 |+| 0x3c42a4570044de2 |+| done
private theorem cost_2_1 : Band 1 30 2 1 :=
  0x430ddfaee74c7ca |+| 0x42e394b12b92a68 |+| 0x458fa890700986a |+| 0x483bbc6fb4afb14 |+| 0x4ae7d04ef985266 |+| 0x4d93e42e3e89e60 |+| 0x503ff80d83bdf02 |+| 0x52ec0becc92144c |+| 0x55981fcc0eb3e3e |+| 0x584433ab5475cd8 |+| 0x5af0478a9a6701a |+| 0x5d9c5b69e087804 |+| 0x60486f4926d7496 |+| 0x62f483286d565d0 |+| 0x65a09707b404bb2 |+| 0x684caae6fae263c |+| 0x6af8bec641ef56e |+| 0x6da4d2a5892b948 |+| 0x7050e684d0971ca |+| 0x72fcfa641831ef4 |+| 0x75a90e435ffc0c6 |+| 0x78552222a7f5740 |+| 0x7b013601f01e262 |+| 0x7dad49e1387622c |+| 0x80595dc080fd69e |+| 0x8305719fc9b3fb8 |+| 0x85b1857f1299d7a |+| 0x885d995e5baefe4 |+| 0x8b09ad3da4f36f6 |+| done
private theorem cost_3_0 : Band 3 28 3 0 :=
  0x3fb6076ce82c885 |+| 0x3f8bc8926e4fa9f |+| 0x3f6189b7f4a2161 |+| 0x3f374add7b23ccb |+| 0x3f0d0c0301d4cdd |+| 0x3ee2cd2888b5197 |+| 0x3eb88e4e0fc4af9 |+| 0x3e8e4f739703903 |+| 0x3e6410991e71bb5 |+| 0x3e39d1bea60f30f |+| 0x3e0f92e42ddbf11 |+| 0x3de55409b5d7fbb |+| 0x3dbb152f3e0350d |+| 0x3d90d654c65df07 |+| 0x3d66977a4ee7da9 |+| 0x3d3c589fd7a10f3 |+| 0x3d1219c560898e5 |+| 0x3ce7daeae9a157f |+| 0x3cbd9c1072e86c1 |+| 0x3c935d35fc5ecab |+| 0x3c691e5b860473d |+| 0x3c3edf810fd9677 |+| 0x3c14a0a699dda59 |+| 0x3bea61cc24112e3 |+| 0x3bc022f1ae74015 |+| done
private theorem cost_3_1 : Band 2 28 3 1 :=
  0x50450317803755d |+| 0x501ac281205cad3 |+| 0x5c8cc5146565d8f |+| 0x68fec7a7aa9e4f3 |+| 0x7570ca3af0060ff |+| 0x81e2ccce359d1b3 |+| 0x8e54cf617b6370f |+| 0x9ac6d1f4c159113 |+| 0xa738d488077dfbf |+| 0xb3aad71b4dd2313 |+| 0xc01cd9ae9455b0f |+| 0xcc8edc41db087b3 |+| 0xd900ded521ea8ff |+| 0xe572e16868fbef3 |+| 0xf1e4e3fbb03c98f |+| 0xfe56e68ef7ac8d3 |+| 0x10ac8e9223f4bcbf |+| 0x1173aebb5871a553 |+| 0x123acee48cf1828f |+| 0x1301ef0dc1745473 |+| 0x13c90f36f5fa1aff |+| 0x14902f602a82d633 |+| 0x15574f895f0e860f |+| 0x161e6fb2939d2a93 |+| 0x16e58fdbc82ec3bf |+| 0x17acb004fcc35193 |+| done
private theorem cost_4_0 : Band 4 26 4 0 :=
  0x3ebd4bc9ee047d9 |+| 0x3e9318714a96b7c |+| 0x3e68e518a7583c7 |+| 0x3e3eb1c004490ba |+| 0x3e147e676169255 |+| 0x3dea4b0ebeb8898 |+| 0x3dc017b61c37383 |+| 0x3d95e45d79e5316 |+| 0x3d6bb104d7c2751 |+| 0x3d417dac35cf034 |+| 0x3d174a53940adbf |+| 0x3ced16faf275ff2 |+| 0x3cc2e3a251106cd |+| 0x3c98b049afda250 |+| 0x3c6e7cf10ed327b |+| 0x3c4449986dfb74e |+| 0x3c1a163fcd530c9 |+| 0x3befe2e72cd9eec |+| 0x3bc5af8e8c901b7 |+| 0x3b9b7c35ec7592a |+| 0x3b7148dd4c8a545 |+| 0x3b471584acce608 |+| done
private theorem cost_4_1 : Band 3 26 4 1 :=
  0x67e35169efb2bfa |+| 0x67b91bb3fb7950b |+| 0x7e41c24230383fc |+| 0x94ca68d06526795 |+| 0xab530f5e9a43fd6 |+| 0xc1dbb5eccf90cbf |+| 0xd8645c7b050ce50 |+| 0xeeed03093ab8489 |+| 0x10575a9977092f6a |+| 0x11bfe5025a69cef3 |+| 0x13286f6b3dcd6324 |+| 0x1490f9d42133ebfd |+| 0x15f9843d049d697e |+| 0x17620ea5e809dba7 |+| 0x18ca990ecb794278 |+| 0x1a332377aeeb9df1 |+| 0x1b9bade09260ee12 |+| 0x1d04384975d932db |+| 0x1e6cc2b259546c4c |+| 0x1fd54d1b3cd29a65 |+| 0x213dd7842053bd26 |+| 0x22a661ed03d7d48f |+| 0x240eec55e75ee0a0 |+| done
private theorem cost_4_2 : Band 2 26 4 2 :=
  0x7aee097a28f243f |+| 0x7ac3d43d44633bf |+| 0x7a999f005febd93 |+| 0x9b8992fdecb3823 |+| 0xbc7986fb7a679fb |+| 0xdd697af9090831b |+| 0xfe596ef69895383 |+| 0x11f4962f4290eb33 |+| 0x1403956f1ba74a2b |+| 0x161294aef4cc706b |+| 0x182193eece005df3 |+| 0x1a30932ea74312c3 |+| 0x1c3f926e80948edb |+| 0x1e4e91ae59f4d23b |+| 0x205d90ee3363dce3 |+| 0x226c902e0ce1aed3 |+| 0x247b8f6de66e480b |+| 0x268a8eadc009a88b |+| 0x28998ded99b3d053 |+| 0x2aa88d2d736cbf63 |+| 0x2cb78c6d4d3475bb |+| 0x2ec68bad270af35b |+| 0x30d58aed00f03843 |+| 0x32e48a2cdae44473 |+| done
private theorem cost_5_0 : Band 5 23 5 0 :=
  0x3dbb2b284171f34 |+| 0x3d9103517473460 |+| 0x3d66db7aa7a3e34 |+| 0x3d3cb3a3db03cb0 |+| 0x3d128bcd0e92fd4 |+| 0x3ce863f642517a0 |+| 0x3cbe3c1f763f414 |+| 0x3c941448aa5c530 |+| 0x3c69ec71dea8af4 |+| 0x3c3fc49b1324560 |+| 0x3c159cc447cf474 |+| 0x3beb74ed7ca9830 |+| 0x3bc14d16b1b3094 |+| 0x3b97253fe6ebda0 |+| 0x3b6cfd691c53f54 |+| 0x3b42d59251eb5b0 |+| 0x3b18adbb87b20b4 |+| 0x3aee85e4bda8060 |+| done
private theorem cost_5_1 : Band 4 23 5 1 :=
  0x898ed336c60a54a |+| 0x8964a8613d721f6 |+| 0xaa03f2ea61e6d1c |+| 0xcaa33d73868acea |+| 0xeb4287fcab5e160 |+| 0x10be1d285d060a7e |+| 0x12c811d0ef592844 |+| 0x14d2067981af3ab2 |+| 0x16dbfb22140841c8 |+| 0x18e5efcaa6643d86 |+| 0x1aefe47338c32dec |+| 0x1cf9d91bcb2512fa |+| 0x1f03cdc45d89ecb0 |+| 0x210dc26ceff1bb0e |+| 0x2317b715825c7e14 |+| 0x2521abbe14ca35c2 |+| 0x272ba066a73ae218 |+| 0x2935950f39ae8316 |+| 0x2b3f89b7cc2518bc |+| done
private theorem cost_5_2 : Band 3 23 5 2 :=
  0xc45c522b7ba3cb4 |+| 0xc4322755f2f3f0c |+| 0xc407fc806a5bbb8 |+| 0xfddfc346367d046 |+| 0x137b78a0c038ac1c |+| 0x1718f50d1d184f3a |+| 0x1ab671797a06b9a0 |+| 0x1e53ede5d703eb4e |+| 0x21f16a52340fe444 |+| 0x258ee6be912aa482 |+| 0x292c632aee542c08 |+| 0x2cc9df974b8c7ad6 |+| 0x30675c03a8d390ec |+| 0x3404d87006296e4a |+| 0x37a254dc638e12f0 |+| 0x3b3fd148c1017ede |+| 0x3edd4db51e83b214 |+| 0x427aca217c14ac92 |+| 0x4618468dd9b46e58 |+| 0x49b5c2fa3762f766 |+| done
private theorem cost_6_0 : Band 6 19 6 0 :=
  0x3cc2c389e9fb99d |+| 0x3c98a734f36c052 |+| 0x3c6e8adffd0bbaf |+| 0x3c446e8b06dabb4 |+| 0x3c1a523610d9061 |+| 0x3bf035e11b069b6 |+| 0x3bc6198c25637b3 |+| 0x3b9bfd372fefa58 |+| 0x3b71e0e23aab1a5 |+| 0x3b47c48d4595d9a |+| 0x3b1da83850afe37 |+| 0x3af38be35bf937c |+| 0x3ac96f8e6771d69 |+| done
private theorem cost_6_1 : Band 5 19 6 1 :=
  0xb55aa6800ac4c54 |+| 0xb530868aedcdc9b |+| 0xdfe6750f01f83f6 |+| 0x10a9c63931651ff9 |+| 0x1355252172adb0a4 |+| 0x16008409b3f935f7 |+| 0x18abe2f1f547aff2 |+| 0x1b5741da36991e95 |+| 0x1e02a0c277ed81e0 |+| 0x20adffaab944d9d3 |+| 0x23595e92fa9f266e |+| 0x2604bd7b3bfc67b1 |+| 0x28b01c637d5c9d9c |+| 0x2b5b7b4bbebfc82f |+| done
private theorem cost_6_2 : Band 4 19 6 2 :=
  0x127a45ea8c30ea2f |+| 0x1277a3eb3a600022 |+| 0x127501ebe8909069 |+| 0x17a606d9383a7670 |+| 0x1cd70bc687f323bf |+| 0x220810b3d7ba9856 |+| 0x273915a12790d435 |+| 0x2c6a1a8e7775d75c |+| 0x319b1f7bc769a1cb |+| 0x36cc2469176c3382 |+| 0x3bfd2956677d8c81 |+| 0x412e2e43b79dacc8 |+| 0x465f333107cc9457 |+| 0x4b90381e580a432e |+| 0x50c13d0ba856b94d |+| done
private theorem cost_6_3 : Band 3 19 6 3 :=
  0x145167712e747e4c |+| 0x144ec5796d9e3aae |+| 0x144c2381acc97164 |+| 0x14498189ebf6226e |+| 0x1a20fc2c242098bc |+| 0x1ff876ce5c717b92 |+| 0x25cff17094e8caf0 |+| 0x2ba76c12cd8686d6 |+| 0x317ee6b5064aaf44 |+| 0x375661573f35443a |+| 0x3d2ddbf9784645b8 |+| 0x4305569bb17db3be |+| 0x48dcd13deadb8e4c |+| 0x4eb44be0245fd562 |+| 0x548bc6825e0a8900 |+| 0x5a63412497dba926 |+| done
private theorem cost_7_0 : Band 7 13 7 0 :=
  0x3bc0f6ece01ac0d |+| 0x3b96e619bffa44b |+| 0x3b6cd546a009131 |+| 0x3b42c47380472bf |+| 0x3b18b3a060b48f5 |+| 0x3aeea2cd41513d3 |+| done
private theorem cost_7_1 : Band 6 13 7 1 :=
  0xeb33ad43b65b611 |+| 0xeb09982f05059f3 |+| 0x11fd62aae08e5d83 |+| 0x154a2bd2d0cf55bb |+| 0x1896f4fac113429b |+| 0x1be3be22b15a2423 |+| 0x1f30874aa1a3fa53 |+| done
private theorem cost_7_2 : Band 5 13 7 2 :=
  0x1a41b82b4b01cfa1 |+| 0x1a3f16d9ffeaf92f |+| 0x1a3c7588b4d59d11 |+| 0x210102f6f7675491 |+| 0x27c590653a07d359 |+| 0x2e8a1dd37cb71969 |+| 0x354eab41bf7526c1 |+| 0x3c1338b00241fb61 |+| done
private theorem cost_7_3 : Band 4 13 7 3 :=
  0x1f821a9e0f5730b1 |+| 0x1f7f794cc43edfeb |+| 0x1f7cd7fb79280979 |+| 0x1f7a36aa2e12ad5b |+| 0x27d24d0ae386225b |+| 0x302a636b992003e3 |+| 0x388279cc4ee051f3 |+| 0x40da902d04c70c8b |+| 0x4932a68dbad433ab |+| done
private theorem total_le {b j c : ℕ} (hj : j ≤ 7) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 6513121111530252582 := by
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
