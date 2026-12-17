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
    (hv : 48233 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

private theorem cutoff_0 : (gap A + 2) * Gq ⟨42, 0, 0⟩ < donorMargin := by
  refine excluded (n := 148) (v := 317465244350) (cofactor_zero 42) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨40, 1, 0⟩ < donorMargin := by
  refine excluded (n := 156) (v := 322149270462) (cofactor_index 40 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨39, 2, 0⟩ < donorMargin := by
  refine excluded (n := 160) (v := 318223246410) (cofactor_index 39 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨37, 3, 0⟩ < donorMargin := by
  refine excluded (n := 168) (v := 320883468613) (cofactor_index 37 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨35, 4, 0⟩ < donorMargin := by
  refine excluded (n := 178) (v := 322076965442) (cofactor_index 35 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨33, 5, 0⟩ < donorMargin := by
  refine excluded (n := 189) (v := 321289583812) (cofactor_index 33 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨31, 6, 0⟩ < donorMargin := by
  refine excluded (n := 201) (v := 317898997312) (cofactor_index 31 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨27, 7, 0⟩ < donorMargin := by
  refine excluded (n := 231) (v := 323289941128) (cofactor_index 27 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨23, 8, 0⟩ < donorMargin := by
  refine excluded (n := 244) (v := 320177435620) (cofactor_index 23 8 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_9 : (gap A + 2) * Gq ⟨16, 9, 0⟩ < donorMargin := by
  refine excluded (n := 217) (v := 321880617710) (cofactor_index 16 9 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_10 : (gap A + 2) * Gq ⟨7, 10, 0⟩ < donorMargin := by
  refine excluded (n := 195) (v := 322643716850) (cofactor_index 7 10 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_11 : (gap A + 2) * Gq ⟨6, 11, 0⟩ < donorMargin := by
  refine excluded (n := 178) (v := 297411344767) (cofactor_index 6 11 (by decide)) ?_ (by decide)
  decide +kernel

private def cutoff : ℕ → ℕ
  | 0 => 42
  | 1 => 40
  | 2 => 39
  | 3 => 37
  | 4 => 35
  | 5 => 33
  | 6 => 31
  | 7 => 27
  | 8 => 23
  | 9 => 16
  | _ => 7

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
    chartCaps = ⟨42990469, 13500058, 6160221⟩ := by
  have ha : a₀ small = 42990469 := rfl
  have hd : D small = 13500058 := rfl
  have he : e small = 6160221 := by
    have hx : t * (small.C - 1) + k - 2 = 6160221 := rfl
    have hy : D small / 2 = 6750029 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 378474961495805745 := by decide +kernel

private def fee (r n : ℕ) := 82842 * r + 48231 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨42990469, 13500058, 6160221⟩) (componentCap a) + 378474961495805745

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82842 := rfl
  have hgap : gap A = 48231 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 15610427795906310882

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 15610427795906310882)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 42 0 0 :=
  0xbabc1fe54bfcbcc |+| 0xba7c300f13d208b |+| 0xba3c4038dbbee18 |+| 0xb9fc517dc97a8d6 |+| 0xb9bc62c2b765530 |+| 0xb97c7407a57f326 |+| 0xb93c854c93c82b8 |+| 0xb8fc969182403e6 |+| 0xb8bca7d670e76b0 |+| 0xb87cb91b5fbdb16 |+| 0xb83cca604ec3118 |+| 0xb7fcdba53df78b6 |+| 0xb7bcecea2d5b1f0 |+| 0xb77cfe2f1cedcc6 |+| 0xb73d0f740caf938 |+| 0xb6fd20b8fca0746 |+| 0xb6bd31fdecc06f0 |+| 0xb67d4342dd0f836 |+| 0xb63d5487cd8db18 |+| 0xb5fd65ccbe3af96 |+| 0xb5bd7711af175b0 |+| 0xb57d8856a022d66 |+| 0xb53d999b915d6b8 |+| 0xb4fdaae082c71a6 |+| 0xb4bdbc25745fe30 |+| 0xb47dcd6a6627c56 |+| 0xb43ddeaf581ec18 |+| 0xb3fdeff44a44d76 |+| 0xb3be01393c9a070 |+| 0xb37e127e2f1e506 |+| 0xb33e23c321d1b38 |+| 0xb2fe350814b4306 |+| 0xb2be464d07c5c70 |+| 0xb27e5791fb06776 |+| 0xb23e68d6ee76418 |+| 0xb1fe7a1be215256 |+| 0xb1be8b60d5e3230 |+| 0xb17e9ca5c9e03a6 |+| 0xb13eadeabe0c6b8 |+| 0xb0febf2fb267b66 |+| 0xb0bed074a6f21b0 |+| 0xb07ee1b99bab996 |+| done
private theorem cost_1_0 : Band 1 40 1 0 :=
  0xb954145ae3cbfe5 |+| 0xb914335ee377756 |+| 0xb8d4537e08f1bf8 |+| 0xb894739d2e9b236 |+| 0xb85493bc5473a10 |+| 0xb814b3db7a7b386 |+| 0xb7d4d3faa0b1e98 |+| 0xb794f419c717b46 |+| 0xb7551438edac990 |+| 0xb71534581470976 |+| 0xb6d554773b63af8 |+| 0xb69574966285e16 |+| 0xb65594b589d72d0 |+| 0xb615b4d4b157926 |+| 0xb5d5d4f3d907118 |+| 0xb595f51300e5aa6 |+| 0xb556153228f35d0 |+| 0xb51635515130296 |+| 0xb4d65570799c0f8 |+| 0xb496758fa2370f6 |+| 0xb45695aecb01290 |+| 0xb416b5cdf3fa5c6 |+| 0xb3d6d5ed1d22a98 |+| 0xb396f60c467a106 |+| 0xb357162b7000910 |+| 0xb317364a99b62b6 |+| 0xb2d75669c39adf8 |+| 0xb2977688edaead6 |+| 0xb25796a817f1950 |+| 0xb217b6c74263966 |+| 0xb1d7d6e66d04b18 |+| 0xb197f70597d4e66 |+| 0xb1581724c2d4350 |+| 0xb1183743ee029d6 |+| 0xb0d8576319601f8 |+| 0xb098778244ecbb6 |+| 0xb05897a170a8710 |+| 0xb018b7c09c93406 |+| 0xafd8d7dfc8ad298 |+| done
private theorem cost_2_0 : Band 2 39 2 0 :=
  0xb7ead11266bd880 |+| 0xb7ab0177ceaf3c6 |+| 0xb76b31dd36d00a8 |+| 0xb72b62429f1ff26 |+| 0xb6eb92a8079ef40 |+| 0xb6abc30d704d0f6 |+| 0xb66bf372d92a448 |+| 0xb62c23d84236936 |+| 0xb5ec543dab71fc0 |+| 0xb5ac84a314dc7e6 |+| 0xb56cb5087e761a8 |+| 0xb52ce56de83ed06 |+| 0xb4ed15d35236a00 |+| 0xb4ad4638bc5d896 |+| 0xb46d769e26b38c8 |+| 0xb42da7039138a96 |+| 0xb3edd768fbece00 |+| 0xb3ae07ce66d0306 |+| 0xb36e3833d1e29a8 |+| 0xb32e68993d241e6 |+| 0xb2ee98fea894bc0 |+| 0xb2aec9641434736 |+| 0xb26ef9c98003448 |+| 0xb22f2a2eec012f6 |+| 0xb1ef5a94582e340 |+| 0xb1af8af9c48a526 |+| 0xb16fbb5f31158a8 |+| 0xb12febc49dcfdc6 |+| 0xb0f01c2a0ab9480 |+| 0xb0b04c8f77d1cd6 |+| 0xb0707cf4e5196c8 |+| 0xb030ad5a5290256 |+| 0xaff0ddbfc035f80 |+| 0xafb10e252e0ae46 |+| 0xaf713e8a9c0eea8 |+| 0xaf316ef00a420a6 |+| 0xaef19f5578a4440 |+| done
private theorem cost_2_1 : Band 1 39 2 1 :=
  0xba437693ae7c525 |+| 0xba03a749fb57ffa |+| 0xbc9bed9a54c493f |+| 0xbf3433eaae60420 |+| 0xc1cc7a3b082b09d |+| 0xc464c08b6224eb6 |+| 0xc6fd06dbbc4de6b |+| 0xc9954d2c16a5fbc |+| 0xcc2d937c712d2a9 |+| 0xcec5d9cccbe3732 |+| 0xd15e201d26c8d57 |+| 0xd3f6666d81dd518 |+| 0xd68eacbddd20e75 |+| 0xd926f30e389396e |+| 0xdbbf395e9435603 |+| 0xde577faef006434 |+| 0xe0efc5ff4c06401 |+| 0xe3880c4fa83556a |+| 0xe62052a0049386f |+| 0xe8b898f06120d10 |+| 0xeb50df40bddd34d |+| 0xede925911ac8b26 |+| 0xf0816be177e349b |+| 0xf319b231d52cfac |+| 0xf5b1f88232a5c59 |+| 0xf84a3ed2904daa2 |+| 0xfae28522ee24a87 |+| 0xfd7acb734c2ac08 |+| 0x1001311c3aa5ff25 |+| 0x102ab581408c43de |+| 0x105439e646757a33 |+| 0x107dbe4b4c61a224 |+| 0x10a742b05250bbb1 |+| 0x10d0c7155842c6da |+| 0x10fa4b7a5e37c39f |+| 0x1123cfdf642fb200 |+| 0x114d54446a2a91fd |+| 0x1176d8a970286396 |+| done
private theorem cost_3_0 : Band 3 37 3 0 :=
  0xb68310e63a763a2 |+| 0xb64350c7a68b664 |+| 0xb60390a912cfac2 |+| 0xb5c3d08a7f430bc |+| 0xb584106bebe5852 |+| 0xb544504d58b7184 |+| 0xb504902ec5b7c52 |+| 0xb4c4d01032e78bc |+| 0xb4850ff1a0466c2 |+| 0xb4454fd30dd4664 |+| 0xb4058fb47b917a2 |+| 0xb3c5cf95e97da7c |+| 0xb3860f775798ef2 |+| 0xb3464f58c5e3504 |+| 0xb3068f3a345ccb2 |+| 0xb2c6cf1ba3055fc |+| 0xb2870efd11dd0e2 |+| 0xb2474ede80e3d64 |+| 0xb2078ebff019b82 |+| 0xb1c7cea15f7eb3c |+| 0xb1880e82cf12c92 |+| 0xb1484e643ed5f84 |+| 0xb1088e45aec8412 |+| 0xb0c8ce271ee9a3c |+| 0xb0890e088f3a202 |+| 0xb0494de9ffb9b64 |+| 0xb0098dcb7068662 |+| 0xafc9cdace1462fc |+| 0xaf8a0d8e5253132 |+| 0xaf4a4d6fc38f104 |+| 0xaf0a8d5134fa272 |+| 0xaecacd32a69457c |+| 0xae8b0d14185da22 |+| 0xae4b4cf58a56064 |+| done
private theorem cost_3_1 : Band 2 37 3 1 :=
  0xc7142d2843d16b0 |+| 0xc6d46cb8c883437 |+| 0xd3388d5de746d70 |+| 0xdf9cae030639845 |+| 0xec00cea8255b4b6 |+| 0xf864ef4d44ac2c3 |+| 0x104c90ff2642c26c |+| 0x1112d309783db3b1 |+| 0x11d91513ca3b9692 |+| 0x129f571e1c3c6b0f |+| 0x136599286e403128 |+| 0x142bdb32c046e8dd |+| 0x14f21d3d1250922e |+| 0x15b85f47645d2d1b |+| 0x167ea151b66cb9a4 |+| 0x1744e35c087f37c9 |+| 0x180b25665a94a78a |+| 0x18d16770acad08e7 |+| 0x1997a97afec85be0 |+| 0x1a5deb8550e6a075 |+| 0x1b242d8fa307d6a6 |+| 0x1bea6f99f52bfe73 |+| 0x1cb0b1a4475317dc |+| 0x1d76f3ae997d22e1 |+| 0x1e3d35b8ebaa1f82 |+| 0x1f0377c33dda0dbf |+| 0x1fc9b9cd900ced98 |+| 0x208ffbd7e242bf0d |+| 0x21563de2347b821e |+| 0x221c7fec86b736cb |+| 0x22e2c1f6d8f5dd14 |+| 0x23a904012b3774f9 |+| 0x246f460b7d7bfe7a |+| 0x25358815cfc37997 |+| 0x25fbca20220de650 |+| done
private theorem cost_4_0 : Band 4 35 4 0 :=
  0xb51a726a2ca3830 |+| 0xb4dac333a794f2e |+| 0xb49b13fd22b57c8 |+| 0xb45b64c69e051fe |+| 0xb41bb5901983dd0 |+| 0xb3dc06599531b3e |+| 0xb39c5723110ea48 |+| 0xb35ca7ec8d1aaee |+| 0xb31cf8b60955d30 |+| 0xb2dd497f85c010e |+| 0xb29d9a490259688 |+| 0xb25deb127f21d9e |+| 0xb21e3bdbfc19650 |+| 0xb1de8ca5794009e |+| 0xb19edd6ef695c88 |+| 0xb15f2e38741aa0e |+| 0xb11f7f01f1ce930 |+| 0xb0dfcfcb6fb19ee |+| 0xb0a02094edc3c48 |+| 0xb060715e6c0503e |+| 0xb020c227ea755d0 |+| 0xafe112f16914cfe |+| 0xafa163bae7e35c8 |+| 0xaf61b48466e102e |+| 0xaf22054de60dc30 |+| 0xaee2561765699ce |+| 0xaea2a6e0e4f4908 |+| 0xae62f7aa64ae9de |+| 0xae234873e497c50 |+| 0xade3993d64b005e |+| 0xada3ea06e4f7608 |+| done
private theorem cost_4_1 : Band 3 35 4 1 :=
  0xde514293ec0d39f |+| 0xde11926ab34e098 |+| 0xf492745def43355 |+| 0x10b1356512b677ae |+| 0x12194384467bada3 |+| 0x138151a37a43d534 |+| 0x14e95fc2ae0eee61 |+| 0x16516de1e1dcf92a |+| 0x17b97c0115adf58f |+| 0x19218a204981e390 |+| 0x1a89983f7d58c32d |+| 0x1bf1a65eb1329466 |+| 0x1d59b47de50f573b |+| 0x1ec1c29d18ef0bac |+| 0x2029d0bc4cd1b1b9 |+| 0x2191dedb80b74962 |+| 0x22f9ecfab49fd2a7 |+| 0x2461fb19e88b4d88 |+| 0x25ca09391c79ba05 |+| 0x27321758506b181e |+| 0x289a2577845f67d3 |+| 0x2a023396b856a924 |+| 0x2b6a41b5ec50dc11 |+| 0x2cd24fd5204e009a |+| 0x2e3a5df4544e16bf |+| 0x2fa26c1388511e80 |+| 0x310a7a32bc5717dd |+| 0x32728851f06002d6 |+| 0x33da9671246bdf6b |+| 0x3542a490587aad9c |+| 0x36aab2af8c8c6d69 |+| 0x3812c0cec0a11ed2 |+| done
private theorem cost_4_2 : Band 2 35 4 2 :=
  0xf169495d1dafc10 |+| 0xf1299a9fef91cfb |+| 0xf0e9ebe2c18b6b4 |+| 0x111d864e4828eba9 |+| 0x132c6dde6447d8aa |+| 0x153b556e80757db7 |+| 0x174a3cfe9cb1dad0 |+| 0x1959248eb8fceff5 |+| 0x1b680c1ed556bd26 |+| 0x1d76f3aef1bf4263 |+| 0x1f85db3f0e367fac |+| 0x2194c2cf2abc7501 |+| 0x23a3aa5f47512262 |+| 0x25b291ef63f487cf |+| 0x27c1797f80a6a548 |+| 0x29d0610f9d677acd |+| 0x2bdf489fba37085e |+| 0x2dee302fd7154dfb |+| 0x2ffd17bff4024ba4 |+| 0x320bff5010fe0159 |+| 0x341ae6e02e086f1a |+| 0x3629ce704b2194e7 |+| 0x3838b600684972c0 |+| 0x3a479d90858008a5 |+| 0x3c568520a2c55696 |+| 0x3e656cb0c0195c93 |+| 0x40745440dd7c1a9c |+| 0x42833bd0faed90b1 |+| 0x44922361186dbed2 |+| 0x46a10af135fca4ff |+| 0x48aff281539a4338 |+| 0x4abeda117146997d |+| 0x4ccdc1a18f01a7ce |+| done
private theorem cost_5_0 : Band 5 33 5 0 :=
  0xb3b2fd9c3c25a5a |+| 0xb3735de1bb3a8d4 |+| 0xb333be273a7e8ea |+| 0xb2f41e6cb9f1a9c |+| 0xb2b47eb23993dea |+| 0xb274def7b9652d4 |+| 0xb2353f3d396595a |+| 0xb1f59f82b99517c |+| 0xb1b5ffc839f3b3a |+| 0xb176600dba81694 |+| 0xb136c0533b3e38a |+| 0xb0f72098bc2a21c |+| 0xb0b780de3d4524a |+| 0xb077e123be8f414 |+| 0xb0384169400877a |+| 0xaff8a1aec1b0c7c |+| 0xafb901f4438831a |+| 0xaf796239c58eb54 |+| 0xaf39c27f47c452a |+| 0xaefa22c4ca2909c |+| 0xaeba830a4cbcdaa |+| 0xae7ae34fcf7fc54 |+| 0xae3b43955271c9a |+| 0xadfba3dad592e7c |+| 0xadbc042058e31fa |+| 0xad7c6465dc62714 |+| 0xad3cc4ab6010dca |+| 0xacfd24f0e3ee61c |+| done
private theorem cost_5_1 : Band 4 33 5 1 :=
  0xffac8ae026f8392 |+| 0xff6ce991260f33d |+| 0x1200a8b66747d2be |+| 0x140a82d3bc31a3db |+| 0x16145cf1111e6694 |+| 0x181e370e660e1ae9 |+| 0x1a28112bbb00c0da |+| 0x1c31eb490ff65867 |+| 0x1e3bc56664eee190 |+| 0x20459f83b9ea5c55 |+| 0x224f79a10ee8c8b6 |+| 0x245953be63ea26b3 |+| 0x26632ddbb8ee764c |+| 0x286d07f90df5b781 |+| 0x2a76e21662ffea52 |+| 0x2c80bc33b80d0ebf |+| 0x2e8a96510d1d24c8 |+| 0x3094706e62302c6d |+| 0x329e4a8bb74625ae |+| 0x34a824a90c5f108b |+| 0x36b1fec6617aed04 |+| 0x38bbd8e3b699bb19 |+| 0x3ac5b3010bbb7aca |+| 0x3ccf8d1e60e02c17 |+| 0x3ed9673bb607cf00 |+| 0x40e341590b326385 |+| 0x42ed1b76605fe9a6 |+| 0x44f6f593b5906163 |+| 0x4700cfb10ac3cabc |+| done
private theorem cost_5_2 : Band 3 33 5 2 :=
  0x13a95a3cd994ca01 |+| 0x13a5603eaa304d9e |+| 0x13a166407acd4a09 |+| 0x173fbbf55800dafa |+| 0x1ade11aa354323f7 |+| 0x1e7c675f12942500 |+| 0x221abd13eff3de15 |+| 0x25b912c8cd624f36 |+| 0x2957687daadf7863 |+| 0x2cf5be32886b599c |+| 0x309413e76605f2e1 |+| 0x3432699c43af4432 |+| 0x37d0bf5121674d8f |+| 0x3b6f1505ff2e0ef8 |+| 0x3f0d6abadd03886d |+| 0x42abc06fbae7b9ee |+| 0x464a162498daa37b |+| 0x49e86bd976dc4514 |+| 0x4d86c18e54ec9eb9 |+| 0x51251743330bb06a |+| 0x54c36cf811397a27 |+| 0x5861c2acef75fbf0 |+| 0x5c001861cdc135c5 |+| 0x5f9e6e16ac1b27a6 |+| 0x633cc3cb8a83d193 |+| 0x66db198068fb338c |+| 0x6a796f3547814d91 |+| 0x6e17c4ea26161fa2 |+| 0x71b61a9f04b9a9bf |+| 0x75547053e36bebe8 |+| done
private theorem cost_6_0 : Band 6 31 6 0 :=
  0xb22d9397fad8f00 |+| 0xb1ee06319382e76 |+| 0xb1ae78cb2c5bf88 |+| 0xb16eeb64c564236 |+| 0xb12f5dfe5e9b680 |+| 0xb0efd097f801c66 |+| 0xb0b0433191973e8 |+| 0xb070b5cb2b5bd06 |+| 0xb0312864c54f7c0 |+| 0xaff19afe5f72416 |+| 0xafb20d97f9c4208 |+| 0xaf7280319445196 |+| 0xaf32f2cb2ef52c0 |+| 0xaef36564c9d4586 |+| 0xaeb3d7fe64e29e8 |+| 0xae744a98001ffe6 |+| 0xae34bd319b8c780 |+| 0xadf52fcb37280b6 |+| 0xadb5a264d2f2b88 |+| 0xad7614fe6eec7f6 |+| 0xad3687980b15600 |+| 0xacf6fa31a76d5a6 |+| 0xacb76ccb43f46e8 |+| 0xac77df64e0aa9c6 |+| 0xac3851fe7d8fe40 |+| done
private theorem cost_6_1 : Band 5 31 6 1 :=
  0x12b23a5428ead239 |+| 0x12ae41439d053156 |+| 0x1559e775d3bf2a5b |+| 0x18058da80a7c14fc |+| 0x1ab133da413bf139 |+| 0x1d5cda0c77febf12 |+| 0x2008803eaec47e87 |+| 0x22b42670e58d2f98 |+| 0x255fcca31c58d245 |+| 0x280b72d55327668e |+| 0x2ab7190789f8ec73 |+| 0x2d62bf39c0cd63f4 |+| 0x300e656bf7a4cd11 |+| 0x32ba0b9e2e7f27ca |+| 0x3565b1d0655c741f |+| 0x381158029c3cb210 |+| 0x3abcfe34d31fe19d |+| 0x3d68a4670a0602c6 |+| 0x40144a9940ef158b |+| 0x42bff0cb77db19ec |+| 0x456b96fdaeca0fe9 |+| 0x48173d2fe5bbf782 |+| 0x4ac2e3621cb0d0b7 |+| 0x4d6e899453a89b88 |+| 0x501a2fc68aa357f5 |+| 0x52c5d5f8c1a105fe |+| done
private theorem cost_6_2 : Band 4 31 6 2 :=
  0x19daa4a99c1d0c2e |+| 0x19d6abafd0e17f3d |+| 0x19d2b2b605a76b1a |+| 0x1f0584ff397c0197 |+| 0x243857486d5f5020 |+| 0x296b2991a15156b5 |+| 0x2e9dfbdad5521556 |+| 0x33d0ce2409618c03 |+| 0x3903a06d3d7fbabc |+| 0x3e3672b671aca181 |+| 0x436944ffa5e84052 |+| 0x489c1748da32972f |+| 0x4dcee9920e8ba618 |+| 0x5301bbdb42f36d0d |+| 0x58348e247769ec0e |+| 0x5d67606dabef231b |+| 0x629a32b6e0831234 |+| 0x67cd05001525b959 |+| 0x6cffd74949d7188a |+| 0x7232a9927e972fc7 |+| 0x77657bdbb365ff10 |+| 0x7c984e24e8438665 |+| 0x81cb206e1d2fc5c6 |+| 0x86fdf2b7522abd33 |+| 0x8c30c50087346cac |+| 0x91639749bc4cd431 |+| 0x96966992f173f3c2 |+| done
private theorem cost_6_3 : Band 3 31 6 3 :=
  0x1bb2fefb63c59fbc |+| 0x1baf0618593426bd |+| 0x1bab0d354ea4268c |+| 0x1ba7145244159f29 |+| 0x2180c0ead94a2d58 |+| 0x275a6d836ea50073 |+| 0x2d341a1c0426187a |+| 0x330dc6b499cd756d |+| 0x38e7734d2f9b174c |+| 0x3ec11fe5c58efe17 |+| 0x449acc7e5ba929ce |+| 0x4a747916f1e99a71 |+| 0x504e25af88505000 |+| 0x5627d2481edd4a7b |+| 0x5c017ee0b59089e2 |+| 0x61db2b794c6a0e35 |+| 0x67b4d811e369d774 |+| 0x6d8e84aa7a8fe59f |+| 0x7368314311dc38b6 |+| 0x7941dddba94ed0b9 |+| 0x7f1b8a7440e7ada8 |+| 0x84f5370cd8a6cf83 |+| 0x8acee3a5708c364a |+| 0x90a8903e0897e1fd |+| 0x96823cd6a0c9d29c |+| 0x9c5be96f39220827 |+| 0xa2359607d1a0829e |+| 0xa80f42a06a454201 |+| done
private theorem cost_7_0 : Band 7 27 7 0 :=
  0xb0c6968e79a7042 |+| 0xb08718a41674734 |+| 0xb0479ab9b370fc2 |+| 0xb0081ccf509c9ec |+| 0xafc89ee4edf75b2 |+| 0xaf8920fa8b81314 |+| 0xaf49a310293a212 |+| 0xaf0a2525c7222ac |+| 0xaecaa73b65394e2 |+| 0xae8b2951037f8b4 |+| 0xae4bab66a1f4e22 |+| 0xae0c2d7c409952c |+| 0xadccaf91df6cdd2 |+| 0xad8d31a77e6f814 |+| 0xad4db3bd1da13f2 |+| 0xad0e35d2bd0216c |+| 0xacceb7e85c92082 |+| 0xac8f39fdfc51134 |+| 0xac4fbc139c3f382 |+| 0xac103e293c5c76c |+| done
private theorem cost_7_1 : Band 6 27 7 1 :=
  0x160b899b9220c3c4 |+| 0x16079178a9b88593 |+| 0x195503a9019a0b5c |+| 0x1ca275d9597e82c1 |+| 0x1fefe809b165ebc2 |+| 0x233d5a3a0950465f |+| 0x268acc6a613d9298 |+| 0x29d83e9ab92dd06d |+| 0x2d25b0cb1120ffde |+| 0x307322fb691720eb |+| 0x33c0952bc1103394 |+| 0x370e075c190c37d9 |+| 0x3a5b798c710b2dba |+| 0x3da8ebbcc90d1537 |+| 0x40f65ded2111ee50 |+| 0x4443d01d7919b905 |+| 0x4791424dd1247556 |+| 0x4adeb47e29322343 |+| 0x4e2c26ae8142c2cc |+| 0x517998ded95653f1 |+| 0x54c70b0f316cd6b2 |+| done
private theorem cost_7_2 : Band 5 27 7 2 :=
  0x21a082c3dc9e2d67 |+| 0x219c8ab7b4e00328 |+| 0x219892ab8d2351b7 |+| 0x285fe17256ed6100 |+| 0x2f27303920c62855 |+| 0x35ee7effeaada7b6 |+| 0x3cb5cdc6b4a3df23 |+| 0x437d1c8d7ea8ce9c |+| 0x4a446b5448bc7621 |+| 0x510bba1b12ded5b2 |+| 0x57d308e1dd0fed4f |+| 0x5e9a57a8a74fbcf8 |+| 0x6561a66f719e44ad |+| 0x6c28f5363bfb846e |+| 0x72f043fd06677c3b |+| 0x79b792c3d0e22c14 |+| 0x807ee18a9b6b93f9 |+| 0x874630516603b3ea |+| 0x8e0d7f1830aa8be7 |+| 0x94d4cddefb601bf0 |+| 0x9b9c1ca5c6246405 |+| 0xa2636b6c90f76426 |+| done
private theorem cost_7_3 : Band 4 27 7 3 :=
  0x26e391e8ea4a18f1 |+| 0x26df99f3833602a4 |+| 0x26dba1fe1c236525 |+| 0x26d7aa08b5124074 |+| 0x2f337596665ebcf7 |+| 0x378f412417d17e66 |+| 0x3feb0cb1c96a84c1 |+| 0x4846d83f7b29d008 |+| 0x50a2a3cd2d0f603b |+| 0x58fe6f5adf1b355a |+| 0x615a3ae8914d4f65 |+| 0x69b6067643a5ae5c |+| 0x7211d203f624523f |+| 0x7a6d9d91a8c93b0e |+| 0x82c9691f5b9468c9 |+| 0x8b2534ad0e85db70 |+| 0x9381003ac19d9303 |+| 0x9bdccbc874db8f82 |+| 0xa4389756283fd0ed |+| 0xac9462e3dbca5744 |+| 0xb4f02e718f7b2287 |+| 0xbd4bf9ff435232b6 |+| 0xc5a7c58cf74f87d1 |+| done
private theorem cost_8_0 : Band 8 23 8 0 :=
  0xaf41a726bd17d80 |+| 0xaf023b90737a56e |+| 0xaec2cffa2a0bef8 |+| 0xae836463e0cca1e |+| 0xae43f8cd97bc6e0 |+| 0xae048d374edb53e |+| 0xadc521a10629538 |+| 0xad85b60abda66ce |+| 0xad464a747552a00 |+| 0xad06dede2d2dece |+| 0xacc77347e538538 |+| 0xac8807b19d71d3e |+| 0xac489c1b55da6e0 |+| 0xac0930850e7221e |+| 0xabc9c4eec738ef8 |+| done
private theorem cost_8_1 : Band 7 23 8 1 :=
  0x1a04c495f72f1d13 |+| 0x1a00cd8e339b5b14 |+| 0x1df00bea2dfb8721 |+| 0x21df4a46285ea4ca |+| 0x25ce88a222c4b40f |+| 0x29bdc6fe1d2db4f0 |+| 0x2dad055a1799a76d |+| 0x319c43b612088b86 |+| 0x358b82120c7a613b |+| 0x397ac06e06ef288c |+| 0x3d69feca0166e179 |+| 0x41593d25fbe18c02 |+| 0x45487b81f65f2827 |+| 0x4937b9ddf0dfb5e8 |+| 0x4d26f839eb633545 |+| 0x51163695e5e9a63e |+| done
private theorem cost_8_2 : Band 6 23 8 2 :=
  0x2aface7ef4b9d95c |+| 0x2af6d77731249e8f |+| 0x2af2e06f6d90dc90 |+| 0x334eabca8dfbf165 |+| 0x3baa7725ae75be46 |+| 0x44064280cefe4333 |+| 0x4c620ddbef95802c |+| 0x54bdd937103b7531 |+| 0x5d19a49230f02242 |+| 0x65756fed51b3875f |+| 0x6dd13b487285a488 |+| 0x762d06a3936679bd |+| 0x7e88d1feb45606fe |+| 0x86e49d59d5544c4b |+| 0x8f4068b4f66149a4 |+| 0x979c3410177cff09 |+| 0x9ff7ff6b38a76c7a |+| done
private theorem cost_8_3 : Band 5 23 8 3 :=
  0x34aa68c55b63b58a |+| 0x34a671d458788eaf |+| 0x34a27ae3558ee0a2 |+| 0x349e83f252a6ab63 |+| 0x3f817ce4b588bfca |+| 0x4a6475d71891191d |+| 0x55476ec97bbfb75c |+| 0x602a67bbdf149a87 |+| 0x6b0d60ae428fc29e |+| 0x75f059a0a6312fa1 |+| 0x80d3529309f8e190 |+| 0x8bb64b856de6d86b |+| 0x96994477d1fb1432 |+| 0xa17c3d6a363594e5 |+| 0xac5f365c9a965a84 |+| 0xb7422f4eff1d650f |+| 0xc225284163cab486 |+| 0xcd082133c89e48e9 |+| done
private theorem cost_8_4 : Band 4 23 8 4 :=
  0x37299fb391a20198 |+| 0x3725a8d94f60eeaf |+| 0x3721b1ff0d215494 |+| 0x371dbb24cae33347 |+| 0x3719c44a88a68ac8 |+| 0x42a398a772a7cb8d |+| 0x4e2d6d045cf2a48e |+| 0x59b74161478715cb |+| 0x654115be32651f44 |+| 0x70caea1b1d8cc0f9 |+| 0x7c54be7808fdfaea |+| 0x87de92d4f4b8cd17 |+| 0x93686731e0bd3780 |+| 0x9ef23b8ecd0b3a25 |+| 0xaa7c0febb9a2d506 |+| 0xb605e448a6840823 |+| 0xc18fb8a593aed37c |+| 0xcd198d0281233711 |+| 0xd8a3615f6ee132e2 |+| done
private theorem cost_9_0 : Band 9 16 9 0 :=
  0xaddb21e1ab31dda |+| 0xad9bc5c765b7d44 |+| 0xad5c69ad206ce4a |+| 0xad1d0d92db510ec |+| 0xacddb178966452a |+| 0xac9e555e51a6b04 |+| 0xac5ef9440d1827a |+| done
private theorem cost_9_1 : Band 8 16 9 1 :=
  0x1ea1b16669247846 |+| 0x1e9dbb4c490e18f9 |+| 0x232ec5a66495d1ca |+| 0x27bfd00080207c37 |+| 0x2c50da5a9bae1840 |+| 0x30e1e4b4b73ea5e5 |+| 0x3572ef0ed2d22526 |+| 0x3a03f968ee689603 |+| done
private theorem cost_9_2 : Band 7 16 9 2 :=
  0x35e9a85ac45e143d |+| 0x35e5b240a4463c22 |+| 0x35e1bc26842fdcd5 |+| 0x3fd203ff3a906a76 |+| 0x49c24bd7f0ffb023 |+| 0x53b293b0a77daddc |+| 0x5da2db895e0a63a1 |+| 0x6793236214a5d172 |+| 0x71836b3acb4ff74f |+| done
private theorem cost_9_3 : Band 6 16 9 3 :=
  0x44f8841fa56ac387 |+| 0x44f48e1c45fcff5e |+| 0x44f09818e690b403 |+| 0x44eca2158725e176 |+| 0x5256c855daf20101 |+| 0x5fc0ee962ee46578 |+| 0x6d2b14d682fd0edb |+| 0x7a953b16d73bfd2a |+| 0x87ff61572ba13065 |+| 0x95698797802ca88c |+| done
private theorem cost_9_4 : Band 5 16 9 4 :=
  0x4bd0145246406c8d |+| 0x4bcc1e65a77cbc56 |+| 0x4bc8287908ba84ed |+| 0x4bc4328c69f9c652 |+| 0x4bc03c9fcb3a8085 |+| 0x5abee113126ee846 |+| 0x69bd858659ece843 |+| 0x78bc29f9a1b4807c |+| 0x87bace6ce9c5b0f1 |+| 0x96b972e0322079a2 |+| 0xa5b817537ac4da8f |+| done
private theorem cost_10_0 : Band 7 7 10 0 :=
  done
private theorem cost_10_1 : Band 7 7 10 1 :=
  done
private theorem cost_10_2 : Band 7 7 10 2 :=
  done
private theorem cost_10_3 : Band 7 7 10 3 :=
  done
private theorem cost_10_4 : Band 6 7 10 4 :=
  0x64048c59fb61505e |+| done
private theorem cost_10_5 : Band 5 7 10 5 :=
  0x672aa3af6a42f278 |+| 0x6726aeddf05245a5 |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 10) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 15610427795906310882 := by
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
