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
    (hv : 48136 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

private theorem cutoff_0 : (gap A + 2) * Gq ⟨48, 0, 0⟩ < donorMargin := by
  refine excluded (n := 130) (v := 277466184814) (cofactor_zero 48) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨47, 1, 0⟩ < donorMargin := by
  refine excluded (n := 133) (v := 275230378623) (cofactor_index 47 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨46, 2, 0⟩ < donorMargin := by
  refine excluded (n := 135) (v := 272501152324) (cofactor_index 46 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨44, 3, 0⟩ < donorMargin := by
  refine excluded (n := 142) (v := 274776897089) (cofactor_index 44 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨42, 4, 0⟩ < donorMargin := by
  refine excluded (n := 148) (v := 276237089956) (cofactor_index 42 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨40, 5, 0⟩ < donorMargin := by
  refine excluded (n := 156) (v := 276631216081) (cofactor_index 40 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨38, 6, 0⟩ < donorMargin := by
  refine excluded (n := 164) (v := 275654417350) (cofactor_index 38 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨36, 7, 0⟩ < donorMargin := by
  refine excluded (n := 173) (v := 272954699825) (cofactor_index 36 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨32, 8, 0⟩ < donorMargin := by
  refine excluded (n := 195) (v := 277251184224) (cofactor_index 32 8 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_9 : (gap A + 2) * Gq ⟨28, 9, 0⟩ < donorMargin := by
  refine excluded (n := 217) (v := 276239540390) (cofactor_index 28 9 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_10 : (gap A + 2) * Gq ⟨22, 10, 0⟩ < donorMargin := by
  refine excluded (n := 195) (v := 276432392600) (cofactor_index 22 10 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_11 : (gap A + 2) * Gq ⟨14, 11, 0⟩ < donorMargin := by
  refine excluded (n := 178) (v := 277042812599) (cofactor_index 14 11 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_12 : (gap A + 2) * Gq ⟨6, 12, 0⟩ < donorMargin := by
  refine excluded (n := 163) (v := 273583529280) (cofactor_index 6 12 (by decide)) ?_ (by decide)
  decide +kernel

private def cutoff : ℕ → ℕ
  | 0 => 48
  | 1 => 47
  | 2 => 46
  | 3 => 44
  | 4 => 42
  | 5 => 40
  | 6 => 38
  | 7 => 36
  | 8 => 32
  | 9 => 28
  | 10 => 22
  | _ => 14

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
    chartCaps = ⟨52165264, 16121428, 7208769⟩ := by
  have ha : a₀ small = 52165264 := rfl
  have hd : D small = 16121428 := rfl
  have he : e small = 7208769 := by
    have hx : t * (small.C - 1) + k - 2 = 7208769 := rfl
    have hy : D small / 2 = 8060714 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 764325581462901357 := by decide +kernel

private def fee (r n : ℕ) := 82939 * r + 48134 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨52165264, 16121428, 7208769⟩) (componentCap a) + 764325581462901357

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82939 := rfl
  have hgap : gap A = 48134 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 25508019030307119292

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 25508019030307119292)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 48 0 0 :=
  0x13d8d981c2539d90 |+| 0x13d40c9019887ea8 |+| 0x13cf3f9e70bed7cc |+| 0x13ca72be7fa0156a |+| 0x13c5a5de8e844320 |+| 0x13c0d8fe9d6b60ee |+| 0x13bc0c1eac556ed4 |+| 0x13b73f3ebb426cd2 |+| 0x13b2725eca325ae8 |+| 0x13ada57ed9253916 |+| 0x13a8d89ee81b075c |+| 0x13a40bbef713c5ba |+| 0x139f3edf060f7430 |+| 0x139a71ff150e12be |+| 0x1395a51f240fa164 |+| 0x1390d83f33142022 |+| 0x138c0b5f421b8ef8 |+| 0x13873e7f5125ede6 |+| 0x1382719f60333cec |+| 0x137da4bf6f437c0a |+| 0x1378d7df7e56ab40 |+| 0x13740aff8d6cca8e |+| 0x136f3e1f9c85d9f4 |+| 0x136a713faba1d972 |+| 0x1365a45fbac0c908 |+| 0x1360d77fc9e2a8b6 |+| 0x135c0a9fd907787c |+| 0x13573dbfe82f385a |+| 0x135270dff759e850 |+| 0x134da4000687885e |+| 0x1348d72015b81884 |+| 0x13440a4024eb98c2 |+| 0x133f3d6034220918 |+| 0x133a7080435b6986 |+| 0x1335a3a05297ba0c |+| 0x1330d6c061d6faaa |+| 0x132c09e071192b60 |+| 0x13273d00805e4c2e |+| 0x132270208fa65d14 |+| 0x131da3409ef15e12 |+| 0x1318d660ae3f4f28 |+| 0x13140980bd903056 |+| 0x130f3ca0cce4019c |+| 0x130a6fc0dc3ac2fa |+| 0x1305a2e0eb947470 |+| 0x1300d600faf115fe |+| 0x12fc09210a50a7a4 |+| 0x12f73c4119b32962 |+| done
private theorem cost_1_0 : Band 1 47 1 0 :=
  0x13bdcf3a72707fa3 |+| 0x13b9035f3377683d |+| 0x13b43795ac293551 |+| 0x13af6bcc24ddf27d |+| 0x13aaa0029d959fc1 |+| 0x13a5d43916503d1d |+| 0x13a1086f8f0dca91 |+| 0x139c3ca607ce481d |+| 0x139770dc8091b5c1 |+| 0x1392a512f958137d |+| 0x138dd94972216151 |+| 0x13890d7feaed9f3d |+| 0x138441b663bccd41 |+| 0x137f75ecdc8eeb5d |+| 0x137aaa235563f991 |+| 0x1375de59ce3bf7dd |+| 0x137112904716e641 |+| 0x136c46c6bff4c4bd |+| 0x13677afd38d59351 |+| 0x1362af33b1b951fd |+| 0x135de36a2aa000c1 |+| 0x135917a0a3899f9d |+| 0x13544bd71c762e91 |+| 0x134f800d9565ad9d |+| 0x134ab4440e581cc1 |+| 0x1345e87a874d7bfd |+| 0x13411cb10045cb51 |+| 0x133c50e779410abd |+| 0x1337851df23f3a41 |+| 0x1332b9546b4059dd |+| 0x132ded8ae4446991 |+| 0x132921c15d4b695d |+| 0x132455f7d6555941 |+| 0x131f8a2e4f62393d |+| 0x131abe64c8720951 |+| 0x1315f29b4184c97d |+| 0x131126d1ba9a79c1 |+| 0x130c5b0833b31a1d |+| 0x13078f3eacceaa91 |+| 0x1302c37525ed2b1d |+| 0x12fdf7ab9f0e9bc1 |+| 0x12f92be21832fc7d |+| 0x12f46018915a4d51 |+| 0x12ef944f0a848e3d |+| 0x12eac88583b1bf41 |+| 0x12e5fcbbfce1e05d |+| done
private theorem cost_2_0 : Band 2 46 2 0 :=
  0x13a29fdfc65c8bb1 |+| 0x139dd54d9022b121 |+| 0x13990abb59ebc6a9 |+| 0x1394402923b7cc49 |+| 0x138f7596ed86c201 |+| 0x138aab04b758a7d1 |+| 0x1385e072812d7db9 |+| 0x138115e04b0543b9 |+| 0x137c4b4e14dff9d1 |+| 0x137780bbdebda001 |+| 0x1372b629a89e3649 |+| 0x136deb977281bca9 |+| 0x136921053c683321 |+| 0x13645673065199b1 |+| 0x135f8be0d03df059 |+| 0x135ac14e9a2d3719 |+| 0x1355f6bc641f6df1 |+| 0x13512c2a2e1494e1 |+| 0x134c6197f80cabe9 |+| 0x13479705c207b309 |+| 0x1342cc738c05aa41 |+| 0x133e01e156069191 |+| 0x1339374f200a68f9 |+| 0x13346cbcea113079 |+| 0x132fa22ab41ae811 |+| 0x132ad7987e278fc1 |+| 0x13260d0648372789 |+| 0x132142741249af69 |+| 0x131c77e1dc5f2761 |+| 0x1317ad4fa6778f71 |+| 0x1312e2bd7092e799 |+| 0x130e182b3ab12fd9 |+| 0x13094d9904d26831 |+| 0x13048306cef690a1 |+| 0x12ffb874991da929 |+| 0x12faede26347b1c9 |+| 0x12f623502d74aa81 |+| 0x12f158bdf7a49351 |+| 0x12ec8e2bc1d76c39 |+| 0x12e7c3998c0d3539 |+| 0x12e2f9075645ee51 |+| 0x12de2e7520819781 |+| 0x12d963e2eac030c9 |+| 0x12d49950b501ba29 |+| done
private theorem cost_2_1 : Band 1 46 2 1 :=
  0x13c830cdec330f3a |+| 0x13c3664ae5921916 |+| 0x13ec2ac5683c32e6 |+| 0x1414ef3feae93cce |+| 0x143db3ba6d9936ce |+| 0x14667834f04c20e6 |+| 0x148f3caf7301fb16 |+| 0x14b80129f5bac55e |+| 0x14e0c5a478767fbe |+| 0x15098a1efb352a36 |+| 0x15324e997df6c4c6 |+| 0x155b131400bb4f6e |+| 0x1583d78e8382ca2e |+| 0x15ac9c09064d3506 |+| 0x15d56083891a8ff6 |+| 0x15fe24fe0beadafe |+| 0x1626e9788ebe161e |+| 0x164fadf311944156 |+| 0x1678726d946d5ca6 |+| 0x16a136e81749680e |+| 0x16c9fb629a28638e |+| 0x16f2bfdd1d0a4f26 |+| 0x171b84579fef2ad6 |+| 0x174448d222d6f69e |+| 0x176d0d4ca5c1b27e |+| 0x1795d1c728af5e76 |+| 0x17be9641ab9ffa86 |+| 0x17e75abc2e9386ae |+| 0x18101f36b18a02ee |+| 0x1838e3b134836f46 |+| 0x1861a82bb77fcbb6 |+| 0x188a6ca63a7f183e |+| 0x18b33120bd8154de |+| 0x18dbf59b40868196 |+| 0x1904ba15c38e9e66 |+| 0x192d7e904699ab4e |+| 0x1956430ac9a7a84e |+| 0x197f07854cb89566 |+| 0x19a7cbffcfcc7296 |+| 0x19d0907a52e33fde |+| 0x19f954f4d5fcfd3e |+| 0x1a22196f5919aab6 |+| 0x1a4adde9dc394846 |+| 0x1a73a2645f5bd5ee |+| 0x1a9c66dee28153ae |+| done
private theorem cost_3_0 : Band 3 44 3 0 :=
  0x13879b3dae6330ba |+| 0x1382d1cc01c82dea |+| 0x137e085a55301b32 |+| 0x13793ee8a89af892 |+| 0x13747576fc08c60a |+| 0x136fac054f79839a |+| 0x136ae293a2ed3142 |+| 0x13661921f663cf02 |+| 0x13614fb049dd5cda |+| 0x135c863e9d59daca |+| 0x1357bcccf0d948d2 |+| 0x1352f35b445ba6f2 |+| 0x134e29e997e0f52a |+| 0x13496077eb69337a |+| 0x134497063ef461e2 |+| 0x133fcd9492828062 |+| 0x133b0422e6138efa |+| 0x13363ab139a78daa |+| 0x1331713f8d3e7c72 |+| 0x132ca7cde0d85b52 |+| 0x1327de5c34752a4a |+| 0x132314ea8814e95a |+| 0x131e4b78dbb79882 |+| 0x131982072f5d37c2 |+| 0x1314b8958305c71a |+| 0x130fef23d6b1468a |+| 0x130b25b22a5fb612 |+| 0x13065c407e1115b2 |+| 0x130192ced1c5656a |+| 0x12fcc95d257ca53a |+| 0x12f7ffeb7936d522 |+| 0x12f33679ccf3f522 |+| 0x12ee6d0820b4053a |+| 0x12e9a3967477056a |+| 0x12e4da24c83cf5b2 |+| 0x12e010b31c05d612 |+| 0x12db47416fd1a68a |+| 0x12d67dcfc3a0671a |+| 0x12d1b45e177217c2 |+| 0x12cceaec6b46b882 |+| 0x12c8217abf1e495a |+| done
private theorem cost_3_1 : Band 2 44 3 1 :=
  0x1490f8400bcd5c3a |+| 0x148c2ed36efe6d98 |+| 0x1551e0177457094c |+| 0x1617915b79b29518 |+| 0x16dd429f7f1110fc |+| 0x17a2f3e384727cf8 |+| 0x1868a52789d6d90c |+| 0x192e566b8f3e2538 |+| 0x19f407af94a8617c |+| 0x1ab9b8f39a158dd8 |+| 0x1b7f6a379f85aa4c |+| 0x1c451b7ba4f8b6d8 |+| 0x1d0accbfaa6eb37c |+| 0x1dd07e03afe7a038 |+| 0x1e962f47b5637d0c |+| 0x1f5be08bbae249f8 |+| 0x202191cfc06406fc |+| 0x20e74313c5e8b418 |+| 0x21acf457cb70514c |+| 0x2272a59bd0fade98 |+| 0x233856dfd6885bfc |+| 0x23fe0823dc18c978 |+| 0x24c3b967e1ac270c |+| 0x25896aabe74274b8 |+| 0x264f1befecdbb27c |+| 0x2714cd33f277e058 |+| 0x27da7e77f816fe4c |+| 0x28a02fbbfdb90c58 |+| 0x2965e100035e0a7c |+| 0x2a2b92440905f8b8 |+| 0x2af143880eb0d70c |+| 0x2bb6f4cc145ea578 |+| 0x2c7ca6101a0f63fc |+| 0x2d4257541fc31298 |+| 0x2e0808982579b14c |+| 0x2ecdb9dc2b334018 |+| 0x2f936b2030efbefc |+| 0x30591c6436af2df8 |+| 0x311ecda83c718d0c |+| 0x31e47eec4236dc38 |+| 0x32aa303047ff1b7c |+| 0x336fe1744dca4ad8 |+| done
private theorem cost_4_0 : Band 4 42 4 0 :=
  0x136c785aa359f6e6 |+| 0x1367b02a67a194bc |+| 0x1362e7fa2bec22aa |+| 0x135e1fc9f039a0b0 |+| 0x13595799b48a0ece |+| 0x13548f6978dd6d04 |+| 0x134fc7393d33bb52 |+| 0x134aff09018cf9b8 |+| 0x134636d8c5e92836 |+| 0x13416ea88a4846cc |+| 0x133ca6784eaa557a |+| 0x1337de48130f5440 |+| 0x13331617d777431e |+| 0x132e4de79be22214 |+| 0x132985b7604ff122 |+| 0x1324bd8724c0b048 |+| 0x131ff556e9345f86 |+| 0x131b2d26adaafedc |+| 0x131664f672248e4a |+| 0x13119cc636a10dd0 |+| 0x130cd495fb207d6e |+| 0x13080c65bfa2dd24 |+| 0x1303443584282cf2 |+| 0x12fe7c0548b06cd8 |+| 0x12f9b3d50d3b9cd6 |+| 0x12f4eba4d1c9bcec |+| 0x12f02374965acd1a |+| 0x12eb5b445aeecd60 |+| 0x12e693141f85bdbe |+| 0x12e1cae3e41f9e34 |+| 0x12dd02b3a8bc6ec2 |+| 0x12d83a836d5c2f68 |+| 0x12d3725331fee026 |+| 0x12ceaa22f6a480fc |+| 0x12c9e1f2bb4d11ea |+| 0x12c519c27ff892f0 |+| 0x12c0519244a7040e |+| 0x12bb896209586544 |+| done
private theorem cost_4_1 : Band 3 42 4 1 :=
  0x1600a60b889f8d47 |+| 0x15fbddd63ce66f0d |+| 0x17638be17c777563 |+| 0x18cb39ecbc0b6bd1 |+| 0x1a32e7f7fba25257 |+| 0x1b9a96033b3c28f5 |+| 0x1d02440e7ad8efab |+| 0x1e69f219ba78a679 |+| 0x1fd1a024fa1b4d5f |+| 0x21394e3039c0e45d |+| 0x22a0fc3b79696b73 |+| 0x2408aa46b914e2a1 |+| 0x25705851f8c349e7 |+| 0x26d8065d3874a145 |+| 0x283fb4687828e8bb |+| 0x29a76273b7e02049 |+| 0x2b0f107ef79a47ef |+| 0x2c76be8a37575fad |+| 0x2dde6c9577176783 |+| 0x2f461aa0b6da5f71 |+| 0x30adc8abf6a04777 |+| 0x321576b736691f95 |+| 0x337d24c27634e7cb |+| 0x34e4d2cdb603a019 |+| 0x364c80d8f5d5487f |+| 0x37b42ee435a9e0fd |+| 0x391bdcef75816993 |+| 0x3a838afab55be241 |+| 0x3beb3905f5394b07 |+| 0x3d52e7113519a3e5 |+| 0x3eba951c74fcecdb |+| 0x40224327b4e325e9 |+| 0x4189f132f4cc4f0f |+| 0x42f19f3e34b8684d |+| 0x44594d4974a771a3 |+| 0x45c0fb54b4996b11 |+| 0x4728a95ff48e5497 |+| 0x4890576b34862e35 |+| 0x49f805767480f7eb |+| done
private theorem cost_4_2 : Band 2 42 4 2 :=
  0x17327cfb4d0764f0 |+| 0x172db4e6e8909790 |+| 0x1728ecd2841b423c |+| 0x1937a65c34f5dba4 |+| 0x1b465fe5e5df2584 |+| 0x1d55196f96d71fdc |+| 0x1f63d2f947ddcaac |+| 0x21728c82f8f325f4 |+| 0x2381460caa1731b4 |+| 0x258fff965b49edec |+| 0x279eb9200c8b5a9c |+| 0x29ad72a9bddb77c4 |+| 0x2bbc2c336f3a4564 |+| 0x2dcae5bd20a7c37c |+| 0x2fd99f46d223f20c |+| 0x31e858d083aed114 |+| 0x33f7125a35486094 |+| 0x3605cbe3e6f0a08c |+| 0x3814856d98a790fc |+| 0x3a233ef74a6d31e4 |+| 0x3c31f880fc418344 |+| 0x3e40b20aae24851c |+| 0x404f6b946016376c |+| 0x425e251e12169a34 |+| 0x446cdea7c425ad74 |+| 0x467b98317643712c |+| 0x488a51bb286fe55c |+| 0x4a990b44daab0a04 |+| 0x4ca7c4ce8cf4df24 |+| 0x4eb67e583f4d64bc |+| 0x50c537e1f1b49acc |+| 0x52d3f16ba42a8154 |+| 0x54e2aaf556af1854 |+| 0x56f1647f09425fcc |+| 0x59001e08bbe457bc |+| 0x5b0ed7926e950024 |+| 0x5d1d911c21545904 |+| 0x5f2c4aa5d422625c |+| 0x613b042f86ff1c2c |+| 0x6349bdb939ea8674 |+| done
private theorem cost_5_0 : Band 5 40 5 0 :=
  0x1351795dc3485ee4 |+| 0x134cb24e112ed47a |+| 0x1347eb3e5f183a28 |+| 0x1343242ead048fee |+| 0x133e5d1efaf3d5cc |+| 0x1339960f48e60bc2 |+| 0x1334ceff96db31d0 |+| 0x133007efe4d347f6 |+| 0x132b40e032ce4e34 |+| 0x132679d080cc448a |+| 0x1321b2c0cecd2af8 |+| 0x131cebb11cd1017e |+| 0x131824a16ad7c81c |+| 0x13135d91b8e17ed2 |+| 0x130e968206ee25a0 |+| 0x1309cf7254fdbc86 |+| 0x13050862a3104384 |+| 0x13004152f125ba9a |+| 0x12fb7a433f3e21c8 |+| 0x12f6b3338d59790e |+| 0x12f1ec23db77c06c |+| 0x12ed25142998f7e2 |+| 0x12e85e0477bd1f70 |+| 0x12e396f4c5e43716 |+| 0x12decfe5140e3ed4 |+| 0x12da08d5623b36aa |+| 0x12d541c5b06b1e98 |+| 0x12d07ab5fe9df69e |+| 0x12cbb3a64cd3bebc |+| 0x12c6ec969b0c76f2 |+| 0x12c22586e9481f40 |+| 0x12bd5e773786b7a6 |+| 0x12b8976785c84024 |+| 0x12b3d057d40cb8ba |+| 0x12af094822542168 |+| done
private theorem cost_5_1 : Band 4 40 5 1 :=
  0x18127a0b4313510c |+| 0x180db2ec612c3a54 |+| 0x1a175d9df3b1e266 |+| 0x1c21084f863a7a90 |+| 0x1e2ab30118c602d2 |+| 0x20345db2ab547b2c |+| 0x223e08643de5e39e |+| 0x2447b315d07a3c28 |+| 0x26515dc7631184ca |+| 0x285b0878f5abbd84 |+| 0x2a64b32a8848e656 |+| 0x2c6e5ddc1ae8ff40 |+| 0x2e78088dad8c0842 |+| 0x3081b33f4032015c |+| 0x328b5df0d2daea8e |+| 0x349508a26586c3d8 |+| 0x369eb353f8358d3a |+| 0x38a85e058ae746b4 |+| 0x3ab208b71d9bf046 |+| 0x3cbbb368b05389f0 |+| 0x3ec55e1a430e13b2 |+| 0x40cf08cbd5cb8d8c |+| 0x42d8b37d688bf77e |+| 0x44e25e2efb4f5188 |+| 0x46ec08e08e159baa |+| 0x48f5b39220ded5e4 |+| 0x4aff5e43b3ab0036 |+| 0x4d0908f5467a1aa0 |+| 0x4f12b3a6d94c2522 |+| 0x511c5e586c211fbc |+| 0x53260909fef90a6e |+| 0x552fb3bb91d3e538 |+| 0x57395e6d24b1b01a |+| 0x5943091eb7926b14 |+| 0x5b4cb3d04a761626 |+| 0x5d565e81dd5cb150 |+| done
private theorem cost_5_2 : Band 3 40 5 2 :=
  0x1bc22187e8657b60 |+| 0x1bbd5a89edc0b582 |+| 0x1bb8938bf31d67b0 |+| 0x1f57331db5152970 |+| 0x22f5d2af771b9ba8 |+| 0x269472413930be58 |+| 0x2a3311d2fb549180 |+| 0x2dd1b164bd871520 |+| 0x317050f67fc84938 |+| 0x350ef08842182dc8 |+| 0x38ad901a0476c2d0 |+| 0x3c4c2fabc6e40850 |+| 0x3feacf3d895ffe48 |+| 0x43896ecf4beaa4b8 |+| 0x47280e610e83fba0 |+| 0x4ac6adf2d12c0300 |+| 0x4e654d8493e2bad8 |+| 0x5203ed1656a82328 |+| 0x55a28ca8197c3bf0 |+| 0x59412c39dc5f0530 |+| 0x5cdfcbcb9f507ee8 |+| 0x607e6b5d6250a918 |+| 0x641d0aef255f83c0 |+| 0x67bbaa80e87d0ee0 |+| 0x6b5a4a12aba94a78 |+| 0x6ef8e9a46ee43688 |+| 0x72978936322dd310 |+| 0x763628c7f5862010 |+| 0x79d4c859b8ed1d88 |+| 0x7d7367eb7c62cb78 |+| 0x8112077d3fe729e0 |+| 0x84b0a70f037a38c0 |+| 0x884f46a0c71bf818 |+| 0x8bede6328acc67e8 |+| 0x8f8c85c44e8b8830 |+| 0x932b2556125958f0 |+| 0x96c9c4e7d635da28 |+| done
private theorem cost_6_0 : Band 6 38 6 0 :=
  0x133662e8397b0eef |+| 0x13319d19f844252b |+| 0x132cd74bb7102b7f |+| 0x1328117d75df21eb |+| 0x13234baf34b1086f |+| 0x131e85e0f385df0b |+| 0x1319c012b25da5bf |+| 0x1314fa4471385c8b |+| 0x131034763016036f |+| 0x130b6ea7eef69a6b |+| 0x1306a8d9adda217f |+| 0x1301e30b6cc098ab |+| 0x12fd1d3d2ba9ffef |+| 0x12f8576eea96574b |+| 0x12f391a0a9859ebf |+| 0x12eecbd26877d64b |+| 0x12ea0604276cfdef |+| 0x12e54035e66515ab |+| 0x12e07a67a5601d7f |+| 0x12dbb499645e156b |+| 0x12d6eecb235efd6f |+| 0x12d228fce262d58b |+| 0x12cd632ea1699dbf |+| 0x12c89d606073560b |+| 0x12c3d7921f7ffe6f |+| 0x12bf11c3de8f96eb |+| 0x12ba4bf59da21f7f |+| 0x12b586275cb7982b |+| 0x12b0c0591bd000ef |+| 0x12abfa8adaeb59cb |+| 0x12a734bc9a09a2bf |+| 0x12a26eee592adbcb |+| done
private theorem cost_6_1 : Band 5 38 6 1 :=
  0x1ac62b4fd3ccfff0 |+| 0x1ac1656842fbb9a0 |+| 0x1d6d0ce10fb9cc54 |+| 0x2018b459dc7acf20 |+| 0x22c45bd2a93ec204 |+| 0x2570034b7605a500 |+| 0x281baac442cf7814 |+| 0x2ac7523d0f9c3b40 |+| 0x2d72f9b5dc6bee84 |+| 0x301ea12ea93e91e0 |+| 0x32ca48a776142554 |+| 0x3575f02042eca8e0 |+| 0x382197990fc81c84 |+| 0x3acd3f11dca68040 |+| 0x3d78e68aa987d414 |+| 0x40248e03766c1800 |+| 0x42d0357c43534c04 |+| 0x457bdcf5103d7020 |+| 0x4827846ddd2a8454 |+| 0x4ad32be6aa1a88a0 |+| 0x4d7ed35f770d7d04 |+| 0x502a7ad844036180 |+| 0x52d6225110fc3614 |+| 0x5581c9c9ddf7fac0 |+| 0x582d7142aaf6af84 |+| 0x5ad918bb77f85460 |+| 0x5d84c03444fce954 |+| 0x603067ad12046e60 |+| 0x62dc0f25df0ee384 |+| 0x6587b69eac1c48c0 |+| 0x68335e17792c9e14 |+| 0x6adf0590463fe380 |+| 0x6d8aad0913561904 |+| done
private theorem cost_6_2 : Band 4 38 6 2 :=
  0x21f0b5893fb03c29 |+| 0x21ebefc2962146b3 |+| 0x21e729fbec93c949 |+| 0x271abf9377329c1f |+| 0x2c4e552b01e01f6d |+| 0x3181eac28c9c5333 |+| 0x36b5805a17673771 |+| 0x3be915f1a240cc27 |+| 0x411cab892d291155 |+| 0x46504120b82006fb |+| 0x4b83d6b84325ad19 |+| 0x50b76c4fce3a03af |+| 0x55eb01e7595d0abd |+| 0x5b1e977ee48ec243 |+| 0x60522d166fcf2a41 |+| 0x6585c2adfb1e42b7 |+| 0x6ab95845867c0ba5 |+| 0x6feceddd11e8850b |+| 0x752083749d63aee9 |+| 0x7a54190c28ed893f |+| 0x7f87aea3b486140d |+| 0x84bb443b402d4f53 |+| 0x89eed9d2cbe33b11 |+| 0x8f226f6a57a7d747 |+| 0x94560501e37b23f5 |+| 0x99899a996f5d211b |+| 0x9ebd3030fb4dceb9 |+| 0xa3f0c5c8874d2ccf |+| 0xa9245b60135b3b5d |+| 0xae57f0f79f77fa63 |+| 0xb38b868f2ba369e1 |+| 0xb8bf1c26b7dd89d7 |+| 0xbdf2b1be44265a45 |+| 0xc3264755d07ddb2b |+| done
private theorem cost_6_3 : Band 3 38 6 3 :=
  0x23c997fc86f60174 |+| 0x23c4d256c4a95cd8 |+| 0x23c00cb1025e3048 |+| 0x23bb470b40147bc4 |+| 0x2995e8fff7bb802c |+| 0x2f708af4af88b5cc |+| 0x354b2ce9677c1ca4 |+| 0x3b25cede1f95b4b4 |+| 0x410070d2d7d57dfc |+| 0x46db12c7903b787c |+| 0x4cb5b4bc48c7a434 |+| 0x529056b1017a0124 |+| 0x586af8a5ba528f4c |+| 0x5e459a9a73514eac |+| 0x64203c8f2c763f44 |+| 0x69fade83e5c16114 |+| 0x6fd580789f32b41c |+| 0x75b0226d58ca385c |+| 0x7b8ac4621287edd4 |+| 0x81656656cc6bd484 |+| 0x8740084b8675ec6c |+| 0x8d1aaa4040a6358c |+| 0x92f54c34fafcafe4 |+| 0x98cfee29b5795b74 |+| 0x9eaa901e701c383c |+| 0xa48532132ae5463c |+| 0xaa5fd407e5d48574 |+| 0xb03a75fca0e9f5e4 |+| 0xb61517f15c25978c |+| 0xbbefb9e617876a6c |+| 0xc1ca5bdad30f6e84 |+| 0xc7a4fdcf8ebda3d4 |+| 0xcd7f9fc44a920a5c |+| 0xd35a41b9068ca21c |+| 0xd934e3adc2ad6b14 |+| done
private theorem cost_7_0 : Band 7 36 7 0 :=
  0x131b6990915139e2 |+| 0x1316a4e2d9b927de |+| 0x1311e035222405f2 |+| 0x130d1b876a91d41e |+| 0x130856d9b3029262 |+| 0x1303922bfb7640be |+| 0x12fecd7e43ecdf32 |+| 0x12fa08d08c666dbe |+| 0x12f54422d4e2ec62 |+| 0x12f07f751d625b1e |+| 0x12ebbac765e4b9f2 |+| 0x12e6f619ae6a08de |+| 0x12e2316bf6f247e2 |+| 0x12dd6cbe3f7d76fe |+| 0x12d8a810880b9632 |+| 0x12d3e362d09ca57e |+| 0x12cf1eb51930a4e2 |+| 0x12ca5a0761c7945e |+| 0x12c59559aa6173f2 |+| 0x12c0d0abf2fe439e |+| 0x12bc0bfe3b9e0362 |+| 0x12b747508440b33e |+| 0x12b282a2cce65332 |+| 0x12adbdf5158ee33e |+| 0x12a8f9475e3a6362 |+| 0x12a43499a6e8d39e |+| 0x129f6febef9a33f2 |+| 0x129aab3e384e845e |+| 0x1295e6908105c4e2 |+| done
private theorem cost_7_1 : Band 6 36 7 1 :=
  0x1e1bfc0058d41aa2 |+| 0x1e17372f31d4dbd4 |+| 0x2164db4e51879044 |+| 0x24b27f6d713d34cc |+| 0x2800238c90f5c96c |+| 0x2b4dc7abb0b14e24 |+| 0x2e9b6bcad06fc2f4 |+| 0x31e90fe9f03127dc |+| 0x3536b4090ff57cdc |+| 0x388458282fbcc1f4 |+| 0x3bd1fc474f86f724 |+| 0x3f1fa0666f541c6c |+| 0x426d44858f2431cc |+| 0x45bae8a4aef73744 |+| 0x49088cc3cecd2cd4 |+| 0x4c5630e2eea6127c |+| 0x4fa3d5020e81e83c |+| 0x52f179212e60ae14 |+| 0x563f1d404e426404 |+| 0x598cc15f6e270a0c |+| 0x5cda657e8e0ea02c |+| 0x6028099dadf92664 |+| 0x6375adbccde69cb4 |+| 0x66c351dbedd7031c |+| 0x6a10f5fb0dca599c |+| 0x6d5e9a1a2dc0a034 |+| 0x70ac3e394db9d6e4 |+| 0x73f9e2586db5fdac |+| 0x774786778db5148c |+| 0x7a952a96adb71b84 |+| done
private theorem cost_7_2 : Band 5 36 7 2 :=
  0x29b468fd630b361e |+| 0x29afa44d234e482a |+| 0x29aadf9ce392d242 |+| 0x30736b194f94ed48 |+| 0x373bf695bba5b8c6 |+| 0x3e04821227c534bc |+| 0x44cd0d8e93f3612a |+| 0x4b95990b00303e10 |+| 0x525e24876c7bcb6e |+| 0x5926b003d8d60944 |+| 0x5fef3b80453ef792 |+| 0x66b7c6fcb1b69658 |+| 0x6d8052791e3ce596 |+| 0x7448ddf58ad1e54c |+| 0x7b116971f775957a |+| 0x81d9f4ee6427f620 |+| 0x88a2806ad0e9073e |+| 0x8f6b0be73db8c8d4 |+| 0x96339763aa973ae2 |+| 0x9cfc22e017845d68 |+| 0xa3c4ae5c84803066 |+| 0xaa8d39d8f18ab3dc |+| 0xb155c5555ea3e7ca |+| 0xb81e50d1cbcbcc30 |+| 0xbee6dc4e3902610e |+| 0xc5af67caa647a664 |+| 0xcc77f347139b9c32 |+| 0xd3407ec380fe4278 |+| 0xda090a3fee6f9936 |+| 0xe0d195bc5befa06c |+| 0xe79a2138c97e581a |+| done
private theorem cost_7_3 : Band 4 36 7 3 :=
  0x2ef906ea21978e22 |+| 0x2ef4425ac91cf108 |+| 0x2eef7dcb70a3cbfa |+| 0x2eeab93c182c1ef8 |+| 0x37483ac86dc5741c |+| 0x3fa5bc54c384fa78 |+| 0x48033de1196ab20c |+| 0x5060bf6d6f769ad8 |+| 0x58be40f9c5a8b4dc |+| 0x611bc2861c010018 |+| 0x69794412727f7c8c |+| 0x71d6c59ec9242a38 |+| 0x7a34472b1fef091c |+| 0x8291c8b776e01938 |+| 0x8aef4a43cdf75a8c |+| 0x934ccbd02534cd18 |+| 0x9baa4d5c7c9870dc |+| 0xa407cee8d42245d8 |+| 0xac6550752bd24c0c |+| 0xb4c2d20183a88378 |+| 0xbd20538ddba4ec1c |+| 0xc57dd51a33c785f8 |+| 0xcddb56a68c10510c |+| 0xd638d832e47f4d58 |+| 0xde9659bf3d147adc |+| 0xe6f3db4b95cfd998 |+| 0xef515cd7eeb1698c |+| 0xf7aede6447b92ab8 |+| 0x1000c5ff0a0e71d1c |+| 0x10869e17cfa3b40b8 |+| 0x110c7630953b5958c |+| 0x11924e495ad561b98 |+| done
private theorem cost_8_0 : Band 8 32 8 0 :=
  0x12fdb72e4c776c45 |+| 0x12f8f3e2ed05c3cd |+| 0x12f430978d970b6d |+| 0x12ef6d4c2e2b4325 |+| 0x12eaaa00cec26af5 |+| 0x12e5e6b56f5c82dd |+| 0x12e1236a0ff98add |+| 0x12dc601eb09982f5 |+| 0x12d79cd3513c6b25 |+| 0x12d2d987f1e2436d |+| 0x12ce163c928b0bcd |+| 0x12c952f13336c445 |+| 0x12c48fa5d3e56cd5 |+| 0x12bfcc5a7497057d |+| 0x12bb090f154b8e3d |+| 0x12b645c3b6030715 |+| 0x12b1827856bd7005 |+| 0x12acbf2cf77ac90d |+| 0x12a7fbe1983b122d |+| 0x12a3389638fe4b65 |+| 0x129e754ad9c474b5 |+| 0x1299b1ff7a8d8e1d |+| 0x1294eeb41b59979d |+| 0x12902b68bc289135 |+| done
private theorem cost_8_1 : Band 7 32 8 1 :=
  0x2213b0bdfd75475d |+| 0x220eed24278bd8f7 |+| 0x25fe8e0a8176f809 |+| 0x29ee2ef0db650733 |+| 0x2dddcfd735560675 |+| 0x31cd70bd8f49f5cf |+| 0x35bd11a3e940d541 |+| 0x39acb28a433aa4cb |+| 0x3d9c53709d37646d |+| 0x418bf456f7371427 |+| 0x457b953d5139b3f9 |+| 0x496b3623ab3f43e3 |+| 0x4d5ad70a0547c3e5 |+| 0x514a77f05f5333ff |+| 0x553a18d6b9619431 |+| 0x5929b9bd1372e47b |+| 0x5d195aa36d8724dd |+| 0x6108fb89c79e5557 |+| 0x64f89c7021b875e9 |+| 0x68e83d567bd58693 |+| 0x6cd7de3cd5f58755 |+| 0x70c77f233018782f |+| 0x74b720098a3e5921 |+| 0x78a6c0efe4672a2b |+| 0x7c9661d63e92eb4d |+| done
private theorem cost_8_2 : Band 6 32 8 2 :=
  0x330cf2f4eb1ac1a6 |+| 0x33082f7bfc73a41a |+| 0x33036c030dcdfe9a |+| 0x3b60ed8542772ab6 |+| 0x43be6f07772f074a |+| 0x4c1bf089abf59456 |+| 0x5479720be0cad1da |+| 0x5cd6f38e15aebfd6 |+| 0x653475104aa15e4a |+| 0x6d91f6927fa2ad36 |+| 0x75ef7814b4b2ac9a |+| 0x7e4cf996e9d15c76 |+| 0x86aa7b191efebcca |+| 0x8f07fc9b543acd96 |+| 0x97657e1d89858eda |+| 0x9fc2ff9fbedf0096 |+| 0xa8208121f44722ca |+| 0xb07e02a429bdf576 |+| 0xb8db84265f43789a |+| 0xc13905a894d7ac36 |+| 0xc996872aca7a904a |+| 0xd1f408ad002c24d6 |+| 0xda518a2f35ec69da |+| 0xe2af0bb16bbb5f56 |+| 0xeb0c8d33a199054a |+| 0xf36a0eb5d7855bb6 |+| done
private theorem cost_8_3 : Band 5 32 8 3 :=
  0x3cbf6eb8d5410d65 |+| 0x3cbaab60cddc40b3 |+| 0x3cb5e808c678ec0d |+| 0x3cb124b0bf170f73 |+| 0x479695d26a2c9e11 |+| 0x527c06f415685de7 |+| 0x5d617815c0ca4ef5 |+| 0x6846e9376c52713b |+| 0x732c5a591800c4b9 |+| 0x7e11cb7ac3d5496f |+| 0x88f73c9c6fcfff5d |+| 0x93dcadbe1bf0e683 |+| 0x9ec21edfc837fee1 |+| 0xa9a7900174a54877 |+| 0xb48d01232138c345 |+| 0xbf727244cdf26f4b |+| 0xca57e3667ad24c89 |+| 0xd53d548827d85aff |+| 0xe022c5a9d5049aad |+| 0xeb0836cb82570b93 |+| 0xf5eda7ed2fcfadb1 |+| 0x100d3190edd6e8107 |+| 0x10bb88a308b338595 |+| 0x1169dfb52391ebb5b |+| 0x121836c73e7302259 |+| 0x12c68dd959567ba8f |+| 0x1374e4eb743c583fd |+| done
private theorem cost_8_4 : Band 4 32 8 4 :=
  0x3f3f5f67a9d0be60 |+| 0x3f3a9c3089ae4288 |+| 0x3f35d8f9698d3ebc |+| 0x3f3115c2496db2fc |+| 0x3f2c528b294f9f48 |+| 0x4ab8d1257c0bf808 |+| 0x56454fbfcf11c320 |+| 0x61d1ce5a22610090 |+| 0x6d5e4cf475f9b058 |+| 0x78eacb8ec9dbd278 |+| 0x84774a291e0766f0 |+| 0x9003c8c3727c6dc0 |+| 0x9b90475dc73ae6e8 |+| 0xa71cc5f81c42d268 |+| 0xb2a9449271943040 |+| 0xbe35c32cc72f0070 |+| 0xc9c241c71d1342f8 |+| 0xd54ec0617340f7d8 |+| 0xe0db3efbc9b81f10 |+| 0xec67bd962078b8a0 |+| 0xf7f43c307782c488 |+| 0x10380bacaced642c8 |+| 0x10f0d396526733360 |+| 0x11a99b7ff7e599650 |+| 0x126263699d6896b98 |+| 0x131b2b5342f02b338 |+| 0x13d3f33ce87c56d30 |+| 0x148cbb268e0d19980 |+| done
private theorem cost_9_0 : Band 9 28 9 0 :=
  0x12e2c6e000df6da2 |+| 0x12de04b52b0c9cea |+| 0x12d9428a553cbc4a |+| 0x12d4805f7f6fcbc2 |+| 0x12cfbe34a9a5cb52 |+| 0x12cafc09d3debafa |+| 0x12c639defe1a9aba |+| 0x12c177b428596a92 |+| 0x12bcb589529b2a82 |+| 0x12b7f35e7cdfda8a |+| 0x12b33133a7277aaa |+| 0x12ae6f08d1720ae2 |+| 0x12a9acddfbbf8b32 |+| 0x12a4eab3260ffb9a |+| 0x12a0288850635c1a |+| 0x129b665d7ab9acb2 |+| 0x1296a432a512ed62 |+| 0x1291e207cf6f1e2a |+| 0x128d1fdcf9ce3f0a |+| done
private theorem cost_9_1 : Band 8 28 9 1 :=
  0x26ad7e1f4d0fb8fc |+| 0x26a8bb9be0f85218 |+| 0x2b3a59288dd812e6 |+| 0x2fcbf6b53abac3cc |+| 0x345d9441e7a064ca |+| 0x38ef31ce9488f5e0 |+| 0x3d80cf5b4174770e |+| 0x42126ce7ee62e854 |+| 0x46a40a749b5449b2 |+| 0x4b35a80148489b28 |+| 0x4fc7458df53fdcb6 |+| 0x5458e31aa23a0e5c |+| 0x58ea80a74f37301a |+| 0x5d7c1e33fc3741f0 |+| 0x620dbbc0a93a43de |+| 0x669f594d564035e4 |+| 0x6b30f6da03491802 |+| 0x6fc29466b054ea38 |+| 0x745431f35d63ac86 |+| 0x78e5cf800a755eec |+| done
private theorem cost_9_2 : Band 7 28 9 2 :=
  0x3dfa9596f5e65f70 |+| 0x3df5d33471114966 |+| 0x3df110d1ec3dab68 |+| 0x47e38839024a1fb4 |+| 0x51d5ffa018654478 |+| 0x5bc877072e8f19b4 |+| 0x65baee6e44c79f68 |+| 0x6fad65d55b0ed594 |+| 0x799fdd3c7164bc38 |+| 0x839254a387c95354 |+| 0x8d84cc0a9e3c9ae8 |+| 0x97774371b4be92f4 |+| 0xa169bad8cb4f3b78 |+| 0xab5c323fe1ee9474 |+| 0xb54ea9a6f89c9de8 |+| 0xbf41210e0f5957d4 |+| 0xc93398752624c238 |+| 0xd3260fdc3cfedd14 |+| 0xdd18874353e7a868 |+| 0xe70afeaa6adf2434 |+| 0xf0fd761181e55078 |+| done
private theorem cost_9_3 : Band 6 28 9 3 :=
  0x4d0def89e1cfee38 |+| 0x4d092d48443d2908 |+| 0x4d046b06a6abdbe4 |+| 0x4cffa8c5091c06cc |+| 0x5a6d095b226a05fe |+| 0x67da69f13bde3668 |+| 0x7547ca875578980a |+| 0x82b52b1d6f392ae4 |+| 0x90228bb3891feef6 |+| 0x9d8fec49a32ce440 |+| 0xaafd4cdfbd600ac2 |+| 0xb86aad75d7b9627c |+| 0xc5d80e0bf238eb6e |+| 0xd3456ea20cdea598 |+| 0xe0b2cf3827aa90fa |+| 0xee202fce429cad94 |+| 0xfb8d90645db4fb66 |+| 0x108faf0fa78f37a70 |+| 0x11668519094582ab2 |+| 0x123d5b226afe30c2c |+| 0x1314312bccb941ede |+| 0x13eb07352e76b62c8 |+| done
private theorem cost_9_4 : Band 5 28 9 4 :=
  0x53e7875f2035e694 |+| 0x53e2c53e69e5723e |+| 0x53de031db39675f4 |+| 0x53d940fcfd48f1b6 |+| 0x53d47edc46fce584 |+| 0x62d6d6eec2e73954 |+| 0x71d92f013f1aff7c |+| 0x80db8713bb9837fc |+| 0x8fdddf26385ee2d4 |+| 0x9ee03738b56f0004 |+| 0xade28f4b32c88f8c |+| 0xbce4e75db06b916c |+| 0xcbe73f702e5805a4 |+| 0xdae99782ac8dec34 |+| 0xe9ebef952b0d451c |+| 0xf8ee47a7a9d6105c |+| 0x107f09fba28e84df4 |+| 0x116f2f7cca843fde4 |+| 0x125f54fdf27e9202c |+| 0x134f7a7f1a7d7b4cc |+| 0x143fa0004280fbbc4 |+| 0x152fc5816a8913514 |+| 0x161feb029295c20bc |+| done
private theorem cost_10_0 : Band 10 22 10 0 :=
  0x12c51dc8e71f083b |+| 0x12c05d006972a10f |+| 0x12bb9c37ebc929fb |+| 0x12b6db6f6e22a2ff |+| 0x12b21aa6f07f0c1b |+| 0x12ad59de72de654f |+| 0x12a89915f540ae9b |+| 0x12a3d84d77a5e7ff |+| 0x129f1784fa0e117b |+| 0x129a56bc7c792b0f |+| 0x129595f3fee734bb |+| 0x1290d52b81582e7f |+| done
private theorem cost_10_1 : Band 9 22 10 1 :=
  0x2be68dfbc94ffc07 |+| 0x2be1ccd095922e71 |+| 0x3115674563ee22c7 |+| 0x364901ba324d0735 |+| 0x3b7c9c2f00aedbbb |+| 0x40b036a3cf13a059 |+| 0x45e3d1189d7b550f |+| 0x4b176b8d6be5f9dd |+| 0x504b06023a538ec3 |+| 0x557ea07708c413c1 |+| 0x5ab23aebd73788d7 |+| 0x5fe5d560a5adee05 |+| 0x65196fd57427434b |+| done
private theorem cost_10_2 : Band 8 22 10 2 :=
  0x4a7d1584aebab5b7 |+| 0x4a7854597afb7015 |+| 0x4a73932e473da27f |+| 0x55fb009b25f127e1 |+| 0x61826e0804b35dbb |+| 0x6d09db74e384440d |+| 0x789148e1c263dad7 |+| 0x8418b64ea1522219 |+| 0x8fa023bb804f19d3 |+| 0x9b2791285f5ac205 |+| 0xa6aefe953e751aaf |+| 0xb2366c021d9e23d1 |+| 0xbdbdd96efcd5dd6b |+| 0xc94546dbdc1c477d |+| done
private theorem cost_10_3 : Band 7 22 10 3 :=
  0x5fe4406ddfe88902 |+| 0x5fdf7f63936b943a |+| 0x5fdabe5946f0177e |+| 0x5fd5fd4efa7612ce |+| 0x6fcb4d7a69404b7a |+| 0x7fc09da5d830b55e |+| 0x8fb5edd14747507a |+| 0x9fab3dfcb6841cce |+| 0xafa08e2825e71a5a |+| 0xbf95de539570491e |+| 0xcf8b2e7f051fa91a |+| 0xdf807eaa74f53a4e |+| 0xef75ced5e4f0fcba |+| 0xff6b1f015512f05e |+| 0x10f606f2cc55b153a |+| done
private theorem cost_10_4 : Band 6 22 10 4 :=
  0x6c1eb1f50b24cb89 |+| 0x6c19f10ba5ea279b |+| 0x6c15302240b0fbb9 |+| 0x6c106f38db7947e3 |+| 0x6c0bae4f76430c19 |+| 0x7e88efd7d2e543b7 |+| 0x910631602fd0edad |+| 0xa38372e88d0609fb |+| 0xb600b470ea8498a1 |+| 0xc87df5f9484c999f |+| 0xdafb3781a65e0cf5 |+| 0xed78790a04b8f2a3 |+| 0xfff5ba92635d4aa9 |+| 0x11272fc1ac24b1507 |+| 0x124f03da3218251bd |+| 0x1376d7f2b810300cb |+| done
private theorem cost_10_5 : Band 5 22 10 5 :=
  0x6f45b4ab5a0a316c |+| 0x6f40f3e2dc11de58 |+| 0x6f3c331a5e1b0350 |+| 0x6f377251e025a054 |+| 0x6f32b1896231b564 |+| 0x6f2df0c0e43f4280 |+| 0x8252412e619eff50 |+| 0x9576919bdf772ff8 |+| 0xa89ae2095dc7d478 |+| 0xbbbf3276dc90ecd0 |+| 0xcee382e45bd27900 |+| 0xe207d351db8c7908 |+| 0xf52c23bf5bbeece8 |+| 0x10850742cdc69d4a0 |+| 0x11b74c49a5d8d3030 |+| 0x12e991507df28ff98 |+| 0x141bd6575613d42d8 |+| done
private theorem cost_11_0 : Band 11 14 11 0 :=
  0x12aa3683f818e002 |+| 0x12a576dc040b5096 |+| 0x12a0b7341000b142 |+| done
private theorem cost_11_1 : Band 10 14 11 1 :=
  0x31c45b720827d808 |+| 0x31bf9b5d3e3c11f4 |+| 0x379532785f8ca806 |+| 0x3d6ac99380e02e30 |+| done
private theorem cost_11_2 : Band 9 14 11 2 :=
  0x5894a754a0f6f756 |+| 0x588fe73fd709b936 |+| 0x588b272b0d1df322 |+| 0x65a78a7ccd34c0b4 |+| 0x72c3edce8d5a3ebe |+| done
private theorem cost_11_3 : Band 8 14 11 3 :=
  0x7542a38bed925e72 |+| 0x753de3980ae7712c |+| 0x753923a4283dfbf2 |+| 0x753463b04595fec4 |+| 0x87b1a3502298a804 |+| 0x9a2ee2efffc1827c |+| done
private theorem cost_11_4 : Band 7 14 11 4 :=
  0x87d0ef6dda34bc62 |+| 0x87cc2f9adecc1ff6 |+| 0x87c76fc7e364fb96 |+| 0x87c2aff4e7ff4f42 |+| 0x87bdf021ec9b1afa |+| 0x9db61aff42b16d80 |+| 0xb3ae45dc9911325e |+| done
private theorem cost_11_5 : Band 6 14 11 5 :=
  0x903f85c201806326 |+| 0x903ac60fed5a1794 |+| 0x9036065dd935440e |+| 0x903146abc511e894 |+| 0x902c86f9b0f00526 |+| 0x9027c7479ccf99c4 |+| 0xa7b4eb5eccff7de8 |+| 0xbf420f75fda7d5e4 |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 11) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 25508019030307119292 := by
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
