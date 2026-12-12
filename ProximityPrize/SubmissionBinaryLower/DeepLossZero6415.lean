import ProximityPrize.SubmissionBinaryLower.DeepLossZero6415A
import ProximityPrize.SubmissionBinaryLower.DeepLossZero6415B
import ProximityPrize.SubmissionBinaryLower.DeepLossZero6415C
import ProximityPrize.SubmissionBinaryLower.DeepLossZero6415D
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem signed_loss_6415_zero
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : -1 ≤ h) (ho : -1 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -11 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    14*(g1-R) ≤ 3*k+42*x+6*chg+30 := by
  by_contra! bad
  rcases hrg with hrga0 | hrga1
  · rcases hpe with ⟨hpea0, hpea1⟩ | hpea2
    · rcases hsc with ⟨hsca0, hsca1⟩ | ⟨hsca2, hsca3⟩
      · rcases hep with hepa0 | hepa1
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · exact loss_zero_leaf0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca1 hloss hm ho hpeq hsca1 hsf
          · exact loss_zero_leaf1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca4 hloss hm ho hpeq hsca1 hsf
          · exact loss_zero_leaf2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP hcf hchgLo hdl hepa0 hg1ca5 hg1ca7 hloss hm ho hpeq hsca1 hsf
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · exact loss_zero_leaf3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca1 hloss hm ho hpeq hsca1 hsf
          · exact loss_zero_leaf4 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca4 hloss hm ho hpeq hsca1 hsf
          · exact loss_zero_leaf5 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca7 hloss hm ho hpeq hsca1 hsf
      · rcases hep with hepa0 | hepa1
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact loss_zero_leaf6 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg hg1ca0 hg1ca1 hm hmp ho hpba1 hsf
            · exact loss_zero_leaf7 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca0 hg1ca1 hh hm hmp ho hpba3 hsf hwr
            · exact loss_zero_leaf8 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca0 hg1ca1 hh hm hmp ho hpba5 hsf hwr
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_zero_leaf9 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra0 hdl hepa0 hg1ca4 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
            · exact loss_zero_leaf10 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hchg hcra2 hdeq hdl hepa0 hg1ca2 hg1ca4 hloss ho hpea0 hpeq hratio hrga0 hsca3 hsf hyd hzd
            · exact loss_zero_leaf11 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra5 hdl hepa0 hg1ca4 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
          · exact loss_zero_leaf12 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP hSeq hVeq hcf hchgLo hdeq hdl hepa0 hg1ca5 hg1ca7 hloss ho hpea0 hpeq hratio hrga0 hsca3 hsf hzd
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_zero_leaf13 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra0 hdl hepa1 hg1ca1 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_zero_leaf14 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg1ca1 hmp ho hpba1 hpea0 hsca2 hsf hwr hyd
              · exact loss_zero_leaf15 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg hg1ca0 hg1ca1 hh hmp ho hpba3 hsca2 hsf hwr
              · exact loss_zero_leaf16 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca0 hg1ca1 hh hloss hmp ho hpba5 hpea0 hpeq hsca3 hsf hwr
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_zero_leaf17 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa1 hg1ca1 hm hmcap hmp ho hpba1 hsf hwr hyd
              · exact loss_zero_leaf18 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra5 hdl hepa1 hg1ca1 hloss hm hpea0 hpeq hsca3 hsf hwr hzd
              · exact loss_zero_leaf18 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra5 hdl hepa1 hg1ca1 hloss hm hpea0 hpeq hsca3 hsf hwr hzd
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_zero_leaf19 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra0 hdl hepa1 hg1ca4 hloss hm hpea0 hpeq hsca3 hsf hwr hzd
            · exact loss_zero_leaf20 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq hchg hcra2 hdeq hdl hepa1 hg1ca2 hg1ca4 hloss hm ho hpea0 hpeq hratio hrga0 hsca3 hsf hyd hzd
            · exact loss_zero_leaf21 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hchg hcra4 hcra5 hdl hepa1 hg1ca2 hg1ca4 hloss ho hpea0 hpeq hsca3 hsf hwr hyd hzd
          · exact loss_zero_leaf22 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP hSeq hVeq hcf hchgLo hdeq hdl hepa1 hg1ca5 hg1ca7 hloss ho hpea0 hpeq hratio hrga0 hsca3 hsf hzd
    · rcases hsc with ⟨hsca0, hsca1⟩ | ⟨hsca2, hsca3⟩
      · rcases hep with hepa0 | hepa1
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · exact loss_zero_leaf0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca1 hloss hm ho hpeq hsca1 hsf
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_zero_leaf23 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hchg hcra0 hdl hepa0 hg1ca2 hg1ca4 hloss hm hpea2 hpeq hsca1 hsf hwr hzd
            · exact loss_zero_leaf24 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hchg hcra2 hdl hepa0 hg1ca2 hg1ca4 hloss hm ho hpeq hsca1 hsf hyd
            · exact loss_zero_leaf25 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hchg hcra4 hcra5 hdl hepa0 hg1ca2 hg1ca4 hloss hm ho hpeq hsca1 hsf hyd
          · exact loss_zero_leaf2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP hcf hchgLo hdl hepa0 hg1ca5 hg1ca7 hloss hm ho hpeq hsca1 hsf
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · exact loss_zero_leaf3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca1 hloss hm ho hpeq hsca1 hsf
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_zero_leaf26 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hchg hcra0 hdl hepa1 hg1ca2 hg1ca4 hloss hm hpea2 hpeq hsca1 hsf hwr hzd
            · exact loss_zero_leaf27 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hchg hcra2 hdl hepa1 hg1ca2 hg1ca4 hloss hm ho hpeq hsca1 hsf hyd
            · exact loss_zero_leaf28 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hchg hcra4 hcra5 hdl hepa1 hg1ca2 hg1ca4 hloss hm ho hpeq hsca1 hsf hyd
          · exact loss_zero_leaf29 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP hcf hchgLo hdl hepa1 hg1ca5 hg1ca7 hloss hm ho hpeq hsca1 hsf
      · rcases hep with hepa0 | hepa1
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact loss_zero_leaf6 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg hg1ca0 hg1ca1 hm hmp ho hpba1 hsf
            · exact loss_zero_leaf7 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca0 hg1ca1 hh hm hmp ho hpba3 hsf hwr
            · exact loss_zero_leaf8 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca0 hg1ca1 hh hm hmp ho hpba5 hsf hwr
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_zero_leaf30 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq ha hchg hcra0 hdeq hdl hepa0 hg1ca2 hg1ca4 hloss hpea2 hpeq hratio hrga0 hsca3 hsf hwr hzd
            · exact loss_zero_leaf31 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hchg hcra2 hcra3 hdeq hdl hepa0 hg1ca2 hg1ca4 hloss ho hpeq hratio hrga0 hsca3 hsf hwr hyd hzd
            · exact loss_zero_leaf32 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hchg hcra4 hcra5 hdeq hdl hepa0 hg1ca2 hg1ca4 ho hratio hrga0 hsca2 hsf hwr hyd hzd
          · exact loss_zero_leaf33 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq ha hchgLo hdeq hdl hepa0 hg1ca5 hg1ca7 hloss hmcap hpea2 hpeq hratio hrga0 hsca3 hsf hzd
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact loss_zero_leaf34 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hcf hchg hdl hepa1 hg hg1ca0 hg1ca1 hmp ho hpba1 hpea2 hsca2 hsf hwr
            · exact loss_zero_leaf35 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hcf hchg hdl hepa1 hg1ca0 hg1ca1 hh hloss hmp hpba3 hpea2 hpeq hsca2 hsca3 hsf hwr
            · exact loss_zero_leaf36 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP ha hcf hchg hdl hepa1 hg1ca0 hg1ca1 hh hloss hmp ho hpba5 hpea2 hpeq hsca3 hsf hwr
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_zero_leaf37 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq ha hchg hcra0 hdeq hdl hepa1 hg1ca2 hg1ca4 hloss hpea2 hpeq hratio hrga0 hsca3 hsf hwr hzd
            · exact loss_zero_leaf38 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hchg hcra2 hcra3 hdeq hdl hepa1 hg1ca2 hg1ca4 hloss ho hpeq hratio hrga0 hsca3 hsf hwr hyd hzd
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_zero_leaf39 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hcf hchg hcra4 hdl hepa1 hg1ca2 hg1ca3 hg1ca4 hloss hmp ho hpba1 hpea2 hpeq hsca3 hsf hwr hyd
              · exact loss_zero_leaf40 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hcf hchg hcra4 hcra5 hdl hepa1 hg1ca4 hh hloss hmp ho hpba3 hpea2 hpeq hsca3 hsf hwr hyd
              · exact loss_zero_leaf41 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra4 hcra5 hdl hepa1 hg1ca2 hg1ca3 hg1ca4 hh hmp ho hpba5 hsca2 hsf hwr hyd
          · exact loss_zero_leaf42 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq ha hchgLo hdeq hdl hepa1 hg hg1ca5 hg1ca7 hloss ho hpea2 hpeq hratio hrga0 hsca3 hsf hwr hzd
  · rcases hsc with ⟨hsca0, hsca1⟩ | ⟨hsca2, hsca3⟩
    · rcases hep with hepa0 | hepa1
      · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
        · exact loss_zero_leaf0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca1 hloss hm ho hpeq hsca1 hsf
        · exact loss_zero_leaf1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca4 hloss hm ho hpeq hsca1 hsf
        · exact loss_zero_leaf2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP hcf hchgLo hdl hepa0 hg1ca5 hg1ca7 hloss hm ho hpeq hsca1 hsf
      · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
        · exact loss_zero_leaf3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca1 hloss hm ho hpeq hsca1 hsf
        · exact loss_zero_leaf4 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca4 hloss hm ho hpeq hsca1 hsf
        · exact loss_zero_leaf29 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP hcf hchgLo hdl hepa1 hg1ca5 hg1ca7 hloss hm ho hpeq hsca1 hsf
    · rcases hep with hepa0 | hepa1
      · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact loss_zero_leaf43 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hdl hepa0 hg1ca0 hg1ca1 hloss hmcap hmp ho hpba1 hpeq hsca3 hsf hwp hwr
          · exact loss_zero_leaf44 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hdl hepa0 hg1ca0 hg1ca1 hh hloss hmcap hmp ho hpba3 hpeq hsca3 hsf hwp hwr
          · exact loss_zero_leaf45 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hdl hepa0 hg1ca0 hg1ca1 hh hloss hmcap hmp ho hpba5 hpeq hsca3 hsf hwp hwr
        · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact loss_zero_leaf46 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hcf hchg hcra0 hdeq hg1ca2 hg1ca4 hloss hmcap hmp hpba1 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · exact loss_zero_leaf47 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hcf hchgLo hcra0 hdeq hepa0 hg1ca2 hg1ca4 hh hloss hmcap hmp hpba3 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · exact loss_zero_leaf48 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hcf hchg hcra0 hdeq hepa0 hg1ca2 hg1ca4 hh hloss hmp hpba4 hpba5 hpeq hratio hrga1 hsca3 hsf hwr hzd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact loss_zero_leaf49 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hcra3 hdl hepa0 hg1ca2 hg1ca3 hg1ca4 hloss hmp ho hpba1 hpeq hsca3 hsf hwr hyd
            · exact loss_zero_leaf50 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hcra3 hdl hepa0 hg1ca2 hg1ca3 hg1ca4 hh hloss hmp ho hpba3 hpeq hsca3 hsf hwr hyd
            · exact loss_zero_leaf51 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hdl hepa0 hg1ca2 hg1ca4 hh hloss hmp ho hpba4 hpba5 hpeq hsca3 hsf hwr hyd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact loss_zero_leaf52 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra4 hcra5 hdl hepa0 hg1ca2 hg1ca3 hg1ca4 hloss hmp ho hpba1 hpeq hsca3 hsf hwr hyd
            · exact loss_zero_leaf53 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra4 hcra5 hdl hepa0 hg1ca2 hg1ca4 hh hloss hmp ho hpba2 hpba3 hpeq hsca3 hsf hwr hyd
            · exact loss_zero_leaf54 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra4 hcra5 hdl hepa0 hg1ca2 hg1ca3 hg1ca4 hh hloss hmp ho hpba5 hpeq hsca3 hsf hwr hyd
        · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact loss_zero_leaf55 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchgLo hcra0 hdl hepa0 hg1ca5 hg1ca7 hloss hmcap hmp hpba1 hpeq hsca3 hsf hwr hzd
            · exact loss_zero_leaf56 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchgLo hcra0 hdl hepa0 hg1ca5 hg1ca7 hh hloss hmcap hmp hpba3 hpeq hsca3 hsf hwr hzd
            · exact loss_zero_leaf57 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchgLo hcra0 hdl hepa0 hg hg1ca5 hg1ca7 hh hloss hmp ho hpba4 hpba5 hpeq hsca3 hsf hwr hzd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact loss_zero_leaf58 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hdl hepa0 hg1ca5 hg1ca7 hloss hmcap hmp ho hpba1 hpeq hsca3 hsf hwr hyd
            · exact loss_zero_leaf59 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hdl hepa0 hg1ca5 hg1ca7 hh hloss hmcap hmp ho hpba3 hpeq hsca3 hsf hwr hyd
            · exact loss_zero_leaf60 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hdl hepa0 hg1ca5 hg1ca7 hh hloss hmp ho hpba4 hpba5 hpeq hsca3 hsf hwr hyd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact loss_zero_leaf61 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchgLo hcra4 hcra5 hdl hepa0 hg1ca5 hg1ca6 hg1ca7 hm hmp ho hpba1 hsf hyd
            · exact loss_zero_leaf62 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra4 hcra5 hdl hepa0 hg1ca5 hg1ca6 hg1ca7 hh hloss hmp ho hpba3 hpeq hsca3 hsf hwr hyd
            · exact loss_zero_leaf63 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra4 hcra5 hdl hepa0 hg1ca5 hg1ca7 hh hloss hmp ho hpba4 hpba5 hpeq hsca3 hsf hwr hyd
      · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact loss_zero_leaf64 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca0 hg1ca1 hm hmcap hmp ho hpba1 hsf hwr
          · exact loss_zero_leaf65 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca0 hg1ca1 hh hm hmp ho hpba3 hsf hwr
          · exact loss_zero_leaf66 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca0 hg1ca1 hh hm hmp ho hpba5 hsf hwr
        · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact loss_zero_leaf67 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hcf hchgLo hcra0 hdeq hg1ca2 hg1ca4 hloss hmcap hmp hpba1 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · exact loss_zero_leaf68 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq hcf hchgLo hcra0 hdeq hdl hepa1 hg1ca4 hh hloss hmcap hmp hpba3 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · exact loss_zero_leaf69 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq hcf hchg hcra0 hdeq hdl hepa1 hg1ca2 hg1ca4 hh hloss hmcap hmp hpba5 hpeq hratio hrga1 hsca3 hsf hwr hzd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact loss_zero_leaf70 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hcra3 hdl hepa1 hg1ca2 hg1ca3 hg1ca4 hm hmp ho hpba1 hsf hyd
            · exact loss_zero_leaf71 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg1ca4 hh hm hmp ho hpba3 hsf hwr hyd
            · exact loss_zero_leaf72 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hcra3 hdl hepa1 hg1ca2 hg1ca3 hg1ca4 hh hmp ho hpba5 hsca2 hsf hwr hyd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact loss_zero_leaf73 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa1 hg1ca4 hm hmcap hmp ho hpba1 hsf hwr hyd
            · exact loss_zero_leaf74 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa1 hg1ca4 hh hm hmp ho hpba3 hsf hwr hyd
            · exact loss_zero_leaf75 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa1 hg1ca4 hh hmp ho hpba4 hpba5 hsca2 hsf hwr hyd
        · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact loss_zero_leaf76 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchgLo hcra0 hdl hepa1 hg1ca5 hg1ca7 hloss hmcap hmp hpba1 hpeq hsca3 hsf hwr hzd
            · exact loss_zero_leaf77 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hchgLo hcra0 hdl hepa1 hg1ca5 hg1ca7 hh hloss hmp hpba2 hpba3 hpeq hsca3 hsf hwr hzd
            · exact loss_zero_leaf78 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hchgLo hcra0 hdl hepa1 hg1ca5 hg1ca7 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact loss_zero_leaf79 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchgLo hcra2 hdl hepa1 hg1ca5 hg1ca7 hloss hmcap hmp ho hpba1 hpeq hsca3 hsf hwr hyd
            · exact loss_zero_leaf80 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchgLo hcra2 hdl hepa1 hg1ca5 hg1ca7 hh hm hmp ho hpba3 hsf hwr hyd
            · exact loss_zero_leaf81 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchgLo hcra2 hdl hepa1 hg1ca5 hg1ca7 hh hm hmp ho hpba5 hsf hwr hyd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact loss_zero_leaf82 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra4 hcra5 hdl hepa1 hg1ca5 hg1ca7 hloss hmcap hmp ho hpba1 hpeq hsca3 hsf hwr hyd
            · exact loss_zero_leaf83 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa1 hg1ca7 hh hm hmp ho hpba3 hsf hwr hyd
            · exact loss_zero_leaf84 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchgLo hcra4 hcra5 hdl hepa1 hg1_0 hg1ca5 hg1ca7 hh hm hmp ho hpba5 hsf hwr hyd

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
