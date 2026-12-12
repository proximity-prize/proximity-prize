import ProximityPrize.SubmissionBinaryLower.DeepLossException6415A
import ProximityPrize.SubmissionBinaryLower.DeepLossException6415B
import ProximityPrize.SubmissionBinaryLower.DeepLossException6415C
import ProximityPrize.SubmissionBinaryLower.DeepLossException6415D
import ProximityPrize.SubmissionBinaryLower.DeepLossException6415E
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem signed_loss_6415_exception
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 1 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    14*(g1-R) ≤ 3*k+42*x+6*chg+0 := by
  by_contra! bad
  rcases hrg with hrga0 | hrga1
  · rcases hpe with ⟨hpea0, hpea1⟩ | hpea2
    · rcases hsc with ⟨hsca0, hsca1⟩ | ⟨hsca2, hsca3⟩
      · rcases hep with hepa0 | hepa1
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · exact loss_exception_leaf0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hdl hepa0 hg1ca1 hloss hm ho hpeq hsca1 hsf hwp
          · exact loss_exception_leaf1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hdl hepa0 hg1ca4 hloss hm ho hpeq hsca1 hsf hwp
          · exact loss_exception_leaf2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hdl hepa0 hg1ca7 hloss hm ho hpeq hsca1 hsf hwp
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · exact loss_exception_leaf3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hdl hepa1 hg1ca1 hloss hm ho hpeq hsca1 hsf hwp
          · exact loss_exception_leaf4 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hdl hepa1 hg1ca4 hloss hm ho hpeq hsca1 hsf hwp
          · exact loss_exception_leaf5 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hdl hepa1 hg1ca7 hloss hm ho hpeq hsca1 hsf hwp
      · rcases hep with hepa0 | hepa1
        · rcases hyy with hyya0 | hyya1
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
            · exact loss_exception_leaf6 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hchg hdl hepa0 hff hg1ca0 hg1ca1 hh hloss hpea0 hpea1 hpeq hsca3 hsf hwp hyya0
            · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
              · exact loss_exception_leaf7 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra0 hdl hepa0 hg1ca4 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
              · exact loss_exception_leaf8 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hchg hcra2 hdl hepa0 hff hg1ca2 hg1ca4 hh hloss hpea0 hpea1 hpeq hsca3 hsf hyd hyya0
              · exact loss_exception_leaf9 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hchg hcra4 hcra5 hdl hepa0 hff hg1ca2 hg1ca4 hh hloss hpea0 hpea1 hpeq hsca3 hsf hyd hyya0
            · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
              · exact loss_exception_leaf10 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hchgLo hcra0 hdl hepa0 hff hg hg1ca5 hg1ca7 hh hloss hpea0 hpeq hsca3 hsf hwr hyya0 hzd
              · exact loss_exception_leaf11 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hchg hcra2 hdl hepa0 hff hg hg1_0 hg1ca7 hh hloss hpea1 hpeq hsca3 hsf hwr hyd hyya0
              · exact loss_exception_leaf12 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hchgLo hcra4 hcra5 hdl hepa0 hff hg1ca5 hg1ca6 hg1ca7 hh hpea1 hsca2 hsf hwr hyd hyya0
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
            · exact loss_exception_leaf13 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hchg hdl hepa0 hff hg1ca0 hg1ca1 hh hloss hpea0 hpea1 hpeq hsca3 hsf hwp hyya1
            · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
              · exact loss_exception_leaf7 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra0 hdl hepa0 hg1ca4 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
              · exact loss_exception_leaf14 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hchg hcra2 hdl hepa0 hff hg1ca2 hg1ca4 hh hm ho hpea1 hsf hyd hyya1
              · exact loss_exception_leaf15 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hchg hcra4 hcra5 hdl hepa0 hff hg1ca2 hg1ca4 hh hm ho hpea1 hsf hyd hyya1
            · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
              · exact loss_exception_leaf16 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra0 hdl hepa0 hg1ca7 hloss hm hpea0 hpeq hsca3 hsf hwr hzd
              · exact loss_exception_leaf17 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hchg hcra2 hdl hepa0 hff hg1ca5 hg1ca7 hh hloss ho hpea0 hpea1 hpeq hsca3 hsf hyd hyya1
              · exact loss_exception_leaf18 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hchg hcra4 hcra5 hdl hepa0 hff hg1ca5 hg1ca7 hh hmcap ho hpea1 hsca2 hsf hyd hyya1
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_exception_leaf19 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra0 hdl hepa1 hg1ca1 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_exception_leaf20 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg1ca1 hmp ho hpba1 hpea0 hsca2 hsf hwr hyd
              · exact loss_exception_leaf21 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg1ca1 hh hmp ho hpba3 hpea0 hsca2 hsf hwr hyd
              · exact loss_exception_leaf22 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg hg1ca1 hh hmp ho hpba5 hsca2 hsf hwr hyd
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_exception_leaf23 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra5 hdl hepa1 hg hg1ca0 hg1ca1 hmp ho hpba1 hsca2 hsf hwr hzd
              · exact loss_exception_leaf24 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra5 hdl hepa1 hg hg1ca0 hg1ca1 hh hmp ho hpba3 hsca2 hsf hwr hzd
              · exact loss_exception_leaf25 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra5 hdl hepa1 hg hg1ca0 hg1ca1 hh hmp ho hpba5 hsca2 hsf hwr hzd
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_exception_leaf26 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra0 hdl hepa1 hg1ca4 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
            · exact loss_exception_leaf27 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hchg hcra2 hdeq hdl hepa1 hg1ca2 hg1ca4 hloss ho hpea0 hpeq hratio hrga0 hsca3 hsf hyd hzd
            · exact loss_exception_leaf28 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq hchg hcra4 hcra5 hdeq hdl hepa1 hg hg1ca2 hg1ca4 hloss ho hpeq hratio hrga0 hsca3 hsf hwr hyd hzd
          · exact loss_exception_leaf29 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP hSeq hVeq hcf hchgLo hdeq hdl hepa1 hg1ca5 hg1ca7 hloss ho hpea0 hpeq hratio hrga0 hsca3 hsf hzd
    · rcases hsc with ⟨hsca0, hsca1⟩ | ⟨hsca2, hsca3⟩
      · rcases hep with hepa0 | hepa1
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · exact loss_exception_leaf30 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca1 hloss hm ho hpeq hsca1 hsf
          · exact loss_exception_leaf31 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca4 hloss hm ho hpeq hsca1 hsf
          · exact loss_exception_leaf32 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca7 hloss hm ho hpeq hsca1 hsf
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · exact loss_exception_leaf3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hdl hepa1 hg1ca1 hloss hm ho hpeq hsca1 hsf hwp
          · exact loss_exception_leaf4 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hdl hepa1 hg1ca4 hloss hm ho hpeq hsca1 hsf hwp
          · exact loss_exception_leaf5 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hdl hepa1 hg1ca7 hloss hm ho hpeq hsca1 hsf hwp
      · rcases hep with hepa0 | hepa1
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
              · exact loss_exception_leaf33 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hcf hchg hdl hepa0 hg hg1ca0 hg1ca1 hm hmp ho hpba1 hpea2 hsf hwr
              · exact loss_exception_leaf34 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hcf hchg hdl hepa0 hg hg1ca0 hg1ca1 hmp ho hpba1 hpea2 hsca2 hsf hwr
              · exact loss_exception_leaf34 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hcf hchg hdl hepa0 hg hg1ca0 hg1ca1 hmp ho hpba1 hpea2 hsca2 hsf hwr
            · exact loss_exception_leaf35 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca0 hg1ca1 hh hm hmp ho hpba3 hsf hwr
            · exact loss_exception_leaf36 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca0 hg1ca1 hh hm hmp ho hpba5 hsf hwr
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_exception_leaf37 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq ha hchg hcra0 hdeq hdl hepa0 hg1ca2 hg1ca4 hloss hpea2 hpeq hratio hrga0 hsca3 hsf hwr hzd
            · exact loss_exception_leaf38 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hchg hcra2 hcra3 hdeq hdl hepa0 hg1ca2 hg1ca4 hloss ho hpeq hratio hrga0 hsca3 hsf hwr hyd hzd
            · exact loss_exception_leaf39 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hchg hcra4 hcra5 hdeq hg1ca2 hg1ca4 ho hpea2 hratio hres hrga0 hsca2 hsf hwr hyd hzd
          · exact loss_exception_leaf40 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hH hSeq hVeq ha hchgLo hdeq hdl hepa0 hg1ca5 hg1ca7 hpea2 hratio hres hrga0 hsca2 hzd
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact loss_exception_leaf41 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hdl hepa1 hg1ca0 hg1ca1 hm hmcap hmp ho hpba1 hsf hwp hwr
            · exact loss_exception_leaf42 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hdl hepa1 hg1ca0 hg1ca1 hh hm hmp ho hpba3 hsf hwp hwr
            · exact loss_exception_leaf43 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca0 hg1ca1 hh hm hmp ho hpba5 hsf hwr
          · exact loss_exception_leaf44 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq ha hchg hdeq hdl hepa1 hg1ca2 hg1ca4 hloss hmcap hpea2 hpeq hratio hrga0 hsca3 hsf hzd
          · exact loss_exception_leaf45 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq ha hchg hdeq hdl hepa1 hg1_0 hg1ca5 hg1ca7 hloss hmcap hpea2 hpeq hratio hrga0 hsca3 hsf hzd
  · rcases hpe with ⟨hpea0, hpea1⟩ | hpea2
    · rcases hsc with ⟨hsca0, hsca1⟩ | ⟨hsca2, hsca3⟩
      · rcases hep with hepa0 | hepa1
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · exact loss_exception_leaf30 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca1 hloss hm ho hpeq hsca1 hsf
          · exact loss_exception_leaf31 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca4 hloss hm ho hpeq hsca1 hsf
          · exact loss_exception_leaf32 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca7 hloss hm ho hpeq hsca1 hsf
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · exact loss_exception_leaf46 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca1 hloss hm ho hpeq hsca1 hsf
          · exact loss_exception_leaf47 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca4 hloss hm ho hpeq hsca1 hsf
          · exact loss_exception_leaf48 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP hSeq hVeq hcf hchgLo hdeq hg1ca5 hg1ca6 hg1ca7 hloss ho hpeq hratio hrga1 hsca1 hsf
      · rcases hep with hepa0 | hepa1
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_exception_leaf49 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra0 hdl hepa0 hg1ca1 hloss hmcap hpea0 hpeq hsca3 hsf hwr hzd
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_exception_leaf50 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hcra2 hdl hepa0 hg1ca1 hloss hmp ho hpba1 hpea0 hpeq hsca3 hsf hwr hyd
              · exact loss_exception_leaf51 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca0 hg1ca1 hh hloss hmp ho hpba3 hpea0 hpeq hsca3 hsf hwr
              · exact loss_exception_leaf52 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca0 hg1ca1 hh hloss hmp ho hpba5 hpea0 hpeq hsca3 hsf hwr
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_exception_leaf53 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa0 hg1ca1 hmp ho hpba1 hpea0 hsca2 hsf hwr hyd
              · exact loss_exception_leaf35 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca0 hg1ca1 hh hm hmp ho hpba3 hsf hwr
              · exact loss_exception_leaf54 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hcra4 hcra5 hdl hepa0 hg1ca1 hh hloss hmp ho hpba4 hpba5 hpeq hsca3 hsf hwr hyd
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_exception_leaf55 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP hSeq hVeq hcf hchg hcra0 hdeq hepa0 hg1ca4 hloss ho hpea0 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_exception_leaf56 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hcf hchg hcra2 hdeq hepa0 hg1ca2 hg1ca3 hg1ca4 hloss hmp ho hpba1 hpea0 hpeq hratio hrga1 hsca3 hsf hwr hyd
              · exact loss_exception_leaf57 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hdl hepa0 hg1ca2 hg1ca4 hh hloss hmp ho hpba3 hpea0 hpeq hsca3 hsf hwr hyd
              · exact loss_exception_leaf58 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hcf hchg hcra2 hcra3 hdeq hepa0 hg1ca2 hg1ca3 hg1ca4 hh hmp ho hpba5 hratio hrga1 hsca2 hsf hwr hyd
            · exact loss_exception_leaf59 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hchg hcra4 hcra5 hdl hepa0 hg1ca2 hg1ca4 hloss ho hpea0 hpeq hsca3 hsf hwr hyd hzd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact loss_exception_leaf60 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP hcf hchgLo hdl hepa0 hg1ca5 hg1ca7 hloss hmp ho hpba1 hpea0 hpeq hsca3 hsf hwr
            · exact loss_exception_leaf61 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP hcf hchgLo hdl hepa0 hg1ca5 hg1ca7 hh hloss hmp ho hpba3 hpea0 hpeq hsca3 hsf hwr
            · exact loss_exception_leaf62 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP hcf hchgLo hdl hepa0 hg1ca5 hg1ca7 hh hloss hmp ho hpba5 hpea0 hpeq hsca3 hsf hwr
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_exception_leaf63 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP hSeq hVeq hcf hchg hcra0 hdeq hepa1 hg1ca1 hloss ho hpea0 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_exception_leaf64 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca0 hg1ca1 hloss hmp ho hpba1 hpea0 hpeq hsca3 hsf hwr
              · exact loss_exception_leaf65 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg hg1ca0 hg1ca1 hh hmp ho hpba3 hsca2 hsf hwr
              · exact loss_exception_leaf43 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca0 hg1ca1 hh hm hmp ho hpba5 hsf hwr
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_exception_leaf66 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa1 hg1ca1 hmp ho hpba1 hpea0 hsca2 hsf hwr hyd
              · exact loss_exception_leaf67 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca0 hg1ca1 hh hm hmp ho hpba3 hsf hwr
              · exact loss_exception_leaf68 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa1 hg1ca1 hh hm hmp ho hpba5 hsf hwr hyd
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_exception_leaf69 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP hSeq hVeq hcf hchg hcra0 hdeq hepa1 hg1ca4 hloss ho hpea0 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_exception_leaf70 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hdl hepa1 hg1ca2 hg1ca4 hloss hmp ho hpba1 hpea0 hpeq hsca3 hsf hwr hyd
              · exact loss_exception_leaf71 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hcra3 hdl hepa1 hg1ca2 hg1ca3 hg1ca4 hh hmp ho hpba3 hsca2 hsf hwr hyd
              · exact loss_exception_leaf72 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hcra3 hdl hepa1 hg1ca2 hg1ca3 hg1ca4 hh hmp ho hpba5 hsca2 hsf hwr hyd
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_exception_leaf73 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa1 hg1ca4 hm hmcap hmp ho hpba1 hsf hwr hyd
              · exact loss_exception_leaf74 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hcf hchg hcra4 hcra5 hdeq hepa1 hg1ca2 hg1ca3 hg1ca4 hh hmp ho hpba3 hratio hrga1 hsca2 hsf hwr hyd
              · exact loss_exception_leaf75 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra4 hcra5 hdl hepa1 hg1ca2 hg1ca3 hg1ca4 hh hmp ho hpba5 hsca2 hsf hwr hyd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact loss_exception_leaf76 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchgLo hdl hepa1 hg1_0 hg1ca5 hg1ca7 hloss hmp ho hpba1 hpea0 hpeq hsca3 hsf hwr
            · exact loss_exception_leaf77 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP hcf hchgLo hdl hepa1 hg1ca5 hg1ca7 hh hloss hmp ho hpba3 hpea0 hpeq hsca3 hsf hwr
            · exact loss_exception_leaf78 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP hcf hchgLo hdl hepa1 hg1ca5 hg1ca7 hh hloss hmp ho hpba5 hpea0 hpeq hsca3 hsf hwr
    · rcases hsc with ⟨hsca0, hsca1⟩ | ⟨hsca2, hsca3⟩
      · rcases hep with hepa0 | hepa1
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · exact loss_exception_leaf30 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca1 hloss hm ho hpeq hsca1 hsf
          · exact loss_exception_leaf31 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca4 hloss hm ho hpeq hsca1 hsf
          · exact loss_exception_leaf32 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca7 hloss hm ho hpeq hsca1 hsf
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · exact loss_exception_leaf46 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca1 hloss hm ho hpeq hsca1 hsf
          · exact loss_exception_leaf47 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca4 hloss hm ho hpeq hsca1 hsf
          · exact loss_exception_leaf79 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca7 hloss hm ho hpeq hsca1 hsf
      · rcases hep with hepa0 | hepa1
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact loss_exception_leaf34 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hcf hchg hdl hepa0 hg hg1ca0 hg1ca1 hmp ho hpba1 hpea2 hsca2 hsf hwr
            · exact loss_exception_leaf80 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hcf hchg hdl hepa0 hg1ca0 hg1ca1 hh hmp hpba2 hpba3 hpea2 hsca2 hsf hwr
            · exact loss_exception_leaf81 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hcf hchg hdl hepa0 hg1ca0 hg1ca1 hh hmp hpba4 hpba5 hpea2 hsca2 hsf hwr
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_exception_leaf82 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq ha hcf hchg hcra0 hdeq hg1ca2 hg1ca3 hg1ca4 hloss hmp hpba1 hpea2 hpeq hratio hrga1 hsca3 hsf hwr
              · exact loss_exception_leaf83 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq ha hcf hchg hcra0 hdeq hepa0 hg1ca2 hg1ca3 hg1ca4 hh hloss hmp hpba3 hpea2 hpeq hratio hrga1 hsca3 hsf hwr
              · exact loss_exception_leaf84 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq ha hcf hchg hcra0 hdeq hepa0 hg1ca2 hg1ca3 hg1ca4 hh hloss hmp hpba5 hpea2 hpeq hratio hrga1 hsca3 hsf hwr
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_exception_leaf85 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hcra3 hdl hepa0 hg1ca2 hg1ca3 hg1ca4 hloss hmp ho hpba1 hpeq hsca3 hsf hwr hyd
              · exact loss_exception_leaf86 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hcra3 hdl hepa0 hg1ca2 hg1ca3 hg1ca4 hh hmp ho hpba3 hsca2 hsf hwr hyd
              · exact loss_exception_leaf87 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hcf hchg hcra2 hepa0 hg1ca2 hg1ca4 hh hm hmp ho hpba5 hpea2 hres hsca2 hsf hwr hyd
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_exception_leaf88 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra4 hcra5 hdl hepa0 hg1ca2 hg1ca3 hg1ca4 hloss hmp ho hpba1 hpeq hsca3 hsf hwr hyd
              · exact loss_exception_leaf89 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra4 hcra5 hdl hepa0 hg1ca2 hg1ca4 hh hloss hmp ho hpba2 hpba3 hpeq hsca3 hsf hwr hyd
              · exact loss_exception_leaf90 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra4 hcra5 hdl hepa0 hg1ca2 hg1ca3 hg1ca4 hh hmp ho hpba5 hsca2 hsf hwr hyd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact loss_exception_leaf91 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hcf hchgLo hdl hepa0 hg1ca5 hg1ca7 hloss hmcap hmp hpba1 hpea2 hpeq hsca3 hsf hwr
            · exact loss_exception_leaf92 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP ha hcf hchgLo hdl hepa0 hg1ca5 hg1ca7 hh hloss hmp ho hpba3 hpea2 hpeq hsca3 hsf hwr
            · exact loss_exception_leaf93 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP ha hcf hchgLo hdl hepa0 hg1ca5 hg1ca7 hh hloss hmp ho hpba5 hpea2 hpeq hsca3 hsf hwr
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact loss_exception_leaf94 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg hg1ca0 hg1ca1 hloss hmp ho hpba1 hpeq hsca3 hsf hwr
            · exact loss_exception_leaf95 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP ha hcf hchg hdl hepa1 hg1ca0 hg1ca1 hh hloss hmp ho hpba3 hpea2 hpeq hsca3 hsf hwr
            · exact loss_exception_leaf96 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca0 hg1ca1 hh hmp ho hpba4 hpba5 hsca2 hsf hwr
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_exception_leaf97 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hcf hchg hcra0 hdeq hepa1 hg1ca2 hg1ca4 hloss hmcap hmp hpba1 hpeq hratio hrga1 hsca3 hsf hwr hzd
              · exact loss_exception_leaf98 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq hcf hchg hcra0 hdeq hdl hepa1 hg1ca2 hg1ca4 hh hloss hmcap hmp hpba3 hpeq hratio hrga1 hsca3 hsf hwr hzd
              · exact loss_exception_leaf99 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq hcf hchg hcra0 hdeq hepa1 hg hg1ca2 hg1ca4 hh hloss hmp ho hpba4 hpba5 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_exception_leaf100 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hcra3 hdl hepa1 hg1ca2 hg1ca3 hg1ca4 hloss hmp ho hpba1 hpeq hsca3 hsf hwr hyd
              · exact loss_exception_leaf101 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hcra3 hdl hepa1 hg1ca2 hg1ca3 hg1ca4 hh hloss hmp ho hpba3 hpeq hsca3 hsf hwr hyd
              · exact loss_exception_leaf102 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hcra3 hdl hepa1 hg1ca2 hg1ca3 hg1ca4 hh hloss hmp ho hpba5 hpeq hsca3 hsf hwr hyd
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_exception_leaf103 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra4 hcra5 hdl hepa1 hg1ca2 hg1ca3 hg1ca4 hmp ho hpba1 hsca2 hsf hwr hyd
              · exact loss_exception_leaf104 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hcra4 hcra5 hdl hepa1 hg1ca3 hg1ca4 hh hloss hmp ho hpba3 hpeq hsca3 hsf hwr hyd
              · exact loss_exception_leaf105 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa1 hg1ca4 hh hm hmp ho hpba5 hsf hwr hyd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact loss_exception_leaf106 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hcf hchgLo hdl hepa1 hg1_0 hg1ca5 hg1ca7 hloss hmcap hmp hpba1 hpea2 hpeq hsca3 hsf hwr
            · exact loss_exception_leaf107 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP ha hcf hchgLo hdl hepa1 hg1ca5 hg1ca7 hh hloss hmp ho hpba3 hpea2 hpeq hsca3 hsf hwr
            · exact loss_exception_leaf108 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP ha hcf hchgLo hdl hepa1 hg1ca5 hg1ca7 hh hloss hmp ho hpba5 hpea2 hpeq hsca3 hsf hwr

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
