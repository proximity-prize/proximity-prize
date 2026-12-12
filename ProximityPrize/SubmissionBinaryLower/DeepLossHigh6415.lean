import ProximityPrize.SubmissionBinaryLower.DeepLossHigh6415A
import ProximityPrize.SubmissionBinaryLower.DeepLossHigh6415B
import ProximityPrize.SubmissionBinaryLower.DeepLossHigh6415C
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem signed_loss_6415_high
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 0) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
          · exact loss_high_leaf0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca1 hloss hm ho hpeq hsca1 hsf
          · exact loss_high_leaf1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca4 hloss hm ho hpeq hsca1 hsf
          · exact loss_high_leaf2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca7 hloss hm ho hpeq hsca1 hsf
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · exact loss_high_leaf3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca1 hloss hm ho hpeq hsca1 hsf
          · exact loss_high_leaf4 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca4 hloss hm ho hpeq hsca1 hsf
          · exact loss_high_leaf5 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca7 hloss hm ho hpeq hsca1 hsf
      · rcases hep with hepa0 | hepa1
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · exact loss_high_leaf6 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP ha hcf hchg hdl hepa0 hg1ca0 hg1ca1 hloss ho hpea0 hpea1 hpeq hsca3 hsf
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_high_leaf7 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra0 hdl hepa0 hg1ca4 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
            · exact loss_high_leaf8 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hchg hcra2 hdl hepa0 hg1ca2 hg1ca4 hm ho hpea1 hsf hyd
            · exact loss_high_leaf9 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hchg hcra4 hcra5 hdl hepa0 hg1ca2 hg1ca4 hm ho hpea1 hsf hyd
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_high_leaf10 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra0 hdl hepa0 hg hg1ca7 hloss ho hpea0 hpeq hsca3 hsf hwr hzd
            · exact loss_high_leaf11 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP ha hcf hchgLo hdl hepa0 hg1ca5 hg1ca7 hloss ho hpea0 hpea1 hpeq hsca3 hsf
            · exact loss_high_leaf12 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hchgLo hcra4 hcra5 hdl hepa0 hg1ca5 hg1ca7 hm ho hpea1 hsf hyd
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · exact loss_high_leaf13 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP ha hcf hchg hdl hepa1 hg1ca0 hg1ca1 hloss ho hpea0 hpea1 hpeq hsca3 hsf
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_high_leaf14 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra0 hdl hepa1 hg1ca4 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
            · exact loss_high_leaf15 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hchg hcra2 hdl hepa1 hg1ca2 hg1ca4 hloss ho hpea0 hpea1 hpeq hsca3 hsf hyd
            · exact loss_high_leaf16 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hchg hcra4 hcra5 hdl hepa1 hg1ca2 hg1ca4 hloss ho hpea0 hpea1 hpeq hsca3 hsf hyd
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_high_leaf17 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra0 hdl hepa1 hg1ca7 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
            · exact loss_high_leaf18 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hchg hcra2 hdl hepa1 hg1_0 hg1ca7 ho hpea0 hpea1 hsca2 hsf hyd
            · exact loss_high_leaf19 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hchg hcra4 hcra5 hdl hepa1 hg1_0 hg1ca7 ho hpea0 hpea1 hsca2 hsf hyd
    · rcases hsc with ⟨hsca0, hsca1⟩ | ⟨hsca2, hsca3⟩
      · rcases hep with hepa0 | hepa1
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_high_leaf0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca1 hloss hm ho hpeq hsca1 hsf
            · exact loss_high_leaf20 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra2 hdl hepa0 hg1_0 hg1ca1 hloss hm ho hpeq hsca1 hsf hyd
            · exact loss_high_leaf21 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra5 hdl hepa0 hg1ca1 hloss hm hmcap hpeq hsca1 hsf hwr hzd
          · exact loss_high_leaf1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca4 hloss hm ho hpeq hsca1 hsf
          · exact loss_high_leaf2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca7 hloss hm ho hpeq hsca1 hsf
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · exact loss_high_leaf22 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP ha hcf hchg hdl hepa1 hg1ca0 hg1ca1 hmcap ho hpea2 hsca0 hsf
          · exact loss_high_leaf4 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca4 hloss hm ho hpeq hsca1 hsf
          · exact loss_high_leaf5 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca7 hloss hm ho hpeq hsca1 hsf
      · rcases hep with hepa0 | hepa1
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_high_leaf23 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca0 hg1ca1 hmcap hmp ho hpba1 hsca2 hsf hwr
              · exact loss_high_leaf24 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP ha hcf hchg hdl hepa0 hg1ca0 hg1ca1 hh hmcap hmp ho hpba3 hpea2 hsf hwr
              · exact loss_high_leaf25 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP ha hcf hchg hcra0 hdl hepa0 hg1ca0 hg1ca1 hmcap ho hpea2 hsf hwr hzd
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_high_leaf26 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP ha hcf hchg hdl hepa0 hg1ca0 hg1ca1 hmcap hmp ho hpba1 hpea2 hsf hwr
              · exact loss_high_leaf27 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca0 hg1ca1 hh hmcap hmp ho hpba3 hsca2 hsf hwr
              · exact loss_high_leaf28 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca0 hg1ca1 hh hm hmp ho hpba5 hsf hwr
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_high_leaf29 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca0 hg1ca1 hm hmcap hmp ho hpba1 hsf hwr
              · exact loss_high_leaf27 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca0 hg1ca1 hh hmcap hmp ho hpba3 hsca2 hsf hwr
              · exact loss_high_leaf28 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca0 hg1ca1 hh hm hmp ho hpba5 hsf hwr
          · exact loss_high_leaf30 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az ha hepa0 hg1ca4 hpea2 hsf hwr
          · exact loss_high_leaf31 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az ha hepa0 hg1ca7 hpea2 hsf hwr
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · exact loss_high_leaf32 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az ha hepa1 hg1ca1 hpea2 hsf hwr
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_high_leaf33 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq ha hchg hcra0 hdeq hdl hepa1 hg1ca2 hg1ca4 hloss hpea2 hpeq hratio hrga0 hsca3 hsf hwr hzd
            · exact loss_high_leaf34 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq ha hchg hcra2 hdeq hdl hepa1 hg1ca2 hg1ca4 hmcap ho hpea2 hratio hrga0 hsf hyd hzd
            · exact loss_high_leaf35 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq ha hchg hcra4 hcra5 hdeq hdl hepa1 hg1ca2 hg1ca4 hmcap ho hpea2 hratio hrga0 hsf hyd hzd
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_high_leaf36 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq ha hchgLo hcra0 hdeq hg1ca5 hg1ca7 hpea2 hratio hres hrga0 hsca2 hsf hwr hzd
            · exact loss_high_leaf37 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq ha hchg hcra2 hdeq hdl hepa1 hg1_0 hg1ca5 hg1ca7 hmcap ho hpea2 hratio hrga0 hsf hyd hzd
            · exact loss_high_leaf38 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq hchgLo hcra4 hcra5 hdeq hdl hepa1 hg1_0 hg1ca5 hg1ca7 hm ho hratio hrga0 hsf hyd hzd
  · rcases hpe with ⟨hpea0, hpea1⟩ | hpea2
    · rcases hsc with ⟨hsca0, hsca1⟩ | ⟨hsca2, hsca3⟩
      · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
        · exact loss_high_leaf39 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hSeq ha hcf hchg hg1ca1 hloss ho hpeq hres hsca1 hsf
        · exact loss_high_leaf40 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hSeq ha hcf hchg hg1ca4 hloss ho hpeq hres hsca1 hsf
        · exact loss_high_leaf41 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hSeq ha hcf hchg hg1ca7 hloss ho hpeq hres hsca1 hsf
      · rcases hep with hepa0 | hepa1
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · exact loss_high_leaf6 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP ha hcf hchg hdl hepa0 hg1ca0 hg1ca1 hloss ho hpea0 hpea1 hpeq hsca3 hsf
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_high_leaf42 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hchg hcra0 hdeq hepa0 hg1ca4 hloss hmcap hpea0 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · exact loss_high_leaf43 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hchg hcra2 hdl hepa0 hg1ca2 hg1ca4 hloss ho hpea0 hpea1 hpeq hsca3 hsf hyd
            · exact loss_high_leaf44 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hchg hcra4 hcra5 hdl hepa0 hg1ca2 hg1ca4 hloss ho hpea0 hpea1 hpeq hsca3 hsf hyd
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_high_leaf45 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hchgLo hcra0 hdeq hepa0 hg hg1ca5 hg1ca7 hloss ho hpea0 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · exact loss_high_leaf46 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hchgLo hcra2 hcra3 hdl hepa0 hg1ca5 hg1ca6 hg1ca7 ho hpea1 hsca2 hsf hwr hyd
            · exact loss_high_leaf47 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hchg hcra4 hcra5 hdl hepa0 hg1_0 hg1ca7 hm ho hpea1 hsf hyd
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · exact loss_high_leaf13 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP ha hcf hchg hdl hepa1 hg1ca0 hg1ca1 hloss ho hpea0 hpea1 hpeq hsca3 hsf
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_high_leaf14 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra0 hdl hepa1 hg1ca4 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
            · exact loss_high_leaf15 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hchg hcra2 hdl hepa1 hg1ca2 hg1ca4 hloss ho hpea0 hpea1 hpeq hsca3 hsf hyd
            · exact loss_high_leaf48 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra5 hdl hepa1 hg1ca4 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_high_leaf17 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra0 hdl hepa1 hg1ca7 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
            · exact loss_high_leaf49 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hchg hcra2 hdl hepa1 hg1_0 hg1ca7 hloss ho hpea0 hpea1 hpeq hsca3 hsf hyd
            · exact loss_high_leaf50 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hchg hcra4 hcra5 hdl hepa1 hg1_0 hg1ca7 hloss ho hpea0 hpea1 hpeq hsca3 hsf hyd
    · rcases hsc with ⟨hsca0, hsca1⟩ | ⟨hsca2, hsca3⟩
      · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
        · exact loss_high_leaf39 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hSeq ha hcf hchg hg1ca1 hloss ho hpeq hres hsca1 hsf
        · exact loss_high_leaf40 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hSeq ha hcf hchg hg1ca4 hloss ho hpeq hres hsca1 hsf
        · exact loss_high_leaf41 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hSeq ha hcf hchg hg1ca7 hloss ho hpeq hres hsca1 hsf
      · rcases hep with hepa0 | hepa1
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact loss_high_leaf26 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP ha hcf hchg hdl hepa0 hg1ca0 hg1ca1 hmcap hmp ho hpba1 hpea2 hsf hwr
            · exact loss_high_leaf24 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP ha hcf hchg hdl hepa0 hg1ca0 hg1ca1 hh hmcap hmp ho hpba3 hpea2 hsf hwr
            · exact loss_high_leaf51 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP ha hcf hchg hdl hepa0 hg1ca0 hg1ca1 hh hmcap hmp ho hpba5 hpea2 hsf hwr
          · exact loss_high_leaf30 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az ha hepa0 hg1ca4 hpea2 hsf hwr
          · exact loss_high_leaf31 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az ha hepa0 hg1ca7 hpea2 hsf hwr
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · exact loss_high_leaf32 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az ha hepa1 hg1ca1 hpea2 hsf hwr
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_high_leaf52 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq ha hcf hchg hcra0 hdeq hg1ca2 hg1ca3 hg1ca4 hloss hmp hpba1 hpea2 hpeq hratio hrga1 hsca3 hsf hwr
              · exact loss_high_leaf53 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq ha hchg hcra0 hdeq hg1ca2 hg1ca4 hloss hmcap hpea2 hpeq hratio hrga1 hsca3 hsf hwr hzd
              · exact loss_high_leaf53 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq ha hchg hcra0 hdeq hg1ca2 hg1ca4 hloss hmcap hpea2 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_high_leaf54 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hcf hchg hcra2 hdl hepa1 hg1ca2 hg1ca4 hmcap hmp ho hpba1 hpea2 hsf hwr hyd
              · exact loss_high_leaf55 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hcf hchg hcra2 hdl hepa1 hg1ca2 hg1ca4 hh hmp ho hpba2 hpba3 hpea2 hsf hwr hyd
              · exact loss_high_leaf56 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hcf hchg hcra2 hdl hepa1 hg1ca2 hg1ca4 hh hmp ho hpba4 hpba5 hpea2 hsf hwr hyd
            · exact loss_high_leaf57 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hchg hcra4 hcra5 hdl hepa1 hg1ca2 hg1ca4 hmcap ho hpea2 hsf hwr hyd hzd
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_high_leaf58 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hcf hchgLo hcra0 hg1ca5 hg1ca7 hloss hmcap hmp hpba1 hpea2 hpeq hres hsca3 hsf hwr hzd
              · exact loss_high_leaf59 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hchgLo hcra0 hdl hepa1 hg1ca5 hg1ca7 hh hloss hpba2 hpea2 hpeq hsca3 hsf hwr hzd
              · exact loss_high_leaf60 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchgLo hcra0 hdl hepa1 hg1_0 hg1ca5 hg1ca7 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_high_leaf61 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hcf hchgLo hcra2 hdl hepa1 hg hg1ca5 hg1ca7 hmp ho hpba1 hpea2 hsf hwr hyd
              · exact loss_high_leaf62 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hcf hchgLo hcra2 hdl hepa1 hg1ca5 hg1ca7 hh hmp ho hpba2 hpba3 hpea2 hsf hwr hyd
              · exact loss_high_leaf63 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hcf hchgLo hcra2 hdl hepa1 hg1ca5 hg1ca7 hh hmp ho hpba4 hpba5 hpea2 hsf hwr hyd
            · exact loss_high_leaf64 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH ha hchgLo hcra4 hcra5 hdl hepa1 hg1ca5 hg1ca7 hmcap ho hpea2 hsf hwr hyd hzd

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
