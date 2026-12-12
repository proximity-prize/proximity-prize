import ProximityPrize.SubmissionBinaryLower.DeepLossExterior6415A
import ProximityPrize.SubmissionBinaryLower.DeepLossExterior6415B
import ProximityPrize.SubmissionBinaryLower.DeepLossExterior6415C
import ProximityPrize.SubmissionBinaryLower.DeepLossExterior6415D
import ProximityPrize.SubmissionBinaryLower.DeepLossExterior6415E
import ProximityPrize.SubmissionBinaryLower.DeepLossExterior6415F
import ProximityPrize.SubmissionBinaryLower.DeepLossExterior6415G
import ProximityPrize.SubmissionBinaryLower.DeepLossExterior6415H
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem signed_loss_6415_exterior
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 0 ∧ zz = 1) ∨ (g1 = H ∧ zd = 0 ∧ zz = 0) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 0)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    14*(g1-R) ≤ 3*k+42*x+6*chg+0 := by
  by_contra! bad
  rcases hrg with hrga0 | hrga1
  · rcases hpe with ⟨hpea0, hpea1⟩ | hpea2
    · rcases hsc with ⟨hsca0, hsca1⟩ | ⟨hsca2, hsca3⟩
      · rcases hep with hepa0 | hepa1
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
          · exact loss_exterior_leaf0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca1 hloss hm ho hpeq hsca1 hsf
          · exact loss_exterior_leaf1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca3 hloss hm ho hpeq hsca1 hsf
          · exact loss_exterior_leaf2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca6 hloss hm ho hpeq hsca1 hsf
          · exact loss_exterior_leaf3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca9 hloss hm ho hpeq hsca1 hsf
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
          · exact loss_exterior_leaf4 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca1 hloss hm ho hpeq hsca1 hsf
          · exact loss_exterior_leaf5 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca3 hloss hm ho hpeq hsca1 hsf
          · exact loss_exterior_leaf6 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca6 hloss hm ho hpeq hsca1 hsf
          · exact loss_exterior_leaf7 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca9 hloss hm ho hpeq hsca1 hsf
      · rcases hep with hepa0 | hepa1
        · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf8 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra0 hdl hepa0 hg hg1ca1 hloss ho hpea0 hpeq hsca3 hsf hwr hzd
            · exact loss_exterior_leaf9 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra0 hdl hepa0 hg1ca3 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
            · exact loss_exterior_leaf10 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra0 hdl hepa0 hg1ca6 hloss hmcap hpea0 hpeq hsca3 hsf hwr hzd
            · exact loss_exterior_leaf11 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hchgLo hcra0 hdl hepa0 hg1ca7 hg1ca9 hloss hmcap hpea0 hpeq hsca3 hsf hwr hzd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
              · exact loss_exterior_leaf12 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa0 hg1ca1 hm hmcap hmp ho hpba1 hsf hwr hyd
              · exact loss_exterior_leaf13 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg hg1ca2 hg1ca3 hm hmp ho hpba1 hsf
              · exact loss_exterior_leaf14 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hchg hcra2 hcra3 hdeq hdl hepa0 hg1ca4 hg1ca6 ho hratio hrga0 hsca2 hsf hwr hyd hzd
              · exact loss_exterior_leaf15 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hchg hcra2 hcra3 hdeq hdl hepa0 hg1ca7 hg1ca9 ho hratio hrga0 hsca2 hsf hwr hyd hzd
            · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
              · exact loss_exterior_leaf16 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa0 hg1ca1 hh hm hmp ho hpba3 hsf hwr hyd
              · exact loss_exterior_leaf17 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa0 hg1ca3 hh hm hmp ho hpba3 hsf hwr hyd
              · exact loss_exterior_leaf18 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchgLo hcra2 hdl hepa0 hg1ca4 hg1ca6 hh hm hmp ho hpba3 hsf hwr hyd
              · exact loss_exterior_leaf19 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa0 hg1ca9 hh hm hmp ho hpba3 hsf hwr hyd
            · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
              · exact loss_exterior_leaf20 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa0 hg1_0 hg1ca1 hh hloss hmp ho hpba5 hpea0 hpeq hsca3 hsf hwr hyd
              · rcases hyy with hyya0 | hyya1
                · exact loss_exterior_leaf21 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca2 hg1ca3 hh hmp ho hpba4 hpba5 hsca2 hsf hwr
                · exact loss_exterior_leaf21 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca2 hg1ca3 hh hmp ho hpba4 hpba5 hsca2 hsf hwr
              · exact loss_exterior_leaf22 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hcra3 hdl hepa0 hg1ca4 hg1ca5 hg1ca6 hh hmp ho hpba5 hsca2 hsf hwr hyd
              · exact loss_exterior_leaf23 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa0 hg1ca9 hh hmp ho hpba4 hpba5 hsca2 hsf hwr hyd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf24 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra5 hdl hepa0 hg hg1ca1 hloss ho hpea0 hpeq hsca3 hsf hwr hzd
            · exact loss_exterior_leaf25 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra5 hdl hepa0 hg1ca3 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
            · exact loss_exterior_leaf26 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hchg hcra4 hcra5 hdl hepa0 hg1ca4 hg1ca6 hloss ho hpea0 hpeq hsca3 hsf hwr hyd hzd
            · exact loss_exterior_leaf27 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq hchgLo hcra4 hcra5 hdeq hdl hepa0 hg hg1ca7 hg1ca9 ho hratio hrga0 hsca2 hsf hwr hyd hzd
        · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf28 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hcra0 hdl hepa1 hg1ca1 hloss ho hpea0 hpeq hsca3 hsf hwr hzd
            · exact loss_exterior_leaf29 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hcra0 hdl hepa1 hg1ca3 hloss ho hpea0 hpeq hsca3 hsf hwr hzd
            · exact loss_exterior_leaf30 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hcra0 hdl hepa1 hg1ca6 hloss ho hpea0 hpeq hsca3 hsf hwr hzd
            · exact loss_exterior_leaf31 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hcra0 hdl hepa1 hg1ca9 hloss ho hpea0 hpeq hsca3 hsf hwr hzd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
              · exact loss_exterior_leaf32 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg1ca1 hmp ho hpba1 hpea0 hsca2 hsf hwr hyd
              · exact loss_exterior_leaf33 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg1ca3 hmp ho hpba1 hpea0 hsca2 hsf hwr hyd
              · exact loss_exterior_leaf34 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg1ca6 hmp ho hpba1 hpea0 hsca2 hsf hwr hyd
              · exact loss_exterior_leaf35 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg1ca9 hmp ho hpba1 hpea0 hsca2 hsf hwr hyd
            · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
              · exact loss_exterior_leaf36 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg1ca1 hh hmp ho hpba3 hpea0 hsca2 hsf hwr hyd
              · exact loss_exterior_leaf37 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg1ca3 hh hmp ho hpba3 hpea0 hsca2 hsf hwr hyd
              · exact loss_exterior_leaf38 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hcra3 hdl hepa1 hg1ca4 hg1ca5 hg1ca6 hh hmp ho hpba3 hsca2 hsf hwr hyd
              · exact loss_exterior_leaf39 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hcra3 hdl hepa1 hg1ca7 hg1ca8 hg1ca9 hh hmp ho hpba3 hsca2 hsf hwr hyd
            · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
              · exact loss_exterior_leaf40 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg1ca1 hh hm hmp ho hpba5 hsf hwr hyd
              · exact loss_exterior_leaf41 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg1ca3 hh hmp ho hpba4 hpba5 hsca2 hsf hwr hyd
              · exact loss_exterior_leaf42 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hchg hcra2 hcra3 hdeq hdl hepa1 hg1ca4 hg1ca6 ho hratio hrga0 hsca2 hsf hwr hyd hzd
              · exact loss_exterior_leaf43 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hchgLo hcra2 hcra3 hdeq hdl hepa1 hg1ca7 hg1ca9 ho hratio hrga0 hsca2 hsf hwr hyd hzd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf44 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra5 hdl hepa1 hg1ca1 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
            · exact loss_exterior_leaf45 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra5 hdl hepa1 hg1ca3 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
            · exact loss_exterior_leaf46 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra5 hdl hepa1 hg1ca6 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
            · exact loss_exterior_leaf47 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hcra5 hdl hepa1 hg1ca9 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
    · rcases hsc with ⟨hsca0, hsca1⟩ | ⟨hsca2, hsca3⟩
      · rcases hep with hepa0 | hepa1
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
          · exact loss_exterior_leaf0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca1 hloss hm ho hpeq hsca1 hsf
          · exact loss_exterior_leaf1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca3 hloss hm ho hpeq hsca1 hsf
          · exact loss_exterior_leaf2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca6 hloss hm ho hpeq hsca1 hsf
          · exact loss_exterior_leaf3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca9 hloss hm ho hpeq hsca1 hsf
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact loss_exterior_leaf4 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca1 hloss hm ho hpeq hsca1 hsf
            · exact loss_exterior_leaf4 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca1 hloss hm ho hpeq hsca1 hsf
            · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
              · exact loss_exterior_leaf48 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hchg hdl hepa1 hg1ca1 hloss hm ho hpeq hsca1 hsf hwp
              · exact loss_exterior_leaf4 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca1 hloss hm ho hpeq hsca1 hsf
              · exact loss_exterior_leaf4 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca1 hloss hm ho hpeq hsca1 hsf
          · rcases hyy with hyya0 | hyya1
            · exact loss_exterior_leaf49 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP ha hcf hchg hdl hepa1 hff hg1ca3 hh hloss hm hpeq hsca1 hsf hyya0
            · exact loss_exterior_leaf50 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP ha hcf hchg hdl hepa1 hff hg1ca3 hh hloss hm hpeq hsca1 hsf hyya1
          · exact loss_exterior_leaf6 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca6 hloss hm ho hpeq hsca1 hsf
          · exact loss_exterior_leaf51 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP hcf hchgLo hdl hepa1 hg1ca7 hg1ca9 hloss hm ho hpeq hsca1 hsf
      · rcases hep with hepa0 | hepa1
        · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
              · exact loss_exterior_leaf52 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hdl hepa0 hg1ca0 hg1ca1 hloss hmcap hmp ho hpba1 hpeq hsca3 hsf hwp hwr
              · exact loss_exterior_leaf53 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hdl hepa0 hg1ca2 hg1ca3 hloss hmcap hmp ho hpba1 hpeq hsca3 hsf hwp hwr
              · exact loss_exterior_leaf54 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq ha hchg hcra0 hdeq hdl hepa0 hg1ca4 hg1ca6 hloss hpea2 hpeq hratio hrga0 hsca3 hsf hwr hzd
              · exact loss_exterior_leaf55 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hSeq hVeq ha hchgLo hcra0 hdeq hdl hepa0 hg hg1ca7 hg1ca9 hloss ho hpea2 hpeq hratio hrga0 hsca2 hsca3 hwr hzd
            · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
              · exact loss_exterior_leaf56 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hcf hchg hdl hepa0 hg1ca0 hg1ca1 hh hloss hmp hpba3 hpea2 hpeq hsca2 hsca3 hsf hwr
              · exact loss_exterior_leaf57 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hcf hchg hdl hepa0 hg1ca2 hg1ca3 hh hmp hpba2 hpba3 hpea2 hsca2 hsf hwr
              · exact loss_exterior_leaf54 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq ha hchg hcra0 hdeq hdl hepa0 hg1ca4 hg1ca6 hloss hpea2 hpeq hratio hrga0 hsca3 hsf hwr hzd
              · exact loss_exterior_leaf58 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hH hSeq hVeq ha hchgLo hcra0 hdeq hdl hepa0 hg1ca7 hg1ca9 hloss hpea2 hpeq hratio hrga0 hsca2 hsca3 hwr hzd
            · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
              · exact loss_exterior_leaf59 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra0 hdl hepa0 hg1ca0 hg1ca1 hh hm hmp hpba4 hpba5 hsf hwr hzd
              · exact loss_exterior_leaf60 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra0 hdl hepa0 hg1ca2 hg1ca3 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
              · exact loss_exterior_leaf61 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq ha hchg hcra0 hdeq hdl hepa0 hg1ca4 hg1ca6 hh hloss hpba4 hpea2 hpeq hratio hrga0 hsca3 hsf hwr hzd
              · exact loss_exterior_leaf62 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq ha hchg hdeq hdl hepa0 hg1ca7 hg1ca9 hh hloss hpba4 hpea2 hpeq hratio hrga0 hsca3 hsf hzd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
              · exact loss_exterior_leaf63 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa0 hg hg1ca1 hm hmp ho hpba1 hsf hyd
              · exact loss_exterior_leaf64 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa0 hg hg1ca3 hmp ho hpba1 hsca2 hsf hwr hyd
              · exact loss_exterior_leaf65 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa0 hg hg1ca6 hm hmp ho hpba1 hsf hyd
              · exact loss_exterior_leaf66 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa0 hg hg1ca9 hm hmp ho hpba1 hsf hyd
            · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
              · exact loss_exterior_leaf16 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa0 hg1ca1 hh hm hmp ho hpba3 hsf hwr hyd
              · exact loss_exterior_leaf17 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa0 hg1ca3 hh hm hmp ho hpba3 hsf hwr hyd
              · exact loss_exterior_leaf67 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa0 hg1ca6 hh hm hmp ho hpba3 hsf hwr hyd
              · exact loss_exterior_leaf19 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa0 hg1ca9 hh hm hmp ho hpba3 hsf hwr hyd
            · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
              · exact loss_exterior_leaf68 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa0 hg1_0 hg1ca1 hh hloss hmp ho hpba4 hpba5 hpeq hsca3 hsf hwr hyd
              · exact loss_exterior_leaf69 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa0 hg1ca3 hh hmp ho hpba4 hpba5 hsca2 hsf hwr hyd
              · exact loss_exterior_leaf14 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hchg hcra2 hcra3 hdeq hdl hepa0 hg1ca4 hg1ca6 ho hratio hrga0 hsca2 hsf hwr hyd hzd
              · exact loss_exterior_leaf70 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hcra3 hdl hepa0 hg1ca7 hg1ca8 hg1ca9 hh hmp ho hpba5 hsca2 hsf hwr hyd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
              · exact loss_exterior_leaf71 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hcf hchg hdl hepa0 hg hg1ca0 hg1ca1 hm hmp ho hpba1 hpea2 hsf hwr
              · exact loss_exterior_leaf13 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg hg1ca2 hg1ca3 hm hmp ho hpba1 hsf
              · exact loss_exterior_leaf72 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra4 hcra5 hdl hepa0 hg1ca4 hg1ca5 hg1ca6 hmp ho hpba1 hsca2 hsf hwr hyd
              · exact loss_exterior_leaf73 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hH hSeq hVeq ha hchgLo hcra4 hdeq hdl hepa0 hg1ca7 hg1ca9 ho hpea2 hratio hrga0 hsca2 hwr hyd hzd
            · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
              · exact loss_exterior_leaf74 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa0 hg1ca1 hh hm hmp ho hpba3 hsf hwr hyd
              · exact loss_exterior_leaf75 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa0 hg1ca3 hh hm hmp ho hpba3 hsf hwr hyd
              · exact loss_exterior_leaf76 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hchg hcra4 hcra5 hdeq hdl hepa0 hg1ca4 hg1ca6 ho hratio hrga0 hsca2 hsf hwr hyd hzd
              · exact loss_exterior_leaf77 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hchg hcra4 hcra5 hdeq hdl hepa0 hg1ca7 hg1ca9 ho hratio hrga0 hsca2 hsf hwr hyd hzd
            · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
              · exact loss_exterior_leaf78 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa0 hg1ca1 hh hloss hmp ho hpba4 hpba5 hpeq hsca3 hsf hwr hyd hzd
              · exact loss_exterior_leaf79 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra5 hdl hepa0 hg1ca2 hg1ca3 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
              · exact loss_exterior_leaf80 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa0 hg1ca6 hh hm hmp ho hpba5 hsf hwr hyd
              · exact loss_exterior_leaf81 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa0 hg1ca9 hh hm hmp ho hpba5 hsf hwr hyd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf82 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hdl hepa1 hg hg1ca0 hg1ca1 hm hmp ho hpba1 hsf hwp
            · exact loss_exterior_leaf83 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hcf hchg hdl hepa1 hg1ca2 hg1ca3 hmcap hmp hpba1 hpea2 hsca2 hsf hwr
            · exact loss_exterior_leaf84 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq ha hchg hdeq hdl hepa1 hg hg1ca4 hg1ca6 hloss hmcap ho hpea2 hpeq hratio hrga0 hsca3 hsf hwr hzd
            · exact loss_exterior_leaf85 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq ha hchg hdeq hdl hepa1 hg1ca7 hg1ca9 hloss hmcap hpea2 hpeq hratio hrga0 hsca3 hsf hzd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf86 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca0 hg1ca1 hh hloss hmcap hmp ho hpba3 hpeq hsca3 hsf hwr
            · exact loss_exterior_leaf87 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca2 hg1ca3 hh hmcap hmp ho hpba3 hsca2 hsf hwr
            · exact loss_exterior_leaf88 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq ha hchg hdeq hdl hepa1 hg1ca4 hg1ca6 hh hloss hpba2 hpea2 hpeq hratio hrga0 hsca3 hsf hzd
            · exact loss_exterior_leaf89 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq ha hchg hdeq hdl hepa1 hg1ca7 hg1ca9 hh hloss hpba2 hpea2 hpeq hratio hrga0 hsca3 hsf hzd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf90 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hcf hchg hdl hepa1 hg1ca0 hg1ca1 hh hloss hmp ho hpba5 hpea2 hpeq hsca3 hsf hwp hwr
            · exact loss_exterior_leaf91 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca2 hg1ca3 hh hmp ho hpba4 hpba5 hsca2 hsf hwr
            · exact loss_exterior_leaf84 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq ha hchg hdeq hdl hepa1 hg hg1ca4 hg1ca6 hloss hmcap ho hpea2 hpeq hratio hrga0 hsca3 hsf hwr hzd
            · exact loss_exterior_leaf85 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq ha hchg hdeq hdl hepa1 hg1ca7 hg1ca9 hloss hmcap hpea2 hpeq hratio hrga0 hsca3 hsf hzd
  · rcases hsc with ⟨hsca0, hsca1⟩ | ⟨hsca2, hsca3⟩
    · rcases hep with hepa0 | hepa1
      · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
        · exact loss_exterior_leaf0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca1 hloss hm ho hpeq hsca1 hsf
        · exact loss_exterior_leaf1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca3 hloss hm ho hpeq hsca1 hsf
        · exact loss_exterior_leaf2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca6 hloss hm ho hpeq hsca1 hsf
        · exact loss_exterior_leaf3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca9 hloss hm ho hpeq hsca1 hsf
      · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
        · exact loss_exterior_leaf4 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca1 hloss hm ho hpeq hsca1 hsf
        · exact loss_exterior_leaf5 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca3 hloss hm ho hpeq hsca1 hsf
        · exact loss_exterior_leaf92 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchgLo hdl hepa1 hg1ca4 hg1ca6 hloss hm ho hpeq hsca1 hsf
        · exact loss_exterior_leaf51 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP hcf hchgLo hdl hepa1 hg1ca7 hg1ca9 hloss hm ho hpeq hsca1 hsf
    · rcases hep with hepa0 | hepa1
      · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf93 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hcf hchgLo hcra0 hdeq hg1ca0 hg1ca1 hmcap hmp hpba1 hratio hrga1 hsca2 hsf hwr hzd
            · exact loss_exterior_leaf94 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hcf hchgLo hcra0 hdeq hg1ca2 hg1ca3 hmcap hmp hpba1 hratio hrga1 hsca2 hsf hwr hzd
            · exact loss_exterior_leaf95 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hcf hchg hcra0 hdeq hg1ca4 hg1ca6 hloss hmcap hmp hpba1 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · exact loss_exterior_leaf96 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchgLo hcra0 hdl hepa0 hg1ca7 hg1ca9 hloss hmcap hmp hpba1 hpeq hsca3 hsf hwr hzd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf97 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq hcf hchgLo hcra0 hdeq hdl hepa0 hg1ca1 hh hloss hmcap hmp hpba3 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · exact loss_exterior_leaf98 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP hSeq hVeq hcf hchg hcra0 hdeq hepa0 hg hg1ca2 hg1ca3 hh hm hmp ho hpba3 hratio hrga1 hsf hwr
            · exact loss_exterior_leaf99 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq hcf hchgLo hcra0 hdeq hdl hepa0 hg1ca6 hh hloss hmcap hmp hpba3 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · exact loss_exterior_leaf100 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq hcf hchgLo hcra0 hdeq hdl hepa0 hg1ca9 hh hloss hmcap hmp hpba3 hpeq hratio hrga1 hsca3 hsf hwr hzd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf101 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra0 hdl hepa0 hg1ca0 hg1ca1 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
            · exact loss_exterior_leaf60 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra0 hdl hepa0 hg1ca2 hg1ca3 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
            · exact loss_exterior_leaf102 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq hcf hchgLo hcra0 hdeq hdl hepa0 hg1ca6 hh hloss hmp hpba4 hpba5 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · exact loss_exterior_leaf103 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq hcf hchgLo hcra0 hdeq hdl hepa0 hg1ca9 hh hloss hmp hpba4 hpba5 hpeq hratio hrga1 hsca3 hsf hwr hzd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf63 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa0 hg hg1ca1 hm hmp ho hpba1 hsf hyd
            · exact loss_exterior_leaf13 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg hg1ca2 hg1ca3 hm hmp ho hpba1 hsf
            · exact loss_exterior_leaf65 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa0 hg hg1ca6 hm hmp ho hpba1 hsf hyd
            · exact loss_exterior_leaf66 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa0 hg hg1ca9 hm hmp ho hpba1 hsf hyd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf16 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa0 hg1ca1 hh hm hmp ho hpba3 hsf hwr hyd
            · exact loss_exterior_leaf104 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa0 hg1ca2 hg1ca3 hh hm hmp ho hpba3 hsf hwr
            · exact loss_exterior_leaf105 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hcra3 hdl hepa0 hg1ca4 hg1ca5 hg1ca6 hh hmp ho hpba3 hsca2 hsf hwr hyd
            · exact loss_exterior_leaf106 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hcra3 hdl hepa0 hg1ca7 hg1ca8 hg1ca9 hh hmp ho hpba3 hsca2 hsf hwr hyd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf107 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa0 hg1ca1 hh hmp ho hpba4 hpba5 hsca2 hsf hwr hyd
            · exact loss_exterior_leaf108 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hdl hepa0 hg1ca2 hg1ca3 hh hmp ho hpba4 hpba5 hsca2 hsf hwp hwr
            · exact loss_exterior_leaf22 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hcra3 hdl hepa0 hg1ca4 hg1ca5 hg1ca6 hh hmp ho hpba5 hsca2 hsf hwr hyd
            · exact loss_exterior_leaf70 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hcra3 hdl hepa0 hg1ca7 hg1ca8 hg1ca9 hh hmp ho hpba5 hsca2 hsf hwr hyd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf109 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP hSeq hVeq hcf hchg hcra5 hdeq hg hg1ca0 hg1ca1 hmp ho hpba1 hratio hrga1 hsf
            · exact loss_exterior_leaf110 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP hSeq hVeq hcf hchg hcra5 hdeq hg hg1ca2 hg1ca3 hmp ho hpba1 hratio hrga1 hsf
            · exact loss_exterior_leaf111 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hcf hchg hcra4 hcra5 hdeq hg1ca4 hg1ca5 hg1ca6 hmp ho hpba1 hratio hrga1 hsf hyd
            · exact loss_exterior_leaf112 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hP hSeq hVeq hcf hchgLo hcra4 hdeq hg1ca7 hg1ca8 hg1ca9 hmp ho hpba1 hratio hrga1 hsf hyd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf74 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa0 hg1ca1 hh hm hmp ho hpba3 hsf hwr hyd
            · exact loss_exterior_leaf75 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa0 hg1ca3 hh hm hmp ho hpba3 hsf hwr hyd
            · exact loss_exterior_leaf113 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa0 hg1ca6 hh hm hmp ho hpba3 hsf hwr hyd
            · exact loss_exterior_leaf114 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa0 hg1ca9 hh hm hmp ho hpba3 hsf hwr hyd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf115 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra5 hdl hepa0 hg1ca0 hg1ca1 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
            · exact loss_exterior_leaf116 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa0 hg1_0 hg1ca3 hh hloss hmp ho hpba4 hpba5 hpeq hsca3 hsf hwr hyd
            · exact loss_exterior_leaf117 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra4 hcra5 hdl hepa0 hg1ca4 hg1ca5 hg1ca6 hh hloss hmp ho hpba5 hpeq hsca3 hsf hwr hyd
            · exact loss_exterior_leaf81 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa0 hg1ca9 hh hm hmp ho hpba5 hsf hwr hyd
      · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf118 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hcf hchgLo hcra0 hdeq hg1ca0 hg1ca1 hloss hmcap hmp hpba1 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · exact loss_exterior_leaf119 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hcf hchgLo hcra0 hdeq hg1ca2 hg1ca3 hloss hmcap hmp hpba1 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · exact loss_exterior_leaf120 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hcf hchgLo hcra0 hdeq hg1ca4 hg1ca6 hloss hmcap hmp hpba1 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · exact loss_exterior_leaf121 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq hcf hchgLo hcra0 hdeq hdl hepa1 hg1ca9 hloss hmcap hmp hpba1 hpeq hratio hrga1 hsca3 hsf hwr hzd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf122 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq hcf hchgLo hcra0 hdeq hdl hepa1 hg1ca1 hh hloss hmp hpba2 hpba3 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · exact loss_exterior_leaf123 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq hcf hchgLo hcra0 hdeq hdl hepa1 hg1ca3 hh hloss hmp hpba2 hpba3 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · exact loss_exterior_leaf124 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq hcf hchgLo hcra0 hdeq hdl hepa1 hg1ca6 hh hloss hmp hpba2 hpba3 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · exact loss_exterior_leaf125 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchgLo hcra0 hdl hepa1 hg1ca7 hg1ca9 hh hloss hmp hpba2 hpba3 hpeq hsca3 hsf hwr hzd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf126 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hcf hchgLo hcra0 hdeq hepa1 hg1ca0 hg1ca1 hh hloss hmp hpba4 hpba5 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · exact loss_exterior_leaf127 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq hcf hchgLo hcra0 hdeq hdl hepa1 hg1ca3 hh hloss hmp hpba4 hpba5 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · exact loss_exterior_leaf128 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq hcf hchgLo hcra0 hdeq hdl hepa1 hg1ca6 hh hloss hmp hpba4 hpba5 hpeq hratio hrga1 hsca3 hsf hwr hzd
            · exact loss_exterior_leaf129 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hSeq hVeq hcf hchgLo hcra0 hdeq hdl hepa1 hg1ca9 hh hloss hmp hpba4 hpba5 hpeq hratio hrga1 hsca3 hsf hwr hzd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf130 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg hg1ca1 hm hmp ho hpba1 hsf hyd
            · exact loss_exterior_leaf131 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg1ca3 hm hmcap hmp ho hpba1 hsf hwr hyd
            · exact loss_exterior_leaf132 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra2 hcra3 hdl hepa1 hg1ca4 hg1ca5 hg1ca6 hm hmp ho hpba1 hsf hyd
            · exact loss_exterior_leaf133 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hcra3 hdl hepa1 hg1_0 hg1ca8 hg1ca9 hm hmp ho hpba1 hsf hyd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf134 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg1ca1 hh hmp ho hpba2 hpba3 hsca2 hsf hwr hyd
            · exact loss_exterior_leaf135 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg1ca3 hh hm hmp ho hpba3 hsf hwr hyd
            · exact loss_exterior_leaf136 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg1ca6 hh hm hmp ho hpba3 hsf hwr hyd
            · exact loss_exterior_leaf137 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg1ca9 hh hm hmp ho hpba3 hsf hwr hyd
          · rcases hpe with ⟨hpea0, hpea1⟩ | hpea2
            · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
              · exact loss_exterior_leaf138 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg1ca1 hh hmp ho hpba5 hpea0 hsca2 hsf hwr hyd
              · exact loss_exterior_leaf139 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg1ca3 hh hmp ho hpba5 hpea0 hsca2 hsf hwr hyd
              · exact loss_exterior_leaf140 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg1ca6 hh hmp ho hpba5 hpea0 hsca2 hsf hwr hyd
              · exact loss_exterior_leaf141 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg1ca9 hh hmp ho hpba5 hpea0 hsca2 hsf hwr hyd
            · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
              · exact loss_exterior_leaf142 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq ha hcf hchg hcra2 hdl hepa1 hg1ca1 hh hloss hmp ho hpba5 hpea2 hpeq hsca3 hsf hwr hyd
              · exact loss_exterior_leaf41 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg1ca3 hh hmp ho hpba4 hpba5 hsca2 hsf hwr hyd
              · exact loss_exterior_leaf143 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra2 hdl hepa1 hg1ca6 hh hm hmp ho hpba5 hsf hwr hyd
              · exact loss_exterior_leaf144 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchgLo hcra2 hcra3 hdl hepa1 hg1ca7 hg1ca8 hg1ca9 hh hmp ho hpba5 hsca2 hsf hwr hyd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf145 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra5 hdl hepa1 hg1ca0 hg1ca1 hm hmcap hmp hpba1 hsf hwr hzd
            · exact loss_exterior_leaf146 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg hg1ca2 hg1ca3 hm hmp ho hpba1 hsf
            · exact loss_exterior_leaf147 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchg hcra4 hcra5 hdl hepa1 hg1ca4 hg1ca5 hg1ca6 hm hmp ho hpba1 hsf hyd
            · exact loss_exterior_leaf148 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hcf hchgLo hcra4 hcra5 hdl hepa1 hg1ca7 hg1ca8 hg1ca9 hmp ho hpba1 hsca2 hsf hwr hyd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf149 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hP hcf hchg hdl hepa1 hg1ca0 hg1ca1 hh hm hmp ho hpba3 hsf hwr
            · exact loss_exterior_leaf150 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hcf hchg hcra4 hcra5 hdeq hepa1 hg hg1ca3 hh hloss hmp ho hpba2 hpba3 hpeq hratio hrga1 hsca3 hsf hwr hyd
            · exact loss_exterior_leaf151 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa1 hg1ca6 hh hm hmp ho hpba3 hsf hwr hyd
            · exact loss_exterior_leaf152 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hH hSeq hVeq hcf hchg hcra4 hcra5 hdeq hepa1 hg hg1ca9 hh hloss hmp ho hpba2 hpba3 hpeq hratio hrga1 hsca3 hsf hwr hyd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact loss_exterior_leaf153 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa1 hg1ca1 hh hm hmp ho hpba5 hsf hwr hyd
            · exact loss_exterior_leaf154 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa1 hg1ca3 hh hm hmp ho hpba5 hsf hwr hyd
            · exact loss_exterior_leaf155 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa1 hg1ca6 hh hm hmp ho hpba5 hsf hwr hyd
            · exact loss_exterior_leaf156 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az bad hDeq hcf hchg hcra4 hcra5 hdl hepa1 hg1ca9 hh hm hmp ho hpba5 hsf hwr hyd

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
