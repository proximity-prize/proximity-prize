import ProximityPrize.SubmissionBinaryLower.SmallTransportExterior6415A
import ProximityPrize.SubmissionBinaryLower.SmallTransportExterior6415B
import ProximityPrize.SubmissionBinaryLower.SmallTransportExterior6415C
import ProximityPrize.SubmissionBinaryLower.SmallTransportExterior6415D
import ProximityPrize.SubmissionBinaryLower.SmallTransportExterior6415E
import ProximityPrize.SubmissionBinaryLower.SmallTransportExterior6415F
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem signed_small_6415_exterior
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
    (chg : ℤ) (hchg : 0 ≤ chg) (hchgLo : g1 - 8 ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 0 ∧ zz = 1) ∨ (g1 = 8 ∧ zd = 0 ∧ zz = 0) ∨ (16 ≤ g1 ∧ zd = 0 ∧ zz = 0)) :
    24*((loss-k)+sc) ≤ 40*x+5*chg+0 := by
  by_contra! bad
  rcases hpe with ⟨hpea0, hpea1⟩ | hpea2
  · rcases hsc with ⟨hsca0, hsca1⟩ | ⟨hsca2, hsca3⟩
    · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
      · exact small_exterior_leaf0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hg1ca1 hloss ho hpeq hsca1 hsf
      · rcases hep with hepa0 | hepa1
        · rcases hyy with hyya0 | hyya1
          · exact small_exterior_leaf1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hepa0 hff hg1ca2 hh hloss hm ho hpea1 hpeq hsca1 hyya0
          · exact small_exterior_leaf2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hepa0 hff hg1ca2 hh hloss hm ho hpea1 hpeq hsca1 hyya1
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_exterior_leaf3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hg1ca2 hloss hm hmp ho hpba1 hpeq hsca0 hsca1 hwr
          · exact small_exterior_leaf4 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hepa1 hg1ca2 hg1ca3 hh hloss hm hmp ho hpba3 hpeq hsf hwr
          · exact small_exterior_leaf5 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hg1ca3 hloss ho hpeq hsca1 hsf
      · exact small_exterior_leaf6 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hg1ca6 hloss ho hpeq hsca1 hsf
      · exact small_exterior_leaf7 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hg1ca9 hloss ho hpeq hsca1 hsf
    · rcases hep with hepa0 | hepa1
      · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
          · exact small_exterior_leaf8 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra0 hepa0 hg1ca1 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
          · exact small_exterior_leaf9 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra0 hepa0 hg1ca3 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
          · exact small_exterior_leaf10 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra0 hepa0 hg hg1ca6 hloss ho hpea0 hpeq hsca3 hsf hwr hzd
          · exact small_exterior_leaf11 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra0 hepa0 hg hg1ca9 hloss ho hpea0 hpeq hsca3 hsf hwr hzd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact small_exterior_leaf12 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hg hg1_0 hg1ca1 hloss hmp ho hpba1 hpeq hsf hyd
            · exact small_exterior_leaf13 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hg hg1_0 hg1ca3 hloss hmp ho hpba1 hpeq hsf hyd
            · exact small_exterior_leaf14 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hg hg1_0 hg1ca6 hloss hmp ho hpba1 hpeq hsf hyd
            · exact small_exterior_leaf15 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hg hg1_0 hg1ca9 hloss hmp ho hpba1 hpeq hsf hyd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact small_exterior_leaf16 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa0 hg hg1_0 hg1ca1 hh hloss hmp ho hpba3 hpeq hsca2 hsf hwr hyd
            · exact small_exterior_leaf17 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa0 hg hg1_0 hg1ca3 hh hloss hmp ho hpba3 hpeq hsca2 hsf hwr hyd
            · exact small_exterior_leaf18 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa0 hg1ca4 hg1ca6 hh hloss hmp ho hpba3 hpea0 hpeq hsca3 hsf hwr hyd
            · exact small_exterior_leaf19 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa0 hg1ca7 hg1ca9 hh hloss hmp ho hpba3 hpea0 hpeq hsca3 hsf hwr hyd
          · rcases hyy with hyya0 | hyya1
            · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
              · exact small_exterior_leaf20 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra2 hepa0 hff hg1_0 hg1ca1 hh hloss hm hpea1 hpeq hsf hyd hyya0
              · exact small_exterior_leaf21 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hepa0 hff hg1ca2 hg1ca3 hh hloss hpba4 hpea1 hpeq hsca2 hsca3 hsf hyya0
              · exact small_exterior_leaf22 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra2 hcra3 hepa0 hff hg1ca4 hg1ca5 hg1ca6 hh hloss ho hpea1 hpeq hsca2 hsf hwr hyd hyya0
              · exact small_exterior_leaf23 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchgLo hcra2 hepa0 hff hg1ca7 hg1ca9 hh hloss ho hpea0 hpea1 hpeq hsca3 hsf hyd hyya0
            · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
              · exact small_exterior_leaf24 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra2 hepa0 hff hg1_0 hg1ca1 hh hloss ho hpea0 hpea1 hpeq hsca3 hsf hyd hyya1
              · exact small_exterior_leaf25 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hepa0 hg1ca2 hg1ca3 hh hloss hmp ho hpba5 hpea0 hpeq hsca2 hsf hwr
              · exact small_exterior_leaf26 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra2 hepa0 hff hg1ca4 hg1ca6 hh hloss hm ho hpea1 hpeq hsf hyd hyya1
              · exact small_exterior_leaf27 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchgLo hcra2 hepa0 hff hg1ca7 hg1ca9 hh hloss ho hpea0 hpea1 hpeq hsca3 hsf hyd hyya1
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
          · exact small_exterior_leaf28 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra5 hepa0 hg hg1ca1 hloss ho hpea0 hpeq hsca3 hsf hwr hzd
          · exact small_exterior_leaf29 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra5 hepa0 hg1ca3 hloss hm hpea0 hpeq hsca3 hsf hwr hzd
          · exact small_exterior_leaf30 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra4 hcra5 hepa0 hg1ca4 hg1ca6 hloss ho hpea0 hpeq hsca3 hsf hwr hyd hzd
          · exact small_exterior_leaf31 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra4 hcra5 hepa0 hg1ca7 hg1ca9 hloss ho hpea0 hpeq hsca3 hsf hwr hyd hzd
      · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
          · exact small_exterior_leaf32 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra0 hepa1 hg1ca1 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
          · exact small_exterior_leaf33 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra0 hepa1 hg1ca3 hloss ho hpea0 hpeq hsca3 hsf hwr hzd
          · exact small_exterior_leaf34 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra0 hepa1 hg1ca6 hloss hmcap hpea0 hpeq hsca3 hsf hwr hzd
          · exact small_exterior_leaf35 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchgLo hcra0 hepa1 hg1ca7 hg1ca9 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact small_exterior_leaf36 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa1 hg1_0 hg1ca1 hloss hmp ho hpba1 hpea0 hpeq hsca2 hsf hwr hyd
            · exact small_exterior_leaf37 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa1 hg1_0 hg1ca3 hloss hmp ho hpba1 hpea0 hpeq hsca2 hsf hwr hyd
            · exact small_exterior_leaf38 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa1 hg1_0 hg1ca6 hloss hmp ho hpba1 hpea0 hpeq hsca2 hsf hwr hyd
            · exact small_exterior_leaf39 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa1 hg1_0 hg1ca9 hloss hmp ho hpba1 hpea0 hpeq hsca2 hsf hwr hyd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact small_exterior_leaf40 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa1 hg hg1_0 hg1ca1 hh hloss hmp ho hpba3 hpeq hsca2 hsf hwr hyd
            · exact small_exterior_leaf41 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hepa1 hg hg1ca2 hg1ca3 hh hloss hmp ho hpba3 hpeq hsca2 hsf hwr
            · exact small_exterior_leaf42 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa1 hg1ca4 hg1ca6 hh hloss hmp ho hpba3 hpea0 hpeq hsca3 hsf hwr hyd
            · exact small_exterior_leaf43 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra2 hepa1 hg1ca7 hg1ca9 hh hloss hmp ho hpba3 hpea0 hpeq hsca3 hsf hwr hyd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact small_exterior_leaf44 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa1 hg1_0 hg1ca1 hh hloss hmp ho hpba5 hpea0 hpeq hsca3 hsf hwr hyd
            · exact small_exterior_leaf45 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hepa1 hg1ca2 hg1ca3 hh hloss hmp ho hpba5 hpea0 hpeq hsca2 hsf hwr
            · exact small_exterior_leaf46 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa1 hg1ca4 hg1ca6 hh hloss hmp ho hpba5 hpea0 hpeq hsca3 hsf hwr hyd
            · exact small_exterior_leaf47 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa1 hg1ca7 hg1ca9 hh hloss hmp ho hpba5 hpea0 hpeq hsca3 hsf hwr hyd
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
          · exact small_exterior_leaf48 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra5 hepa1 hg1ca1 hloss ho hpea0 hpeq hsca3 hsf hwr hzd
          · exact small_exterior_leaf49 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra5 hepa1 hg1ca3 hloss ho hpea0 hpeq hsca3 hsf hwr hzd
          · exact small_exterior_leaf50 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra5 hepa1 hg1ca6 hloss ho hpea0 hpeq hsca3 hsf hwr hzd
          · exact small_exterior_leaf51 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra5 hepa1 hg1ca9 hloss ho hpea0 hpeq hsca3 hsf hwr hzd
  · rcases hsc with ⟨hsca0, hsca1⟩ | ⟨hsca2, hsca3⟩
    · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
      · exact small_exterior_leaf0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hg1ca1 hloss ho hpeq hsca1 hsf
      · exact small_exterior_leaf52 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hg1ca3 hloss ho hpeq hsca1 hsf hwp
      · exact small_exterior_leaf53 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hg1ca6 hloss ho hpeq hsca1 hsf hwp
      · exact small_exterior_leaf54 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hg1ca9 hloss ho hpeq hsca1 hsf hwp
    · rcases hep with hepa0 | hepa1
      · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact small_exterior_leaf55 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra0 hg hg1ca0 hg1ca1 hloss hmp ho hpba1 hpeq hsf hzd
            · exact small_exterior_leaf56 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hg hg1ca2 hg1ca3 hloss hmp ho hpba1 hpeq hsf
            · exact small_exterior_leaf57 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchgLo hcra0 hg1ca4 hg1ca5 hg1ca6 hloss hmp hpba1 hpea2 hpeq hsca3 hsf hwr
            · exact small_exterior_leaf58 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchgLo hcra0 hg1ca7 hg1ca8 hg1ca9 hloss hmp hpba1 hpea2 hpeq hsca3 hsf hwr
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact small_exterior_leaf59 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra0 hepa0 hg1ca0 hg1ca1 hh hloss hmcap hmp hpba3 hpeq hsca3 hsf hwr hzd
            · exact small_exterior_leaf60 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq ha hcf hchg hepa0 hg1ca2 hg1ca3 hh hloss hmp ho hpba3 hpea2 hpeq hsca3 hsf hwr
            · exact small_exterior_leaf61 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hcra0 hepa0 hg1ca4 hg1ca6 hh hloss hmp hpba3 hpea2 hpeq hsca3 hsf hwr hzd
            · exact small_exterior_leaf62 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchgLo hcra0 hepa0 hg1ca7 hg1ca9 hh hloss hmp hpba3 hpea2 hpeq hsca3 hsf hwr hzd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact small_exterior_leaf63 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra0 hepa0 hg1_0 hg1ca1 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
            · exact small_exterior_leaf64 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hchgLo hcra0 hepa0 hg1ca3 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
            · exact small_exterior_leaf65 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hchgLo hcra0 hepa0 hg1ca6 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
            · exact small_exterior_leaf66 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra0 hepa0 hg1ca9 hh hloss hm hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact small_exterior_leaf67 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra2 hg hg1ca0 hloss hmp ho hpba1 hpeq hyd
            · exact small_exterior_leaf68 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra2 hg hg1ca2 hloss hmp ho hpba1 hpeq hyd
            · exact small_exterior_leaf69 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hg hg1ca4 hg1ca6 hloss hmp ho hpba1 hpeq hsf hyd
            · exact small_exterior_leaf70 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hg hg1ca7 hg1ca9 hloss hmp ho hpba1 hpeq hsf hyd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact small_exterior_leaf71 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hcra2 hepa0 hg1_0 hg1ca1 hh hloss hmp ho hpba3 hpea2 hpeq hsca3 hsf hwr hyd
            · exact small_exterior_leaf72 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hepa0 hg1ca2 hg1ca3 hh hloss hmp hpba2 hpba3 hpea2 hpeq hsca2 hsf hwr
            · exact small_exterior_leaf73 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hcra3 hepa0 hg1ca4 hg1ca5 hg1ca6 hh hloss hmp ho hpba3 hpeq hsca3 hsf hwr hyd
            · exact small_exterior_leaf74 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchgLo hcra2 hepa0 hg1ca7 hg1ca9 hh hloss hmp ho hpba3 hpea2 hpeq hsca3 hsf hwr hyd
          · rcases hyy with hyya0 | hyya1
            · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
              · exact small_exterior_leaf75 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hcra2 hepa0 hff hg1_0 hg1ca1 hh hloss hmp hpba4 hpba5 hpea2 hpeq hsf hwr hyd hyya0
              · exact small_exterior_leaf76 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq ha hcf hchg hepa0 hff hg1ca2 hg1ca3 hh hloss hmp hpba4 hpba5 hpea2 hpeq hsf hwr hyya0
              · exact small_exterior_leaf77 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa0 hff hg1ca4 hg1ca6 hh hloss hmp ho hpba4 hpba5 hpea2 hpeq hsf hwr hyd hyya0
              · exact small_exterior_leaf78 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hcra2 hepa0 hff hg1ca7 hg1ca9 hh hloss hmcap hmp hpba5 hpea2 hpeq hsf hwr hyd hyya0
            · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
              · exact small_exterior_leaf79 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra2 hepa0 hff hg1ca0 hh hloss hmp ho hpba4 hpba5 hpea2 hpeq hwr hyd hyya1
              · exact small_exterior_leaf80 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra2 hepa0 hff hg1ca2 hh hloss hmp ho hpba4 hpba5 hpea2 hpeq hwr hyd hyya1
              · exact small_exterior_leaf81 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hcra2 hepa0 hff hg1ca4 hg1ca6 hh hloss hmp hpba4 hpba5 hpea2 hpeq hsf hwr hyd hyya1
              · exact small_exterior_leaf82 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa0 hff hg1ca7 hg1ca9 hh hloss hmp ho hpba4 hpba5 hpea2 hpeq hsf hwr hyd hyya1
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact small_exterior_leaf83 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra5 hg1ca0 hg1ca1 hloss hmcap hmp hpba1 hpeq hsca3 hsf hwr hzd
            · exact small_exterior_leaf56 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hg hg1ca2 hg1ca3 hloss hmp ho hpba1 hpeq hsf
            · exact small_exterior_leaf84 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra4 hcra5 hg1ca4 hg1ca5 hloss hmp ho hpba1 hpeq hyd
            · exact small_exterior_leaf85 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra4 hcra5 hg1ca7 hg1ca8 hloss hmp ho hpba1 hpeq hyd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact small_exterior_leaf86 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa0 hg hg1ca1 hh hloss hmp ho hpba3 hpeq hsca2 hsf hwr hyd hzd
            · exact small_exterior_leaf87 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hcra5 hepa0 hg hg1ca2 hh hloss hmp ho hpba3 hpea2 hpeq hsca2 hwr hzd
            · exact small_exterior_leaf88 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa0 hg hg1ca6 hh hloss hmp ho hpba3 hpeq hsca2 hsf hwr hyd hzd
            · exact small_exterior_leaf89 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa0 hg hg1ca9 hh hloss hmp ho hpba3 hpeq hsca2 hsf hwr hyd hzd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact small_exterior_leaf90 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa0 hg1ca1 hh hloss hmp ho hpba4 hpba5 hpeq hsca3 hsf hwr hyd hzd
            · exact small_exterior_leaf91 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa0 hg1ca3 hh hloss hmp ho hpba4 hpba5 hpeq hsca3 hsf hwr hyd hzd
            · exact small_exterior_leaf92 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa0 hg1ca6 hh hloss hmp ho hpba4 hpba5 hpeq hsca3 hsf hwr hyd hzd
            · exact small_exterior_leaf93 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa0 hg1ca9 hh hloss hmp ho hpba4 hpba5 hpeq hsca3 hsf hwr hyd hzd
      · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact small_exterior_leaf94 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hchgLo hcra0 hepa1 hg1ca1 hloss hmcap hmp hpba1 hpeq hsca3 hsf hwr hzd
            · exact small_exterior_leaf95 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hg1ca2 hloss hmcap hmp hpba1 hpea2 hpeq hsca2 hsca3 hwr
            · exact small_exterior_leaf96 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra0 hepa1 hg1ca4 hg1ca6 hloss hmcap hmp hpba1 hpeq hsca3 hsf hwr hzd
            · exact small_exterior_leaf97 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra0 hg1ca7 hg1ca9 hloss hmcap hmp hpba1 hpeq hsca3 hsf hwr hzd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact small_exterior_leaf98 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hchgLo hcra0 hepa1 hg1ca1 hh hloss hmcap hmp hpba3 hpeq hsca3 hsf hwr hzd
            · exact small_exterior_leaf99 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hepa1 hg1ca2 hg1ca3 hh hloss hmp hpba2 hpba3 hpea2 hpeq hsca2 hsf hwr
            · exact small_exterior_leaf100 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra0 hepa1 hg1ca4 hg1ca6 hh hloss hmp hpba2 hpba3 hpeq hsca3 hsf hwr hzd
            · exact small_exterior_leaf101 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra0 hepa1 hg1ca7 hg1ca9 hh hloss hmp hpba2 hpba3 hpeq hsca3 hsf hwr hzd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact small_exterior_leaf102 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra0 hepa1 hg1_0 hg1ca1 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
            · exact small_exterior_leaf103 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra0 hepa1 hg1_0 hg1ca3 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
            · exact small_exterior_leaf104 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra0 hepa1 hg1_0 hg1ca6 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
            · exact small_exterior_leaf105 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra0 hepa1 hg1_0 hg1ca9 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact small_exterior_leaf106 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hg hg1ca0 hg1ca1 hloss hmp ho hpba1 hpeq hsf hwp
            · exact small_exterior_leaf56 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hg hg1ca2 hg1ca3 hloss hmp ho hpba1 hpeq hsf
            · exact small_exterior_leaf107 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hcra3 hg1ca4 hg1ca5 hg1ca6 hloss hmp ho hpba1 hpeq hsf hyd
            · exact small_exterior_leaf108 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra2 hg hg1ca7 hg1ca9 hloss hmp ho hpba1 hpeq hsf hyd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact small_exterior_leaf109 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hepa1 hg hg1ca0 hg1ca1 hh hloss hmp ho hpba3 hpea2 hpeq hsca2 hsf hwr
            · exact small_exterior_leaf110 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hepa1 hg hg1ca2 hg1ca3 hh hloss hmp ho hpba3 hpea2 hpeq hsca2 hsf hwr
            · exact small_exterior_leaf111 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hcra2 hepa1 hg1ca4 hg1ca6 hh hloss hmp ho hpba3 hpea2 hpeq hsca3 hsf hwr hyd
            · exact small_exterior_leaf112 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hcra2 hepa1 hg1ca7 hg1ca9 hh hloss hmp ho hpba3 hpea2 hpeq hsca3 hsf hwr hyd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact small_exterior_leaf113 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa1 hg1_0 hg1ca1 hh hloss hmp ho hpba4 hpba5 hpeq hsca3 hsf hwr hyd
            · exact small_exterior_leaf114 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hepa1 hg1ca2 hg1ca3 hh hloss hmp ho hpba4 hpba5 hpeq hsca2 hsf hwp hwr
            · exact small_exterior_leaf115 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa1 hg1ca4 hg1ca6 hh hloss hm hmp ho hpba5 hpeq hsf hwr hyd
            · exact small_exterior_leaf116 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa1 hg1ca7 hg1ca9 hh hloss hm hmp ho hpba5 hpeq hsf hwr hyd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact small_exterior_leaf117 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hg hg1ca0 hg1ca1 hloss hmp ho hpba1 hpeq hsf
            · exact small_exterior_leaf56 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hg hg1ca2 hg1ca3 hloss hmp ho hpba1 hpeq hsf
            · exact small_exterior_leaf118 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hg1ca4 hg1ca5 hg1ca6 hloss hmp ho hpba1 hpeq hsf hyd
            · exact small_exterior_leaf119 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra4 hcra5 hg1ca7 hg1ca8 hg1ca9 hloss hmp ho hpba1 hpeq hsf hyd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact small_exterior_leaf120 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra4 hcra5 hepa1 hg1ca0 hh hloss hm hmp ho hpba3 hpeq hwr hyd
            · exact small_exterior_leaf121 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra4 hcra5 hepa1 hg1ca2 hh hloss hm hmp ho hpba3 hpeq hwr hyd
            · exact small_exterior_leaf122 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa1 hg1ca4 hg1ca6 hh hloss hm hmp ho hpba3 hpeq hsf hwr hyd
            · exact small_exterior_leaf123 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa1 hg1ca7 hg1ca9 hh hloss hm hmp ho hpba3 hpeq hsf hwr hyd
          · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3⟩ | ⟨hg1ca4, hg1ca5, hg1ca6⟩ | ⟨hg1ca7, hg1ca8, hg1ca9⟩
            · exact small_exterior_leaf124 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa1 hg1_0 hg1ca1 hh hloss hmcap hmp ho hpba5 hpeq hsca3 hsf hwr hyd
            · exact small_exterior_leaf125 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra5 hepa1 hg1ca2 hg1ca3 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
            · exact small_exterior_leaf126 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa1 hg1ca6 hh hloss hmcap hmp ho hpba5 hpeq hsca3 hsf hwr hyd hzd
            · exact small_exterior_leaf127 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa1 hg1ca9 hh hloss hmcap hmp ho hpba5 hpeq hsca3 hsf hwr hyd hzd

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
