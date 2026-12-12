import ProximityPrize.SubmissionBinaryLower.SmallTransportException6415A
import ProximityPrize.SubmissionBinaryLower.SmallTransportException6415B
import ProximityPrize.SubmissionBinaryLower.SmallTransportException6415C
import ProximityPrize.SubmissionBinaryLower.SmallTransportException6415D
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem signed_small_6415_exception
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
    (hres : 0 ≤ a + zz + 4 * sc)
    (chg : ℤ) (hchg : 0 ≤ chg) (hchgLo : g1 - 8 ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 8 ∧ zd = 0 ∧ zz = 1) ∨ (16 ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    24*((loss-k)+sc) ≤ 40*x+5*chg+0 := by
  by_contra! bad
  rcases hpe with ⟨hpea0, hpea1⟩ | hpea2
  · rcases hsc with ⟨hsca0, hsca1⟩ | ⟨hsca2, hsca3⟩
    · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
      · exact small_exception_leaf0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hg1ca1 hloss ho hpeq hsca1 hsf
      · exact small_exception_leaf1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchgLo hg1ca2 hg1ca4 hloss ho hpeq hsca1 hsf
      · exact small_exception_leaf2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchgLo hg1ca5 hg1ca7 hloss ho hpeq hsca1 hsf
    · rcases hep with hepa0 | hepa1
      · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
        · rcases hyy with hyya0 | hyya1
          · exact small_exception_leaf3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hepa0 hff hg1ca0 hg1ca1 hh hloss hpea0 hpea1 hpeq hsca3 hsf hwp hyya0
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact small_exception_leaf4 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra0 hepa0 hg hg1ca1 hloss ho hpea0 hpeq hsca3 hsf hwr hzd
            · exact small_exception_leaf5 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra2 hepa0 hff hg1_0 hg1ca1 hh hloss ho hpea0 hpea1 hpeq hsca3 hsf hyd hyya1
            · exact small_exception_leaf6 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra4 hcra5 hepa0 hg1_0 hg1ca1 hloss ho hpea0 hpeq hsca3 hsf hwr hyd hzd
        · rcases hyy with hyya0 | hyya1
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact small_exception_leaf7 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra0 hepa0 hg1ca4 hloss ho hpea0 hpeq hsca3 hsf hwp hwr hzd
            · exact small_exception_leaf8 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra2 hepa0 hff hg1ca2 hg1ca4 hh hloss hpea0 hpea1 hpeq hsca3 hsf hyd hyya0
            · exact small_exception_leaf9 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra4 hcra5 hepa0 hff hg1ca2 hg1ca4 hh hloss hpea0 hpea1 hpeq hsca3 hsf hyd hyya0
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact small_exception_leaf10 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra0 hepa0 hg1ca4 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
            · exact small_exception_leaf11 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra2 hepa0 hff hg1ca2 hg1ca4 hh hloss ho hpea0 hpea1 hpeq hsca3 hsf hyd hyya1
            · exact small_exception_leaf12 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra4 hcra5 hepa0 hff hg1ca2 hg1ca4 hh hloss ho hpea0 hpea1 hpeq hsca2 hsf hyd hyya1
        · rcases hyy with hyya0 | hyya1
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact small_exception_leaf13 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchgLo hcra0 hepa0 hg1ca5 hg1ca7 hloss hmcap hpea0 hpeq hsca3 hsf hwr hzd
            · exact small_exception_leaf14 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra2 hepa0 hff hg1ca5 hg1ca7 hh hloss hpea0 hpea1 hpeq hsca3 hsf hyd hyya0
            · exact small_exception_leaf15 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchgLo hcra4 hcra5 hepa0 hff hg1ca5 hg1ca7 hh hloss hm hpea1 hpeq hsf hyd hyya0
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact small_exception_leaf16 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchgLo hcra0 hepa0 hff hg hg1ca5 hg1ca7 hh hloss hpea0 hpeq hsca3 hsf hwr hyya1 hzd
            · exact small_exception_leaf17 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchgLo hcra2 hcra3 hepa0 hff hg1ca5 hg1ca6 hg1ca7 hh hloss ho hpea1 hpeq hsca2 hsf hwr hyd hyya1
            · exact small_exception_leaf18 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchgLo hcra4 hcra5 hepa0 hff hg1ca5 hg1ca6 hg1ca7 hh hloss ho hpea1 hpeq hsca2 hsf hwr hyd hyya1
      · rcases hyy with hyya0 | hyya1
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact small_exception_leaf19 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra0 hepa1 hg1ca1 hloss ho hpea0 hpeq hsca3 hsf hwr hzd
            · exact small_exception_leaf20 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hepa1 hff hg1ca0 hg1ca1 hh hloss ho hpea0 hpea1 hpeq hsca3 hsf hyya0
            · exact small_exception_leaf21 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra5 hepa1 hg1ca1 hloss ho hpea0 hpeq hsca3 hsf hwr hzd
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact small_exception_leaf22 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra0 hepa1 hff hg hg1ca4 hh hloss hpea0 hpeq hsca3 hsf hwr hyya0 hzd
            · exact small_exception_leaf23 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra2 hepa1 hff hg1ca2 hg1ca4 hh hloss hpea0 hpea1 hpeq hsca3 hsf hyd hyya0
            · exact small_exception_leaf24 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra4 hcra5 hepa1 hff hg1ca2 hg1ca4 hh hloss hpea0 hpea1 hpeq hsca2 hsf hyd hyya0
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact small_exception_leaf25 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchgLo hcra0 hepa1 hff hg hg1ca5 hg1ca7 hh hloss hpea0 hpeq hsca3 hsf hwr hyya0 hzd
            · exact small_exception_leaf26 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra2 hepa1 hff hg1ca5 hg1ca7 hh hloss hpea0 hpea1 hpeq hsca2 hsf hyd hyya0
            · exact small_exception_leaf27 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra4 hcra5 hepa1 hff hg1ca5 hg1ca7 hh hloss hpea0 hpea1 hpeq hsca2 hsf hyd hyya0
        · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
          · exact small_exception_leaf28 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hepa1 hff hg1ca0 hg1ca1 hh hloss ho hpea0 hpea1 hpeq hsca3 hsf hyya1
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact small_exception_leaf29 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq ha hcf hchg hcra0 hepa1 hff hg1ca4 hh hloss hpea0 hpeq hsca3 hsf hwr hyya1 hzd
            · exact small_exception_leaf30 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra2 hcra3 hepa1 hff hg1ca2 hg1ca3 hg1ca4 hh hloss ho hpea1 hpeq hsca2 hsf hwr hyd hyya1
            · exact small_exception_leaf31 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra4 hcra5 hepa1 hff hg1ca2 hg1ca4 hh hloss hm hpea1 hpeq hsf hyd hyya1
          · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
            · exact small_exception_leaf32 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchgLo hcra0 hepa1 hg1ca5 hg1ca7 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
            · exact small_exception_leaf33 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchgLo hcra2 hepa1 hff hg1ca5 hg1ca7 hh hloss hm ho hpea1 hpeq hsf hyd hyya1
            · exact small_exception_leaf34 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchgLo hcra4 hcra5 hepa1 hff hg1ca5 hg1ca7 hh hloss hm ho hpea1 hpeq hsf hyd hyya1
  · rcases hsc with ⟨hsca0, hsca1⟩ | ⟨hsca2, hsca3⟩
    · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
      · exact small_exception_leaf0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hg1ca1 hloss ho hpeq hsca1 hsf
      · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
        · exact small_exception_leaf35 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra0 hg hg1ca4 hloss ho hpeq hsca1 hsf hzd
        · exact small_exception_leaf36 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hg1ca4 hloss ho hpeq hsca1 hsf
        · exact small_exception_leaf37 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchgLo hcra5 hg hg1ca2 hg1ca4 hloss ho hpeq hsca1 hsf hzd
      · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
        · exact small_exception_leaf38 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchgLo hcra0 hg1ca5 hg1ca7 hloss hm hpea2 hpeq hsca1 hsf hwr hzd
        · exact small_exception_leaf39 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchgLo hcra2 hg1ca5 hg1ca7 hloss ho hpeq hsca1 hsf hyd
        · exact small_exception_leaf40 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchgLo hcra5 hg1ca5 hg1ca7 hloss hm hpea2 hpeq hsca1 hsf hwr hzd
    · rcases hep with hepa0 | hepa1
      · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_exception_leaf41 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq ha hcf hchg hg hg1ca0 hloss hmp ho hpba1 hpea2 hpeq hsca3 hwr
          · exact small_exception_leaf42 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq ha hcf hchg hepa0 hg1ca0 hh hloss hmcap hmp ho hpba3 hpea2 hpeq hsca3 hwr
          · rcases hyy with hyya0 | hyya1
            · exact small_exception_leaf43 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq ha hcf hchg hepa0 hff hg1ca0 hh hloss hmp hpba4 hpba5 hpeq hsca3 hwp hwr hyya0
            · exact small_exception_leaf44 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hepa0 hg1ca0 hh hloss hm hmp ho hpba5 hpeq hwp hwr
        · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact small_exception_leaf45 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hg1ca2 hg1ca4 hloss hmcap hmp hpba1 hpea2 hpeq hsca3 hsf hwr
            · exact small_exception_leaf46 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hchgLo hcra0 hepa0 hg1ca4 hh hloss hmp hpba3 hpea2 hpeq hsca3 hsf hwr hzd
            · exact small_exception_leaf47 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra0 hepa0 hg1ca2 hg1ca4 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact small_exception_leaf48 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hcra3 hg1ca2 hg1ca3 hg1ca4 hloss hmp ho hpba1 hpeq hsf hyd
            · exact small_exception_leaf49 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa0 hg1ca2 hg1ca4 hh hloss hm hmp ho hpba3 hpeq hsf hwr hyd
            · exact small_exception_leaf50 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa0 hg1ca2 hg1ca4 hh hloss hm hmp ho hpba5 hpeq hsf hwr hyd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact small_exception_leaf51 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra4 hg1ca3 hg1ca4 hloss hmp ho hpba1 hpeq hsf hyd
            · exact small_exception_leaf52 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa0 hg1ca2 hg1ca4 hh hloss hm hmp ho hpba3 hpeq hsf hwr hyd
            · exact small_exception_leaf53 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa0 hg1ca2 hg1ca4 hh hloss hm hmp ho hpba5 hpeq hsf hwr hyd
        · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact small_exception_leaf54 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchgLo hcra0 hg1ca5 hg1ca6 hg1ca7 hloss hmp hpba1 hpea2 hpeq hsca3 hsf hwr
            · exact small_exception_leaf55 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchgLo hcra0 hepa0 hg1ca5 hg1ca7 hh hloss hmp hpba3 hpea2 hpeq hsca3 hsf hwr hzd
            · exact small_exception_leaf56 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hchgLo hcra0 hepa0 hg1ca7 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact small_exception_leaf57 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hg hg1ca5 hg1ca7 hloss hmp ho hpba1 hpeq hsf hyd
            · exact small_exception_leaf58 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa0 hg1ca5 hg1ca7 hh hloss hm hmp ho hpba3 hpeq hsf hwr hyd
            · exact small_exception_leaf59 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa0 hg1ca5 hg1ca7 hh hloss hm hmp ho hpba5 hpeq hsf hwr hyd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact small_exception_leaf60 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hcra4 hg1ca6 hg1ca7 hloss hm hmp ho hpba1 hpea2 hpeq hsf hwr hyd
            · exact small_exception_leaf61 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra4 hcra5 hepa0 hg1ca5 hg1ca6 hg1ca7 hh hloss hmp ho hpba3 hpeq hsca3 hsf hwr hyd
            · exact small_exception_leaf62 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra4 hcra5 hepa0 hg1ca5 hg1ca6 hg1ca7 hh hloss hmp ho hpba5 hpeq hsca3 hsf hwr hyd
      · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_exception_leaf63 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hg hg1ca0 hg1ca1 hloss hmp ho hpba1 hpea2 hpeq hsca3 hsf hwr
          · exact small_exception_leaf64 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hepa1 hg1ca0 hh hloss hmp ho hpba3 hpea2 hpeq hsca2 hsca3 hwp hwr
          · exact small_exception_leaf65 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq ha hcf hchg hepa1 hg1ca0 hh hloss hmp ho hpba4 hpba5 hpea2 hpeq hsca3 hwr
        · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact small_exception_leaf66 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hcra0 hg1ca2 hg1ca3 hg1ca4 hloss hmp hpba1 hpea2 hpeq hsca3 hsf hwr
            · exact small_exception_leaf67 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hcra0 hepa1 hg1ca2 hg1ca4 hh hloss hmp hpba3 hpea2 hpeq hsca3 hsf hwr hzd
            · exact small_exception_leaf68 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra0 hepa1 hg1ca2 hg1ca4 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact small_exception_leaf69 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hcra3 hg1ca2 hg1ca3 hg1ca4 hloss hmp ho hpba1 hpea2 hpeq hsca3 hsf hwr hyd
            · exact small_exception_leaf70 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa1 hg1ca2 hg1ca4 hh hloss hm hmp ho hpba3 hpeq hsf hwr hyd
            · exact small_exception_leaf71 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hcra2 hepa1 hg1ca2 hg1ca4 hh hloss hmp ho hpba5 hpea2 hpeq hsca3 hsf hwr hyd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact small_exception_leaf72 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hcra4 hg1ca2 hg1ca3 hg1ca4 hloss hmp ho hpba1 hpea2 hpeq hsca3 hsf hwr hyd
            · exact small_exception_leaf73 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa1 hg1ca2 hg1ca3 hg1ca4 hh hloss hmp ho hpba3 hpeq hsca3 hsf hwr hyd
            · exact small_exception_leaf74 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa1 hg1ca2 hg1ca3 hg1ca4 hh hloss hmp ho hpba5 hpeq hsca3 hsf hwr hyd
        · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact small_exception_leaf75 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra0 hepa1 hg1ca5 hg1ca7 hloss hmcap hmp hpba1 hpeq hsca3 hsf hwr hzd
            · exact small_exception_leaf76 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra0 hepa1 hg1ca5 hg1ca7 hh hloss hmp hpba2 hpba3 hpeq hsca3 hsf hwr hzd
            · exact small_exception_leaf77 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hchgLo hcra0 hepa1 hg1ca7 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact small_exception_leaf78 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra2 hcra3 hg1ca5 hg1ca6 hg1ca7 hloss hmp ho hpba1 hpeq hsf hyd
            · exact small_exception_leaf79 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra2 hcra3 hepa1 hg1ca5 hg1ca6 hg1ca7 hh hloss hmp ho hpba3 hpeq hsca3 hsf hwr hyd
            · exact small_exception_leaf80 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra2 hepa1 hg1ca5 hg1ca7 hh hloss hm hmp ho hpba5 hpeq hsf hwr hyd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact small_exception_leaf81 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hg1ca5 hg1ca6 hg1ca7 hloss hmp ho hpba1 hpeq hsf hyd
            · exact small_exception_leaf82 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa1 hg1ca5 hg1ca6 hg1ca7 hh hloss hmp ho hpba3 hpeq hsca2 hsf hwr hyd
            · exact small_exception_leaf83 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra4 hcra5 hepa1 hg1ca5 hg1ca6 hg1ca7 hh hloss hmp ho hpba5 hpeq hsca3 hsf hwr hyd

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
