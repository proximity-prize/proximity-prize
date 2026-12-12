import ProximityPrize.SubmissionBinaryLower.SmallTransportThree6415A
import ProximityPrize.SubmissionBinaryLower.SmallTransportThree6415B
import ProximityPrize.SubmissionBinaryLower.SmallTransportThree6415C
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem signed_small_6415_three
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 1) (hh : 2 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (hres : 18 ≤ a + zz + 4 * sc)
    (chg : ℤ) (hchg : 0 ≤ chg) (hchgLo : g1 - 8 ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 8 ∧ zd = 0 ∧ zz = 1) ∨ (16 ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    24*((loss-k)+sc) ≤ 40*x+5*chg+64 := by
  by_contra! bad
  rcases hsc with ⟨hsca0, hsca1⟩ | ⟨hsca2, hsca3⟩
  · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
    · exact small_three_leaf0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchgLo hg1ca0 hg1ca1 hloss ho hpeq hsca1 hsf
    · exact small_three_leaf1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchgLo hg1_0 hg1ca4 hloss ho hpeq hsca1 hsf
    · exact small_three_leaf2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchgLo hg1ca5 hg1ca7 hloss ho hpeq hsca1 hsf
  · rcases hep with hepa0 | hepa1
    · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
      · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
        · rcases hpe with ⟨hpea0, hpea1⟩ | hpea2
          · exact small_three_leaf3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq ha hcf hchg hepa0 hg1ca0 hloss hmcap ho hpea0 hpea1 hpeq hsca3
          · exact small_three_leaf4 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra0 hg hg1ca0 hg1ca1 hloss hmcap ho hpea2 hpeq hsf hwr hzd
        · rcases hpe with ⟨hpea0, hpea1⟩ | hpea2
          · exact small_three_leaf5 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra2 hepa0 hg1_0 hg1ca1 hloss ho hpea0 hpea1 hpeq hsca3 hsf hyd
          · exact small_three_leaf6 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg ha hepa0 hg1ca1 hpea2 hsf hwr
        · rcases hpe with ⟨hpea0, hpea1⟩ | hpea2
          · exact small_three_leaf7 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra5 hepa0 hg1ca1 hloss hmcap hpea0 hpeq hsca3 hsf hwr hzd
          · exact small_three_leaf6 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg ha hepa0 hg1ca1 hpea2 hsf hwr
      · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · rcases hpe with ⟨hpea0, hpea1⟩ | hpea2
            · exact small_three_leaf8 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra0 hepa0 hg1ca4 hloss hmcap hpea0 hpeq hsca3 hsf hwr hzd
            · exact small_three_leaf9 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hcra0 hg1ca2 hg1ca3 hg1ca4 hloss hmp hpba1 hpea2 hpeq hsca3 hsf hwr
          · rcases hpe with ⟨hpea0, hpea1⟩ | hpea2
            · exact small_three_leaf10 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra0 hepa0 hg1ca4 hh hloss hpba2 hpea0 hpeq hsca3 hsf hwr hzd
            · exact small_three_leaf11 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra0 hepa0 hg1ca2 hg1ca4 hh hloss hpba2 hpea2 hpeq hsca3 hsf hwr hzd
          · exact small_three_leaf12 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra0 hepa0 hg1ca2 hg1ca4 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_three_leaf13 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hg1ca2 hg1ca4 hloss hmcap hmp ho hpba1 hpeq hsca3 hsf hwr hyd
          · exact small_three_leaf14 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa0 hg1ca2 hg1ca4 hh hloss hm hmp ho hpba3 hpeq hsf hwr hyd
          · exact small_three_leaf15 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hcra3 hepa0 hg1ca2 hg1ca3 hg1ca4 hh hloss hmp ho hpba5 hpeq hsca3 hsf hwr hyd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_three_leaf16 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra4 hg1ca3 hg1ca4 hloss hmp ho hpba1 hpeq hsf hyd
          · exact small_three_leaf17 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra5 hepa0 hg1ca2 hg1ca4 hh hloss hmp hpba2 hpba3 hpeq hsca3 hsf hwr hzd
          · exact small_three_leaf18 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa0 hg1ca2 hg1ca3 hg1ca4 hh hloss hmp ho hpba5 hpeq hsca3 hsf hwr hyd
      · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_three_leaf19 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra0 hg hg1ca7 hloss hmcap hmp ho hpba1 hpeq hsca3 hsf hwr hzd
          · exact small_three_leaf20 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra0 hepa0 hg1ca5 hg1ca7 hh hloss hmp hpba2 hpba3 hpeq hsca3 hsf hwr hzd
          · exact small_three_leaf21 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra0 hepa0 hg hg1ca7 hh hloss hmcap hmp ho hpba5 hpeq hsca3 hsf hwr hzd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_three_leaf22 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra2 hg1ca5 hg1ca7 hloss hmcap hmp ho hpba1 hpeq hsca3 hsf hwr hyd
          · exact small_three_leaf23 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra2 hepa0 hg hg1ca5 hg1ca7 hh hloss hmp ho hpba3 hpeq hsca3 hsf hwr hyd
          · exact small_three_leaf24 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa0 hg hg1ca5 hg1ca7 hh hloss hmp ho hpba5 hpeq hsca3 hsf hwr hyd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_three_leaf25 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hg hg1ca7 hloss hmp ho hpba1 hpeq hsf hyd hzd
          · exact small_three_leaf26 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa0 hg1ca7 hh hloss hmp ho hpba2 hpba3 hpeq hsca3 hsf hwr hyd hzd
          · rcases hpe with ⟨hpea0, hpea1⟩ | hpea2
            · exact small_three_leaf27 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra4 hcra5 hepa0 hg1ca5 hg1ca7 hloss hm ho hpea1 hpeq hsf hyd
            · exact small_three_leaf28 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchgLo hcra4 hcra5 hepa0 hg hg1ca7 hh hloss ho hpba4 hpea2 hpeq hsf hwr hyd hzd
    · rcases hpe with ⟨hpea0, hpea1⟩ | hpea2
      · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
        · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
          · exact small_three_leaf29 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra0 hepa1 hg1ca1 hloss hmcap hpea0 hpeq hsca3 hsf hwr hzd
          · exact small_three_leaf30 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra2 hepa1 hg1_0 hg1ca1 hloss ho hpea0 hpea1 hpeq hsca3 hsf hyd
          · exact small_three_leaf31 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra4 hcra5 hepa1 hg1_0 hg1ca1 hloss ho hpea0 hpea1 hpeq hsca3 hsf hyd
        · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
          · exact small_three_leaf32 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra0 hepa1 hg1ca4 hloss hmcap hpea0 hpeq hsca3 hsf hwr hzd
          · exact small_three_leaf33 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra2 hcra3 hepa1 hg1ca2 hg1ca3 hg1ca4 hloss ho hpea1 hpeq hsca2 hsf hwr hyd
          · exact small_three_leaf34 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra4 hcra5 hepa1 hg1ca2 hg1ca4 hloss hmcap ho hpea1 hpeq hsca3 hsf hyd
        · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
          · exact small_three_leaf35 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchgLo hcra0 hepa1 hg1ca7 hloss hmcap ho hpea1 hpeq hsca3 hsf hwp hwr hzd
          · exact small_three_leaf36 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchgLo hcra2 hepa1 hg1ca5 hg1ca7 hloss hm ho hpea1 hpeq hsf hyd
          · exact small_three_leaf37 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra4 hcra5 hepa1 hg1ca5 hg1ca7 hloss hm ho hpea1 hpeq hsf hyd
      · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
        · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact small_three_leaf38 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra0 hg hg1ca0 hg1ca1 hloss hmp ho hpba1 hpeq hsf hzd
            · exact small_three_leaf39 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra0 hepa1 hg1_0 hg1ca1 hh hloss hmp hpba2 hpba3 hpeq hsca3 hsf hwr hzd
            · exact small_three_leaf40 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra0 hepa1 hg1_0 hg1ca1 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact small_three_leaf41 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hg1ca0 hg1ca1 hloss hmcap hmp ho hpba1 hpea2 hpeq hsf hwp hwr
            · exact small_three_leaf42 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hepa1 hg1ca0 hg1ca1 hh hloss hmp hpba3 hpea2 hpeq hsca2 hsca3 hsf hwr
            · exact small_three_leaf43 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hepa1 hg1ca0 hg1ca1 hh hloss hmp hpba5 hpea2 hpeq hsca2 hsca3 hsf hwr
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact small_three_leaf44 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hg1ca0 hg1ca1 hloss hmcap hmp ho hpba1 hpeq hsca2 hsf hwp hwr
            · exact small_three_leaf42 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hepa1 hg1ca0 hg1ca1 hh hloss hmp hpba3 hpea2 hpeq hsca2 hsca3 hsf hwr
            · exact small_three_leaf43 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hepa1 hg1ca0 hg1ca1 hh hloss hmp hpba5 hpea2 hpeq hsca2 hsca3 hsf hwr
        · exact small_three_leaf45 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg ha hepa1 hg1ca4 hpea2 hsf hwr
        · exact small_three_leaf46 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg ha hepa1 hg1ca7 hpea2 hsf hwr

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
