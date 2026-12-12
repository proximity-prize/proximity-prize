import ProximityPrize.SubmissionBinaryLower.SmallTransportHigh6415A
import ProximityPrize.SubmissionBinaryLower.SmallTransportHigh6415B
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem signed_small_6415_high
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
    (hres : 0 ≤ a + zz + 4 * sc)
    (chg : ℤ) (hchg : 0 ≤ chg) (hchgLo : g1 - 8 ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 8 ∧ zd = 0 ∧ zz = 1) ∨ (16 ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    24*((loss-k)+sc) ≤ 40*x+5*chg+0 := by
  by_contra! bad
  rcases hpe with ⟨hpea0, hpea1⟩ | hpea2
  · rcases hsc with ⟨hsca0, hsca1⟩ | ⟨hsca2, hsca3⟩
    · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
      · exact small_high_leaf0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hg1ca1 hloss ho hpeq hsca1 hsf
      · exact small_high_leaf1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hg1ca4 hloss ho hpeq hsca1 hsf hwp
      · exact small_high_leaf2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hg1ca7 hloss ho hpeq hsca1 hsf hwp
    · rcases hep with hepa0 | hepa1
      · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
        · exact small_high_leaf3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hepa0 hg1ca0 hg1ca1 hloss ho hpea0 hpea1 hpeq hsca3 hsf hwp
        · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
          · exact small_high_leaf4 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra0 hepa0 hg1ca4 hloss ho hpea0 hpeq hsca3 hsf hwr hzd
          · exact small_high_leaf5 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra2 hepa0 hg1ca2 hg1ca4 hloss ho hpea0 hpea1 hpeq hsca3 hsf hyd
          · exact small_high_leaf6 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra4 hcra5 hepa0 hg1ca2 hg1ca4 hloss ho hpea0 hpea1 hpeq hsca3 hsf hyd
        · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
          · exact small_high_leaf7 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra0 hepa0 hg1ca7 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
          · exact small_high_leaf8 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchgLo hcra2 hepa0 hg1ca5 hg1ca7 hloss ho hpea0 hpea1 hpeq hsca3 hsf hyd
          · exact small_high_leaf9 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra4 hcra5 hepa0 hg1ca5 hg1ca7 hloss ho hpea0 hpea1 hpeq hsca3 hsf hyd
      · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
        · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
          · exact small_high_leaf10 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hcra0 hepa1 hg1ca1 hloss hpea0 hpeq hsca2 hsca3 hsf hwr hzd
          · exact small_high_leaf11 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra2 hepa1 hg1_0 hg1ca1 hloss ho hpea0 hpea1 hpeq hsca2 hsf hyd
          · exact small_high_leaf12 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra4 hcra5 hepa1 hg1_0 hg1ca1 hloss ho hpea0 hpea1 hpeq hsca3 hsf hyd
        · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
          · exact small_high_leaf13 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra0 hepa1 hg1ca4 hloss ho hpea0 hpeq hsca3 hsf hwr hzd
          · exact small_high_leaf14 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra2 hepa1 hg1ca2 hg1ca4 hloss ho hpea0 hpea1 hpeq hsca3 hsf hyd
          · exact small_high_leaf15 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra4 hcra5 hepa1 hg1ca2 hg1ca4 hloss ho hpea0 hpea1 hpeq hsca2 hsf hyd
        · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
          · exact small_high_leaf16 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchgLo hcra0 hepa1 hg hg1ca5 hg1ca7 hloss ho hpea0 hpeq hsca3 hsf hwr hzd
          · exact small_high_leaf17 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchgLo hcra2 hepa1 hg hg1ca5 hg1ca7 hloss ho hpea1 hpeq hsca3 hsf hwr hyd
          · exact small_high_leaf18 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchgLo hcra4 hcra5 hepa1 hg1ca5 hg1ca7 hloss ho hpea0 hpea1 hpeq hsca3 hsf hyd
  · rcases hsc with ⟨hsca0, hsca1⟩ | ⟨hsca2, hsca3⟩
    · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
      · exact small_high_leaf0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hg1ca1 hloss ho hpeq hsca1 hsf
      · exact small_high_leaf19 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hg1ca4 hloss ho hpeq hsca1 hsf
      · exact small_high_leaf20 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hg1ca7 hloss ho hpeq hsca1 hsf
    · rcases hep with hepa0 | hepa1
      · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_high_leaf21 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hg hg1ca0 hg1ca1 hloss hmp ho hpba1 hpeq hsf
          · exact small_high_leaf22 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq ha hcf hchg hepa0 hg1ca0 hg1ca1 hh hloss hmcap hmp ho hpba3 hpea2 hpeq hsf hwr
          · exact small_high_leaf23 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq ha hcf hchg hepa0 hg1ca0 hg1ca1 hh hloss hmp ho hpba4 hpba5 hpea2 hpeq hsf hwr
        · exact small_high_leaf24 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg ha hepa0 hg1ca4 hpea2 hsf hwr
        · exact small_high_leaf25 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg ha hepa0 hg1ca7 hpea2 hsf hwr
      · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
        · exact small_high_leaf26 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg ha hepa1 hg1ca1 hpea2 hsf hwr
        · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
          · exact small_high_leaf27 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra0 hg1ca2 hg1ca4 hloss hmcap hpea2 hpeq hsca3 hsf hwr hzd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact small_high_leaf28 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hcra2 hg1ca2 hg1ca4 hloss hmcap hmp ho hpba1 hpea2 hpeq hsf hwr hyd
            · exact small_high_leaf29 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa1 hg1ca2 hg1ca4 hh hloss hmcap hmp ho hpba3 hpeq hsca3 hsf hwr hyd
            · exact small_high_leaf30 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchg hcra2 hepa1 hg1ca2 hg1ca4 hh hloss hmp ho hpba4 hpba5 hpea2 hpeq hsf hwr hyd
          · exact small_high_leaf31 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchg hcra4 hcra5 hg1ca2 hg1ca4 hloss hmcap ho hpea2 hpeq hsf hwr hyd hzd
        · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact small_high_leaf32 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra0 hepa1 hg1ca5 hg1ca7 hloss hmcap hmp hpba1 hpeq hsca3 hsf hwr hzd
            · exact small_high_leaf33 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchgLo hcra0 hg1ca5 hg1ca7 hloss hmcap hpea2 hpeq hsca3 hsf hwr hzd
            · exact small_high_leaf33 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchgLo hcra0 hg1ca5 hg1ca7 hloss hmcap hpea2 hpeq hsca3 hsf hwr hzd
          · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
            · exact small_high_leaf34 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchgLo hg1ca5 hg1ca7 hloss hmcap hmp hpba1 hpea2 hpeq hsca3 hsf hwr
            · exact small_high_leaf35 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra2 hepa1 hg1ca5 hg1ca7 hh hloss hmcap hmp ho hpba3 hpeq hsca3 hsf hwr hyd
            · exact small_high_leaf36 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hcf hchgLo hcra2 hepa1 hg1ca5 hg1ca7 hh hloss hmp ho hpba4 hpba5 hpea2 hpeq hsf hwr hyd
          · exact small_high_leaf37 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq ha hchgLo hcra4 hcra5 hg1ca5 hg1ca7 hloss hmcap ho hpea2 hpeq hsf hwr hyd hzd

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
