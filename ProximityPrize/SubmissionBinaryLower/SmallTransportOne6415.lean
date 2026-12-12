import ProximityPrize.SubmissionBinaryLower.SmallTransportOne6415A
import ProximityPrize.SubmissionBinaryLower.SmallTransportOne6415B
import ProximityPrize.SubmissionBinaryLower.SmallTransportOne6415C
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem signed_small_6415_one
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1) ≤ h) (ho : (-1) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (hres : -10 ≤ a + zz + 4 * sc)
    (chg : ℤ) (hchg : 0 ≤ chg) (hchgLo : g1 - 8 ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 8 ∧ zd = 0 ∧ zz = 1) ∨ (16 ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    24*((loss-k)+sc) ≤ 40*x+5*chg+64 := by
  by_contra! bad
  rcases hsc with ⟨hsca0, hsca1⟩ | ⟨hsca2, hsca3⟩
  · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
    · exact small_one_leaf0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hg1ca1 hloss ho hpeq hsca1 hsf
    · exact small_one_leaf1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hg1ca4 hloss ho hpeq hsca1 hsf
    · exact small_one_leaf2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hchg hg1ca7 hloss ho hpeq hsca1 hsf hwp
  · rcases hep with hepa0 | hepa1
    · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
      · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_one_leaf3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra0 hg1ca0 hg1ca1 hloss hmcap hmp hpba1 hpeq hsca3 hsf hwr hzd
          · exact small_one_leaf4 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hepa0 hg1ca0 hh hloss hmp ho hpba2 hpba3 hpeq hsca3 hwp hwr
          · exact small_one_leaf5 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra0 hepa0 hg1ca0 hg1ca1 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_one_leaf6 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hg hg1ca0 hg1ca1 hloss hmp ho hpba1 hpeq hsf
          · exact small_one_leaf7 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hepa0 hg1ca0 hg1ca1 hh hloss hm hmp ho hpba3 hpeq hsf hwr
          · exact small_one_leaf8 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hepa0 hg1ca0 hg1ca1 hh hloss hmp ho hpba4 hpba5 hpeq hsca3 hsf hwr
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_one_leaf9 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hg1ca0 hg1ca1 hloss hmcap hmp ho hpba1 hpeq hsca3 hsf hwr
          · exact small_one_leaf10 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra5 hepa0 hg1ca0 hh hloss hmcap hmp ho hpba3 hpeq hsca3 hwr hzd
          · exact small_one_leaf11 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra5 hepa0 hg1ca0 hg1ca1 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
      · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_one_leaf12 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra0 hg1ca2 hg1ca4 hloss hmcap hmp hpba1 hpeq hsca3 hsf hwr hzd
          · exact small_one_leaf13 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra0 hepa0 hg1ca2 hg1ca4 hh hloss hmcap hmp hpba3 hpeq hsca3 hsf hwr hzd
          · exact small_one_leaf14 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra0 hepa0 hg1ca2 hg1ca4 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_one_leaf15 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hcra3 hg1ca2 hg1ca3 hg1ca4 hloss hmp ho hpba1 hpeq hsf hyd
          · exact small_one_leaf16 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa0 hg hg1ca2 hg1ca4 hh hloss hmp ho hpba3 hpeq hsca3 hsf hwr hyd
          · exact small_one_leaf17 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hcra3 hepa0 hg1ca2 hg1ca3 hg1ca4 hh hloss hmp ho hpba5 hpeq hsca3 hsf hwr hyd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_one_leaf18 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hg1ca2 hg1ca3 hg1ca4 hloss hmp ho hpba1 hpeq hsf hyd
          · exact small_one_leaf19 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa0 hg1ca2 hg1ca3 hg1ca4 hh hloss hmp ho hpba3 hpeq hsca3 hsf hwr hyd
          · exact small_one_leaf20 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa0 hg1ca2 hg1ca3 hg1ca4 hh hloss hmp ho hpba5 hpeq hsca3 hsf hwr hyd
      · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_one_leaf21 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra0 hg1ca5 hg1ca7 hloss hmcap hmp hpba1 hpeq hsca3 hsf hwr hzd
          · exact small_one_leaf22 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hchgLo hcra0 hepa0 hg1ca7 hh hloss hmcap hmp hpba3 hpeq hsca3 hsf hwr hzd
          · exact small_one_leaf23 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra0 hepa0 hg1ca5 hg1ca7 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_one_leaf24 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra2 hcra3 hg1ca5 hg1ca6 hg1ca7 hloss hmp ho hpba1 hpeq hsf hyd
          · exact small_one_leaf25 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra2 hcra3 hepa0 hg1ca5 hg1ca6 hg1ca7 hh hloss hmp ho hpba3 hpeq hsca3 hsf hwr hyd
          · exact small_one_leaf26 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra2 hepa0 hg hg1ca5 hg1ca7 hh hloss hmp ho hpba5 hpeq hsca3 hsf hwr hyd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_one_leaf27 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchgLo hcra4 hg1ca5 hg1ca6 hg1ca7 hloss hmp ho hpba1 hpeq hsf hyd
          · exact small_one_leaf28 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa0 hg1ca5 hg1ca7 hh hloss hm hmp ho hpba3 hpeq hsf hwr hyd
          · exact small_one_leaf29 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra4 hcra5 hepa0 hg1ca5 hg1ca7 hh hloss hm hmp ho hpba5 hpeq hsf hwr hyd
    · rcases hg1c with ⟨hg1ca0, hg1ca1⟩ | ⟨hg1ca2, hg1ca3, hg1ca4⟩ | ⟨hg1ca5, hg1ca6, hg1ca7⟩
      · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_one_leaf30 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchgLo hcra0 hepa1 hg1ca0 hloss hmcap hmp ho hpba1 hpeq hsca3 hwr hzd
          · exact small_one_leaf31 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra0 hepa1 hg1ca0 hh hloss hm hmcap hmp ho hpba3 hpeq hwr hzd
          · exact small_one_leaf32 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra0 hepa1 hg1ca0 hg1ca1 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_one_leaf33 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra2 hg hg1ca0 hloss hmp ho hpba1 hpeq hyd
          · exact small_one_leaf34 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra2 hepa1 hg hg1ca0 hh hloss hmp ho hpba3 hpeq hsca2 hwr hyd
          · exact small_one_leaf35 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hepa1 hg1ca0 hg1ca1 hh hloss hmp ho hpba4 hpba5 hpeq hsca2 hsf hwr
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_one_leaf36 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra5 hg hg1ca0 hg1ca1 hloss hmp ho hpba1 hpeq hsf hzd
          · exact small_one_leaf37 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra5 hepa1 hg hg1ca0 hg1ca1 hh hloss hmp ho hpba3 hpeq hsca3 hsf hwr hzd
          · exact small_one_leaf38 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra5 hepa1 hg1ca0 hg1ca1 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
      · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_one_leaf12 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra0 hg1ca2 hg1ca4 hloss hmcap hmp hpba1 hpeq hsca3 hsf hwr hzd
          · exact small_one_leaf39 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra0 hepa1 hg1ca2 hg1ca4 hh hloss hmcap hmp hpba3 hpeq hsca3 hsf hwr hzd
          · exact small_one_leaf40 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra0 hepa1 hg1ca2 hg1ca4 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_one_leaf15 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hcra3 hg1ca2 hg1ca3 hg1ca4 hloss hmp ho hpba1 hpeq hsf hyd
          · exact small_one_leaf41 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hepa1 hg1ca2 hg1ca4 hh hloss hmp ho hpba2 hpba3 hpeq hsca3 hsf hwr hyd
          · exact small_one_leaf42 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra2 hcra3 hepa1 hg1ca2 hg1ca3 hg1ca4 hh hloss hmp ho hpba5 hpeq hsca3 hsf hwr hyd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_one_leaf18 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hg1ca2 hg1ca3 hg1ca4 hloss hmp ho hpba1 hpeq hsf hyd
          · exact small_one_leaf43 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa1 hg1ca2 hg1ca3 hg1ca4 hh hloss hmp ho hpba3 hpeq hsca3 hsf hwr hyd
          · exact small_one_leaf44 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hepa1 hg1ca2 hg1ca4 hh hloss hm hmp ho hpba5 hpeq hsf hwr hyd
      · rcases hcr with ⟨hcra0, hcra1⟩ | ⟨hcra2, hcra3⟩ | ⟨hcra4, hcra5⟩
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_one_leaf21 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra0 hg1ca5 hg1ca7 hloss hmcap hmp hpba1 hpeq hsca3 hsf hwr hzd
          · exact small_one_leaf45 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra0 hepa1 hg1ca5 hg1ca7 hh hloss hmp hpba2 hpba3 hpeq hsca3 hsf hwr hzd
          · exact small_one_leaf46 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra0 hepa1 hg1ca5 hg1ca7 hh hloss hmp hpba4 hpba5 hpeq hsca3 hsf hwr hzd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_one_leaf47 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hP hSeq hcf hchg hcra3 hg1ca6 hg1ca7 hloss hmp ho hpba1 hpeq hsf hyd
          · exact small_one_leaf48 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra2 hepa1 hg hg1ca5 hg1ca7 hh hloss hmp ho hpba3 hpeq hsca3 hsf hwr hyd
          · exact small_one_leaf49 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra2 hcra3 hepa1 hg1ca5 hg1ca6 hg1ca7 hh hloss hmp ho hpba5 hpeq hsca3 hsf hwr hyd
        · rcases hpb with ⟨hpba0, hpba1⟩ | ⟨hpba2, hpba3⟩ | ⟨hpba4, hpba5⟩
          · exact small_one_leaf50 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchg hcra4 hcra5 hg hg1ca5 hg1ca7 hloss hmp ho hpba1 hpeq hsf hyd
          · exact small_one_leaf51 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra4 hcra5 hepa1 hg1ca5 hg1ca6 hg1ca7 hh hloss hmp ho hpba3 hpeq hsca2 hsf hwr hyd
          · exact small_one_leaf52 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg bad hDeq hSeq hcf hchgLo hcra4 hcra5 hepa1 hg1ca5 hg1ca6 hg1ca7 hh hloss hmp ho hpba5 hpeq hsca3 hsf hwr hyd

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
