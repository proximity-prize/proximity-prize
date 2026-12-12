import Mathlib.Tactic.Linarith

namespace ProximityPrize.SubmissionBinaryLower.EF6421Local6419

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

theorem ef6421_ext
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x ep pb bb poleV g1q zdq bbq : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy0 : 0 ≤ yy) (hyy1 : yy ≤ 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep0 : m ≤ 2 * ep) (hep1 : 2 * ep ≤ m + 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ th - ep - h ≤ 2 * pb ∧ 2 * pb ≤ th - ep - h + 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp)
    (hpv : (2 * x ≤ kr ∧ poleV = 0) ∨ (kr ≤ 2 * x ∧ poleV = 2 * x - kr))
    (hbb0 : 0 ≤ bb) (hg1m : g1 = 16 * g1q) (hzdm : zd = 16 * zdq) (hbbm : bb = 4 * bbq)
    (hden : 2 * poleV - 2 * x + loss - k ≤ 0)
    (hcomb : (g1 ≤ 3 * x ∧ 4 * poleV ≤ 7 * x - g1 - 2 * (loss - k)) ∨
             (3 * x + 1 ≤ g1 ∧ 4 * poleV - bb ≤ 7 * x - g1 - 2 * (loss - k)))
    (hwz : 4 * poleV + (kr - 2 * x) + (k + R - g1) + zz ≤ bb + 3)
    (hqt : (4 * poleV + (zd + a + 2 * (g1 - 3 * x) + 2 * (k + R - g1) - (kr - 2 * x)) ≤ bb + 3) ∨
           (4 * poleV + (g1 - x + (k + R - g1) + zz + yd + e2 + (kr - 2 * x)) ≤ bb + 3))
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 0 ∧ zz = 1) ∨ (16 ≤ g1 ∧ zd = 0 ∧ zz = 0)) :
    6 * g1 + 16 * poleV ≤ 21 * x + zz + 3 * zd + 2 * R + 4 * bb := by
  by_contra hneg
  have hneg1 : 21 * x + zz + 3 * zd + 2 * R + 4 * bb + 1 ≤ 6 * g1 + 16 * poleV := by omega
  rcases hg1c with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩
  · rcases hcomb with ⟨_, _⟩ | ⟨_, _⟩
    · rcases hpv with ⟨_, _⟩ | ⟨_, _⟩
      · rcases hqt with _ | _
        · rcases hsc with ⟨_, _⟩ | ⟨_, _⟩
          · linarith
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · linarith
                · linarith
            · linarith
        · rcases hsc with ⟨_, _⟩ | ⟨_, _⟩
          · linarith
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · linarith
                · linarith
            · linarith
      · rcases hqt with _ | _
        · rcases hsc with ⟨_, _⟩ | ⟨_, _⟩
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
        · rcases hsc with ⟨_, _⟩ | ⟨_, _⟩
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
    · linarith
  · rcases hcomb with ⟨_, _⟩ | ⟨_, _⟩
    · rcases hpv with ⟨_, _⟩ | ⟨_, _⟩
      · rcases hqt with _ | _
        · rcases hsc with ⟨_, _⟩ | ⟨_, _⟩
          · linarith
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · linarith
                · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · linarith
                · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · linarith
                · linarith
        · rcases hsc with ⟨_, _⟩ | ⟨_, _⟩
          · linarith
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · linarith
                · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · linarith
                · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · linarith
                · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · linarith
                · linarith
      · rcases hqt with _ | _
        · rcases hsc with ⟨_, _⟩ | ⟨_, _⟩
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
        · rcases hsc with ⟨_, _⟩ | ⟨_, _⟩
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
    · linarith
  · rcases hcomb with ⟨_, _⟩ | ⟨_, _⟩
    · rcases hpv with ⟨_, _⟩ | ⟨_, _⟩
      · linarith
      · rcases hqt with _ | _
        · rcases hsc with ⟨_, _⟩ | ⟨_, _⟩
          · linarith
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · linarith
            · linarith
        · linarith
    · rcases hpv with ⟨_, _⟩ | ⟨_, _⟩
      · rcases hqt with _ | _
        · linarith
        · rcases hsc with ⟨_, _⟩ | ⟨_, _⟩
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (bbq - 4 * g1q) (-1) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (bbq - 4 * g1q) (-1) with _ | _
                  · linarith
                  · linarith
              · linarith
            · linarith
            · linarith
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (bbq - 4 * g1q) (-1) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (bbq - 4 * g1q) (-1) with _ | _
                  · linarith
                  · linarith
              · linarith
            · linarith
            · linarith
      · rcases hqt with _ | _
        · linarith
        · rcases hsc with ⟨_, _⟩ | ⟨_, _⟩
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (bbq - 4 * g1q) (-1) with _ | _
                  · linarith
                  · rcases le_or_gt (kr - 2 * x) (-1) with _ | _
                    · rcases le_or_gt (kr) (0) with _ | _
                      · rcases le_or_gt (bbq - poleV) (2) with _ | _
                        · linarith
                        · rcases le_or_gt (x - 5 * g1q) (-5) with _ | _
                          · rcases le_or_gt (bbq - poleV) (3) with _ | _
                            · linarith
                            · rcases le_or_gt (x) (0) with _ | _
                              · linarith
                              · rcases le_or_gt (bbq - 4 * g1q) (0) with _ | _
                                · linarith
                                · linarith
                          · linarith
                      · linarith
                    · linarith
                · rcases le_or_gt (bbq - 4 * g1q) (-1) with _ | _
                  · linarith
                  · rcases le_or_gt (kr - 2 * x) (-1) with _ | _
                    · rcases le_or_gt (o) (1) with _ | _
                      · rcases le_or_gt (e2) (0) with _ | _
                        · rcases le_or_gt (x) (0) with _ | _
                          · linarith
                          · rcases le_or_gt (bbq - 4 * g1q) (0) with _ | _
                            · linarith
                            · linarith
                        · linarith
                      · linarith
                    · linarith
              · linarith
            · linarith
            · linarith
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (bbq - 4 * g1q) (-1) with _ | _
                  · linarith
                  · rcases le_or_gt (kr) (0) with _ | _
                    · linarith
                    · linarith
                · rcases le_or_gt (bbq - 4 * g1q) (-1) with _ | _
                  · linarith
                  · rcases le_or_gt (kr) (0) with _ | _
                    · linarith
                    · linarith
              · linarith
            · linarith
            · linarith

theorem ef6421_highexc
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x ep pb bb poleV g1q zdq bbq : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy0 : 0 ≤ yy) (hyy1 : yy ≤ 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep0 : m ≤ 2 * ep) (hep1 : 2 * ep ≤ m + 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ th - ep - h ≤ 2 * pb ∧ 2 * pb ≤ th - ep - h + 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp)
    (hres : 0 ≤ a + zz + 4 * (k + R - g1))
    (hpv : (2 * x ≤ kr ∧ poleV = 0) ∨ (kr ≤ 2 * x ∧ poleV = 2 * x - kr))
    (hbb0 : 0 ≤ bb) (hg1m : g1 = 16 * g1q) (hzdm : zd = 16 * zdq) (hbbm : bb = 4 * bbq)
    (hden : 2 * poleV - 2 * x + loss - k ≤ 0)
    (hcomb : (g1 ≤ 3 * x ∧ 4 * poleV ≤ 7 * x - g1 - 2 * (loss - k)) ∨
             (3 * x + 1 ≤ g1 ∧ 4 * poleV - bb ≤ 7 * x - g1 - 2 * (loss - k)))
    (hwz : 4 * poleV + (kr - 2 * x) + (k + R - g1) + zz ≤ bb + 3)
    (hqt : (4 * poleV + (zd + a + 2 * (g1 - 3 * x) + 2 * (k + R - g1) - (kr - 2 * x)) ≤ bb + 3) ∨
           (4 * poleV + (g1 - x + (k + R - g1) + zz + yd + e2 + (kr - 2 * x)) ≤ bb + 3))
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (16 ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    6 * g1 + 16 * poleV ≤ 21 * x + zz + 3 * zd + 2 * R + 4 * bb := by
  by_contra hneg
  have hneg1 : 21 * x + zz + 3 * zd + 2 * R + 4 * bb + 1 ≤ 6 * g1 + 16 * poleV := by omega
  rcases hg1c with ⟨_, _⟩ | ⟨_, _, _⟩
  · rcases hcomb with ⟨_, _⟩ | ⟨_, _⟩
    · rcases hpv with ⟨_, _⟩ | ⟨_, _⟩
      · rcases hqt with _ | _
        · rcases hsc with ⟨_, _⟩ | ⟨_, _⟩
          · linarith
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · linarith
                · linarith
            · linarith
        · rcases hsc with ⟨_, _⟩ | ⟨_, _⟩
          · linarith
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · linarith
                · linarith
            · linarith
      · rcases hqt with _ | _
        · rcases hsc with ⟨_, _⟩ | ⟨_, _⟩
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
        · rcases hsc with ⟨_, _⟩ | ⟨_, _⟩
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (x - 5 * g1q) (0) with _ | _
                  · linarith
                  · linarith
    · linarith
  · rcases hcomb with ⟨_, _⟩ | ⟨_, _⟩
    · rcases hpv with ⟨_, _⟩ | ⟨_, _⟩
      · linarith
      · rcases hqt with _ | _
        · rcases hsc with ⟨_, _⟩ | ⟨_, _⟩
          · linarith
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · linarith
            · linarith
            · linarith
        · linarith
    · rcases hpv with ⟨_, _⟩ | ⟨_, _⟩
      · rcases hqt with _ | _
        · rcases hsc with ⟨_, _⟩ | ⟨_, _⟩
          · linarith
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · linarith
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · linarith
                · rcases le_or_gt (x - 5 * g1q) (-1) with _ | _
                  · linarith
                  · linarith
            · linarith
            · linarith
        · rcases hsc with ⟨_, _⟩ | ⟨_, _⟩
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (4 * g1q - bbq - x) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (4 * g1q - bbq - x) (0) with _ | _
                  · linarith
                  · linarith
              · linarith
            · linarith
            · linarith
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (4 * g1q - bbq - x) (0) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (4 * g1q - bbq - x) (0) with _ | _
                  · linarith
                  · linarith
              · linarith
            · linarith
            · linarith
      · rcases hqt with _ | _
        · rcases hsc with ⟨_, _⟩ | ⟨_, _⟩
          · linarith
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · linarith
            · linarith
            · linarith
        · rcases hsc with ⟨_, _⟩ | ⟨_, _⟩
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (bbq - 4 * g1q) (-1) with _ | _
                  · linarith
                  · rcases le_or_gt (x) (0) with _ | _
                    · linarith
                    · linarith
                · rcases le_or_gt (kr) (0) with _ | _
                  · rcases le_or_gt (e2) (-1) with _ | _
                    · linarith
                    · rcases le_or_gt (bbq - 4 * g1q) (-1) with _ | _
                      · linarith
                      · rcases le_or_gt (R - g1) (-1) with _ | _
                        · linarith
                        · rcases le_or_gt (x) (0) with _ | _
                          · linarith
                          · linarith
                  · linarith
              · linarith
            · linarith
            · linarith
          · rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · rcases hpe with ⟨_, _⟩ | _
              · rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩
                · rcases le_or_gt (bbq - 4 * g1q) (-1) with _ | _
                  · linarith
                  · linarith
                · rcases le_or_gt (bbq - 4 * g1q) (-1) with _ | _
                  · linarith
                  · linarith
              · linarith
            · linarith
            · linarith

theorem ef6421_three
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x ep pb bb poleV : ℤ)
    (ha : a = 1) (hh : 2 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th - 4)
    (hyy0 : 0 ≤ yy) (hyy1 : yy ≤ 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep0 : m ≤ 2 * ep) (hep1 : 2 * ep ≤ m + 1) (hdl : 2 * ep + 4 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ th - ep - h ≤ 2 * pb ∧ 2 * pb ≤ th - ep - h + 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp)
    (hres : 18 ≤ a + zz + 4 * (k + R - g1))
    (hpv : (2 * x ≤ kr ∧ poleV = 0) ∨ (kr ≤ 2 * x ∧ poleV = 2 * x - kr))
    (hbb0 : 0 ≤ bb)
    (hden : 2 * poleV - 2 * x + loss - k ≤ -5)
    (hcomb : (g1 ≤ 3 * x ∧ 4 * poleV ≤ 7 * x - g1 - 2 * (loss - k) - 10) ∨
             (3 * x + 1 ≤ g1 ∧ 4 * poleV - bb ≤ 7 * x - g1 - 2 * (loss - k) - 10))
    (hwz : 4 * poleV + (kr - 2 * x) + (k + R - g1) + zz ≤ bb + 3)
    (hqt : (4 * poleV + (zd + a + 2 * (g1 - 3 * x) + 2 * (k + R - g1) - (kr - 2 * x)) ≤ bb + 3) ∨
           (4 * poleV + (g1 - x + (k + R - g1) + zz + yd + e2 + (kr - 2 * x)) ≤ bb + 3))
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (16 ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    6 * g1 + 16 * poleV ≤ 21 * x + zz + 3 * zd + 2 * R + 4 * bb - 20 := by
  rcases hg1c with ⟨_, _⟩ | ⟨_, _, _⟩ <;>
  rcases hcomb with ⟨_, _⟩ | ⟨_, _⟩ <;>
  (try linarith) <;> rcases hpv with ⟨_, _⟩ | ⟨_, _⟩ <;>
  (try linarith) <;> rcases hqt with _ | _ <;>
  (try linarith) <;> rcases hsc with ⟨_, _⟩ | ⟨_, _⟩ <;>
  (try linarith) <;> rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
  (try linarith) <;> rcases hpe with ⟨_, _⟩ | _ <;>
  (try linarith) <;> rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩ <;> linarith

theorem ef6421_low
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x ep pb bb poleV : ℤ)
    (ha : 0 ≤ a) (hh : -1 ≤ h) (ho : -1 ≤ o) (hg : 0 ≤ g)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy0 : 0 ≤ yy) (hyy1 : yy ≤ 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep0 : m ≤ 2 * ep) (hep1 : 2 * ep ≤ m + 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ th - ep - h - 1 ≤ 2 * pb ∧ 2 * pb ≤ th - ep - h))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp)
    (hres : -11 ≤ a + zz + 4 * (k + R - g1))
    (hpv : (2 * x ≤ kr ∧ poleV = 0) ∨ (kr ≤ 2 * x ∧ poleV = 2 * x - kr))
    (hbb0 : 0 ≤ bb)
    (hden : 2 * poleV - 2 * x + loss - k ≤ 6)
    (hcomb : (g1 ≤ 3 * x ∧ 4 * poleV ≤ 7 * x - g1 - 2 * (loss - k) + 12) ∨
             (3 * x + 1 ≤ g1 ∧ 4 * poleV - bb ≤ 7 * x - g1 - 2 * (loss - k) + 12))
    (hwz : 4 * poleV + 4 + (kr - 2 * x) + (k + R - g1) + zz ≤ bb + 3)
    (hqt : (4 * poleV + 4 + (zd + a + 2 * (g1 - 3 * x) + 2 * (k + R - g1) - (kr - 2 * x)) ≤ bb + 3) ∨
           (4 * poleV + 4 + (g1 - x + (k + R - g1) + zz + yd + e2 + (kr - 2 * x)) ≤ bb + 3))
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (16 ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    6 * g1 + 16 * poleV ≤ 21 * x + zz + 3 * zd + 2 * R + 4 * bb + 17 := by
  rcases hg1c with ⟨_, _⟩ | ⟨_, _, _⟩ <;>
  rcases hcomb with ⟨_, _⟩ | ⟨_, _⟩ <;>
  (try linarith) <;> rcases hpv with ⟨_, _⟩ | ⟨_, _⟩ <;>
  (try linarith) <;> rcases hqt with _ | _ <;>
  (try linarith) <;> rcases hsc with ⟨_, _⟩ | ⟨_, _⟩ <;>
  (try linarith) <;> rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
  (try linarith) <;> rcases hpe with ⟨_, _⟩ | _ <;>
  (try linarith) <;> rcases hpb with ⟨_, _⟩ | ⟨_, _, _⟩ <;> linarith

end ProximityPrize.SubmissionBinaryLower.EF6421Local6419
