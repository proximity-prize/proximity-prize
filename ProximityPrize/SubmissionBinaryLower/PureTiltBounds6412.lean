import ProximityPrize.SubmissionBinaryLower.BandCollarGeometry6411
import ProximityPrize.SubmissionBinaryLower.Native6407Caps
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412PureTiltBounds
open B6411BandCollar B6407IntFarkas
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

def room0 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := 352721549-448*t-552*n₀-552*n₁-312*e-720*tau
def room1 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := 352721550-449*t-552*n₀-552*n₁-312*e-719*tau
def height0 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -3441438374785370944+18755668586424*t+179363551899472*n₀+38108660262400*n₁+121255449528140*n₃+9117788556244*e-15031995681360*tau
def height1 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -3422888689048045054+18688426191519*t+179159120714822*n₀+38019113270950*n₁+121374168147600*n₃+9081709300864*e-15034168433760*tau
def height2 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -3430649898739226854+18690317695119*t+179164128458822*n₀+38024121014950*n₁+121374168147600*n₃+9084539764864*e-15029813856960*tau
def height3 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -6882876690971845802+37511336849373*t+358727100706110*n₀+76217319867758*n₁+242510896965812*n₃+18235576955288*e-30063991103520*tau
def height4 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -6845777319497194022+37376852059563*t+358318238336810*n₀+76038225884858*n₁+242748334204732*n₃+18163418444528*e-30068336608320*tau
def height5 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -6861299738879557622+37380635066763*t+358328253824810*n₀+76048241372858*n₁+242748334204732*n₃+18169079372528*e-30059627454720*tau

def encodedPass (q : ℕ) (wf n₀ n₁ n₃ e tau : ℤ) : Prop :=
  let t := wf-5242874
  0≤room0 t n₀ n₁ n₃ e tau ∧ 0≤room1 t n₀ n₁ n₃ e tau ∧
    0<(if q=1 then height0 t n₀ n₁ n₃ e tau else height3 t n₀ n₁ n₃ e tau) ∧
    0<(if q=1 then height1 t n₀ n₁ n₃ e tau else height4 t n₀ n₁ n₃ e tau) ∧
    0<(if q=1 then height2 t n₀ n₁ n₃ e tau else height5 t n₀ n₁ n₃ e tau)

/-! ### Regime 1: Nonzero middle (`D.gj 1 ≠ 0`) with 27-fold odd-root tax (`h4`) -/

private theorem odd_valid0 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 27*tau≤25*wf-135266202+42*n₀+32*n₁-16*n₃+16*e+10*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0≤room0 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold room0 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]

private theorem odd_valid1 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 27*tau≤25*wf-135266202+42*n₀+32*n₁-16*n₃+16*e+10*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0≤room1 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold room1 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]

private theorem odd_valid2 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 27*tau≤25*wf-135266202+42*n₀+32*n₁-16*n₃+16*e+10*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height0 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height0 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]

private theorem odd_valid3 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 27*tau≤25*wf-135266202+42*n₀+32*n₁-16*n₃+16*e+10*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height1 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height1 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]

private theorem odd_valid4 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 27*tau≤25*wf-135266202+42*n₀+32*n₁-16*n₃+16*e+10*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height2 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height2 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]

private theorem odd_valid5 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 27*tau≤25*wf-135266202+42*n₀+32*n₁-16*n₃+16*e+10*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height3 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height3 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]

private theorem odd_valid6 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 27*tau≤25*wf-135266202+42*n₀+32*n₁-16*n₃+16*e+10*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height4 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height4 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]

private theorem odd_valid7 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 27*tau≤25*wf-135266202+42*n₀+32*n₁-16*n₃+16*e+10*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height5 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height5 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]

theorem pass_of_odd_tax {q : ℕ} (hq : q=1 ∨ q=2) {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 27*tau≤25*wf-135266202+42*n₀+32*n₁-16*n₃+16*e+10*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0) :
    encodedPass q wf n₀ n₁ n₃ e tau := by
  rcases hq with rfl|rfl
  · exact ⟨odd_valid0 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      odd_valid1 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      odd_valid2 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      odd_valid3 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      odd_valid4 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper⟩
  · exact ⟨odd_valid0 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      odd_valid1 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      odd_valid5 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      odd_valid6 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      odd_valid7 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper⟩

/-! ### Regime 2: Zero middle (`D.gj 1 = 0`) with 3-fold simple-root tax (`h4`) -/

private theorem zmid_valid0 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 3*tau≤wf-5242874+2*(g+n₀+n₁+n₃))
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0≤room0 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold room0 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]

private theorem zmid_valid1 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 3*tau≤wf-5242874+2*(g+n₀+n₁+n₃))
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0≤room1 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold room1 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]

private theorem zmid_valid2 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 3*tau≤wf-5242874+2*(g+n₀+n₁+n₃))
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height0 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height0 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]

private theorem zmid_valid3 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 3*tau≤wf-5242874+2*(g+n₀+n₁+n₃))
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height1 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height1 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]

private theorem zmid_valid4 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 3*tau≤wf-5242874+2*(g+n₀+n₁+n₃))
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height2 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height2 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]

private theorem zmid_valid5 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 3*tau≤wf-5242874+2*(g+n₀+n₁+n₃))
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height3 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height3 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]

private theorem zmid_valid6 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 3*tau≤wf-5242874+2*(g+n₀+n₁+n₃))
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height4 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height4 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]

private theorem zmid_valid7 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 3*tau≤wf-5242874+2*(g+n₀+n₁+n₃))
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height5 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height5 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]

theorem pass_of_zero_middle_tax {q : ℕ} (hq : q=1 ∨ q=2) {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 3*tau≤wf-5242874+2*(g+n₀+n₁+n₃))
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0) :
    encodedPass q wf n₀ n₁ n₃ e tau := by
  rcases hq with rfl|rfl
  · exact ⟨zmid_valid0 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      zmid_valid1 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      zmid_valid2 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      zmid_valid3 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      zmid_valid4 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper⟩
  · exact ⟨zmid_valid0 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      zmid_valid1 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      zmid_valid5 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      zmid_valid6 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      zmid_valid7 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper⟩

/-! ### Regime 3: Complement of classic FourthGate (`38797281 ≤ 7*wf + 8*(n₀+n₁)`) with 15-fold tax -/

private theorem nh4_valid0 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (notH4 : 38797281≤7*wf+8*(n₀+n₁))
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0≤room0 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold room0 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]

private theorem nh4_valid1 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (notH4 : 38797281≤7*wf+8*(n₀+n₁))
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0≤room1 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold room1 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]

private theorem nh4_valid2 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (notH4 : 38797281≤7*wf+8*(n₀+n₁))
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height0 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height0 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]

private theorem nh4_valid3 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (notH4 : 38797281≤7*wf+8*(n₀+n₁))
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height1 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height1 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]

private theorem nh4_valid4 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (notH4 : 38797281≤7*wf+8*(n₀+n₁))
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height2 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height2 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]

private theorem nh4_valid5 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (notH4 : 38797281≤7*wf+8*(n₀+n₁))
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height3 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height3 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]

private theorem nh4_valid6 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (notH4 : 38797281≤7*wf+8*(n₀+n₁))
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height4 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height4 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]

private theorem nh4_valid7 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (notH4 : 38797281≤7*wf+8*(n₀+n₁))
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height5 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height5 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper1 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper2 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]
  · unfold upper3 at u; linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, notH4, u, h]

theorem pass_of_not_h4_tax {q : ℕ} (hq : q=1 ∨ q=2) {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5397001≤wf) (wfhi : wf≤5535838) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75001) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (notH4 : 38797281≤7*wf+8*(n₀+n₁))
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0) :
    encodedPass q wf n₀ n₁ n₃ e tau := by
  rcases hq with rfl|rfl
  · exact ⟨nh4_valid0 wflo wfhi z0 z1 z3 ze gl gu charge fit tax notH4 upper,
      nh4_valid1 wflo wfhi z0 z1 z3 ze gl gu charge fit tax notH4 upper,
      nh4_valid2 wflo wfhi z0 z1 z3 ze gl gu charge fit tax notH4 upper,
      nh4_valid3 wflo wfhi z0 z1 z3 ze gl gu charge fit tax notH4 upper,
      nh4_valid4 wflo wfhi z0 z1 z3 ze gl gu charge fit tax notH4 upper⟩
  · exact ⟨nh4_valid0 wflo wfhi z0 z1 z3 ze gl gu charge fit tax notH4 upper,
      nh4_valid1 wflo wfhi z0 z1 z3 ze gl gu charge fit tax notH4 upper,
      nh4_valid5 wflo wfhi z0 z1 z3 ze gl gu charge fit tax notH4 upper,
      nh4_valid6 wflo wfhi z0 z1 z3 ze gl gu charge fit tax notH4 upper,
      nh4_valid7 wflo wfhi z0 z1 z3 ze gl gu charge fit tax notH4 upper⟩

end ProximityPrize.SubmissionBinaryLower.B6412PureTiltBounds
