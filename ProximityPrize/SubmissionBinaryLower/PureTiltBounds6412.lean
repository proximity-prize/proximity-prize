import ProximityPrize.SubmissionBinaryLower.BandCollarGeometry6411
import ProximityPrize.SubmissionBinaryLower.Native6407Caps
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412PureTiltBounds
open B6411BandCollar B6407IntFarkas
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

def room0 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := 335760607-512*t-640*n₀-640*n₁-560*e-896*tau
def room1 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := 335760608-513*t-640*n₀-640*n₁-560*e-895*tau
def height0 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -4406488702735139432+32944661093390*t+317607617152188*n₀+64392146265404*n₁+202671588607748*n₃+4808932704800*e-28898854287744*tau
def height1 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -4386009267659187622+32848494364760*t+317316205711798*n₀+64267446856374*n₁+202842347848848*n₃+4804925739600*e-28903043325184*tau
def height2 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -4399518839502892902+32851498558680*t+317325197250998*n₀+64276438395574*n₁+202842347848848*n₃+4812793336400*e-28894651201024*tau
def height3 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -8812977344994323370+65889321729098*t+635215229892726*n₀+128784291636470*n₁+405343174400780*n₃+9617865342960*e-57797708174080*tau
def height4 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -8772018474842419750+65696988271838*t+634632407011946*n₀+128534892818410*n₁+405684692882980*n₃+9609851412560*e-57806086248960*tau
def height5 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -8799037618529830310+65702996659678*t+634650390090346*n₀+128552875896810*n₁+405684692882980*n₃+9625586606160*e-57789302000640*tau

def encodedPass (q : ℕ) (wf n₀ n₁ n₃ e tau : ℤ) : Prop :=
  let t := wf-5242874
  0≤room0 t n₀ n₁ n₃ e tau ∧ 0≤room1 t n₀ n₁ n₃ e tau ∧
    0<(if q=1 then height0 t n₀ n₁ n₃ e tau else height3 t n₀ n₁ n₃ e tau) ∧
    0<(if q=1 then height1 t n₀ n₁ n₃ e tau else height4 t n₀ n₁ n₃ e tau) ∧
    0<(if q=1 then height2 t n₀ n₁ n₃ e tau else height5 t n₀ n₁ n₃ e tau)

private theorem valid0 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5422501≤wf) (wfhi : wf≤5528233) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤32499)
    (charge : e+3*n₃≤63358) (fit : 3*1481627+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0≤room0 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  have f : room0 (wf-5242874) n₀ n₁ n₃ e tau+1≤0 := by omega
  unfold room0 at f
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, f]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, f]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, f]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, f]

private theorem valid1 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5422501≤wf) (wfhi : wf≤5528233) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤32499)
    (charge : e+3*n₃≤63358) (fit : 3*1481627+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0≤room1 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  have f : room1 (wf-5242874) n₀ n₁ n₃ e tau+1≤0 := by omega
  unfold room1 at f
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, f]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, f]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, f]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, f]

private theorem valid2 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5422501≤wf) (wfhi : wf≤5528233) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤32499)
    (charge : e+3*n₃≤63358) (fit : 3*1481627+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height0 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height0 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]

private theorem valid3 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5422501≤wf) (wfhi : wf≤5528233) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤32499)
    (charge : e+3*n₃≤63358) (fit : 3*1481627+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height1 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height1 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]

private theorem valid4 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5422501≤wf) (wfhi : wf≤5528233) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤32499)
    (charge : e+3*n₃≤63358) (fit : 3*1481627+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height2 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height2 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]

private theorem valid5 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5422501≤wf) (wfhi : wf≤5528233) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤32499)
    (charge : e+3*n₃≤63358) (fit : 3*1481627+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height3 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height3 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]

private theorem valid6 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5422501≤wf) (wfhi : wf≤5528233) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤32499)
    (charge : e+3*n₃≤63358) (fit : 3*1481627+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height4 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height4 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]

private theorem valid7 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5422501≤wf) (wfhi : wf≤5528233) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤32499)
    (charge : e+3*n₃≤63358) (fit : 3*1481627+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height5 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height5 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, gu, charge, fit, tax, u, h]

theorem pass_of_tax {q : ℕ} (hq : q=1 ∨ q=2) {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5422501≤wf) (wfhi : wf≤5528233) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤32499)
    (charge : e+3*n₃≤63358) (fit : 3*1481627+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : encodedPass q wf n₀ n₁ n₃ e tau := by
  rcases hq with rfl|rfl
  · simp only [encodedPass, ite_eq_left rfl]
    exact ⟨valid0 wflo wfhi z0 z1 z3 gu charge fit tax upper,
      valid1 wflo wfhi z0 z1 z3 gu charge fit tax upper,
      valid2 wflo wfhi z0 z1 z3 gu charge fit tax upper,
      valid3 wflo wfhi z0 z1 z3 gu charge fit tax upper,
      valid4 wflo wfhi z0 z1 z3 gu charge fit tax upper⟩
  · simp only [encodedPass, if_neg (by decide : ¬(2:ℕ)=1)]
    exact ⟨valid0 wflo wfhi z0 z1 z3 gu charge fit tax upper,
      valid1 wflo wfhi z0 z1 z3 gu charge fit tax upper,
      valid5 wflo wfhi z0 z1 z3 gu charge fit tax upper,
      valid6 wflo wfhi z0 z1 z3 gu charge fit tax upper,
      valid7 wflo wfhi z0 z1 z3 gu charge fit tax upper⟩


end ProximityPrize.SubmissionBinaryLower.B6412PureTiltBounds
