import ProximityPrize.SubmissionBinaryLower.BandCollarGeometry6411
import ProximityPrize.SubmissionBinaryLower.Native6407Caps
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412PureTiltBounds
open B6411BandCollar B6407IntFarkas
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

def room0 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := 336211183-512*t-648*n₀-648*n₁-648*e-896*tau
def room1 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := 336211184-513*t-648*n₀-648*n₁-648*e-895*tau
def height0 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -4183509638736064240+33386409907014*t+317607886564888*n₀+64392415678104*n₁+204209081718348*n₃+14817773340*e-28898847865216*tau
def height1 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -4163455955157147910+33289985919144*t+317316587999638*n₀+64267829144214*n₁+204380960242368*n₃+23949773280*e-28903036902656*tau
def height2 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -4176971857269238470+33292990113064*t+317325691933078*n₀+64276933077654*n₁+204380960242368*n₃+33053706720*e-28894644778496*tau
def height3 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -8367019220100973386+66772819350210*t+635215768718126*n₀+128784830461870*n₁+408418160600628*n₃+29635546680*e-57797695329024*tau
def height4 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -8326911852943140726+66579971374470*t+634633171587626*n₀+128535657394090*n₁+408761917648668*n₃+47899546560*e-57806073403904*tau
def height5 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -8353943657167321846+66585979762310*t+634651379454506*n₀+128553865260970*n₁+408761917648668*n₃+66107413440*e-57789289155584*tau

def encodedPass (q : ℕ) (wf n₀ n₁ n₃ e tau : ℤ) : Prop :=
  let t := wf-5242874
  0≤room0 t n₀ n₁ n₃ e tau ∧ 0≤room1 t n₀ n₁ n₃ e tau ∧
    0<(if q=1 then height0 t n₀ n₁ n₃ e tau else height3 t n₀ n₁ n₃ e tau) ∧
    0<(if q=1 then height1 t n₀ n₁ n₃ e tau else height4 t n₀ n₁ n₃ e tau) ∧
    0<(if q=1 then height2 t n₀ n₁ n₃ e tau else height5 t n₀ n₁ n₃ e tau)

private theorem valid0 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5427001≤wf) (wfhi : wf≤5526049) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤31999)
    (charge : e+3*n₃≤59538) (fit : 3*1481707+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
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
    (wflo : 5427001≤wf) (wfhi : wf≤5526049) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤31999)
    (charge : e+3*n₃≤59538) (fit : 3*1481707+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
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
    (wflo : 5427001≤wf) (wfhi : wf≤5526049) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤31999)
    (charge : e+3*n₃≤59538) (fit : 3*1481707+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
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
    (wflo : 5427001≤wf) (wfhi : wf≤5526049) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤31999)
    (charge : e+3*n₃≤59538) (fit : 3*1481707+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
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
    (wflo : 5427001≤wf) (wfhi : wf≤5526049) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤31999)
    (charge : e+3*n₃≤59538) (fit : 3*1481707+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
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
    (wflo : 5427001≤wf) (wfhi : wf≤5526049) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤31999)
    (charge : e+3*n₃≤59538) (fit : 3*1481707+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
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
    (wflo : 5427001≤wf) (wfhi : wf≤5526049) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤31999)
    (charge : e+3*n₃≤59538) (fit : 3*1481707+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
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
    (wflo : 5427001≤wf) (wfhi : wf≤5526049) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤31999)
    (charge : e+3*n₃≤59538) (fit : 3*1481707+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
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
    (wflo : 5427001≤wf) (wfhi : wf≤5526049) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤31999)
    (charge : e+3*n₃≤59538) (fit : 3*1481707+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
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
