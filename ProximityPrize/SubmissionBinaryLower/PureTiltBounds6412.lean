import ProximityPrize.SubmissionBinaryLower.BandCollarGeometry6411
import ProximityPrize.SubmissionBinaryLower.Native6407Caps
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412PureTiltBounds
open B6411BandCollar B6407IntFarkas
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

def room0 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := 283879389-440*t-552*n₀-552*n₁-312*e-720*tau
def room1 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := 283879390-441*t-552*n₀-552*n₁-312*e-719*tau
def height0 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -4647991344856188192+23889555108440*t+188927941569760*n₀+43402263536184*n₁+116476553811924*n₃+10008846129364*e-15031979092560*tau
def height1 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -4630449547829315822+23822800045415*t+188727953800870*n₀+43314579962934*n₁+116594794682784*n₃+9972670724224*e-15034151844960*tau
def height2 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -4637586221444977622+23824618973015*t+188732961544870*n₀+43319587706934*n₁+116594794682784*n₃+9975501188224*e-15029797268160*tau
def height3 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -9295982610321957114+47779109804885*t+377855879881790*n₀+86804526324062*n₁+232953105615780*n₃+20017692086168*e-30063957925920*tau
def height4 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -9260899016268212374+47645599678835*t+377455904344010*n₀+86629159177562*n₁+233189587357500*n₃+19945341275888*e-30068303430720*tau
def height5 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -9275172363499535974+47649237534035*t+377465919832010*n₀+86639174665562*n₁+233189587357500*n₃+19951002203888*e-30059594277120*tau

def encodedPass (q : ℕ) (wf n₀ n₁ n₃ e tau : ℤ) : Prop :=
  let t := wf-5242874
  0≤room0 t n₀ n₁ n₃ e tau ∧ 0≤room1 t n₀ n₁ n₃ e tau ∧
    0<(if q=1 then height0 t n₀ n₁ n₃ e tau else height3 t n₀ n₁ n₃ e tau) ∧
    0<(if q=1 then height1 t n₀ n₁ n₃ e tau else height4 t n₀ n₁ n₃ e tau) ∧
    0<(if q=1 then height2 t n₀ n₁ n₃ e tau else height5 t n₀ n₁ n₃ e tau)

private theorem valid0 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5405001≤wf) (wfhi : wf≤5533652) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤71152) (fit : 3*1481466+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0≤room0 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  have f : room0 (wf-5242874) n₀ n₁ n₃ e tau+1≤0 := by omega
  unfold room0 at f
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, f]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, f]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, f]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, f]

private theorem valid1 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5405001≤wf) (wfhi : wf≤5533652) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤71152) (fit : 3*1481466+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0≤room1 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  have f : room1 (wf-5242874) n₀ n₁ n₃ e tau+1≤0 := by omega
  unfold room1 at f
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, f]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, f]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, f]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, f]

private theorem valid2 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5405001≤wf) (wfhi : wf≤5533652) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤71152) (fit : 3*1481466+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height0 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height0 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]

private theorem valid3 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5405001≤wf) (wfhi : wf≤5533652) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤71152) (fit : 3*1481466+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height1 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height1 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]

private theorem valid4 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5405001≤wf) (wfhi : wf≤5533652) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤71152) (fit : 3*1481466+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height2 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height2 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]

private theorem valid5 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5405001≤wf) (wfhi : wf≤5533652) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤71152) (fit : 3*1481466+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height3 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height3 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]

private theorem valid6 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5405001≤wf) (wfhi : wf≤5533652) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤71152) (fit : 3*1481466+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height4 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height4 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]

private theorem valid7 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5405001≤wf) (wfhi : wf≤5533652) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤71152) (fit : 3*1481466+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height5 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height5 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, tax, u, h]

theorem pass_of_tax {q : ℕ} (hq : q=1 ∨ q=2) {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5405001≤wf) (wfhi : wf≤5533652) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤71152) (fit : 3*1481466+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0) :
    encodedPass q wf n₀ n₁ n₃ e tau := by
  rcases hq with rfl|rfl
  · exact ⟨valid0 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      valid1 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      valid2 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      valid3 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      valid4 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper⟩
  · exact ⟨valid0 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      valid1 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      valid5 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      valid6 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      valid7 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper⟩

end ProximityPrize.SubmissionBinaryLower.B6412PureTiltBounds
