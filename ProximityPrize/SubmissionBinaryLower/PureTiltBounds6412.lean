import ProximityPrize.SubmissionBinaryLower.BandCollarGeometry6411
import ProximityPrize.SubmissionBinaryLower.Native6407Caps
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412PureTiltBounds
open B6411BandCollar B6407IntFarkas
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

def room0 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := 751537452-1072*t-1380*n₀-1380*n₁-1380*e-1855*tau
def room1 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := 751537453-1073*t-1380*n₀-1380*n₁-1380*e-1854*tau
def height0 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -168649512283520088441+931181063378945*t+6646662729919054*n₀+1626259868471828*n₁+3450004275060790*n₃+159854853230*e-516128512396615*tau
def height1 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -168402385726498636431+930196620719255*t+6643711710240594*n₀+1624975436717558*n₁+3451769405657040*n₃+243091474880*e-516165717067300*tau
def height2 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -168525697124897857561+930223969696330*t+6643794811018494*n₀+1625058537495458*n₁+3451769405657040*n₃+326192252780*e-516091247507975*tau
def height3 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -337299024006907763697+1862362123653636*t+13293325437681506*n₀+3252519731522792*n₁+6900008538622010*n₃+319709706460*e-1032257023072717*tau
def height4 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -336804770892864859677+1860393238334256*t+13287423398324586*n₀+3249950868014252*n₁+6903538799814510*n₃+486182949760*e-1032331432414087*tau
def height5 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -337051393689663301937+1860447936288406*t+13287589599880386*n₀+3250117069570052*n₁+6903538799814510*n₃+652384505560*e-1032182493295437*tau

def encodedPass (q : ℕ) (wf n₀ n₁ n₃ e tau : ℤ) : Prop :=
  let t := wf-5242874
  0≤room0 t n₀ n₁ n₃ e tau ∧ 0≤room1 t n₀ n₁ n₃ e tau ∧
    0<(if q=1 then height0 t n₀ n₁ n₃ e tau else height3 t n₀ n₁ n₃ e tau) ∧
    0<(if q=1 then height1 t n₀ n₁ n₃ e tau else height4 t n₀ n₁ n₃ e tau) ∧
    0<(if q=1 then height2 t n₀ n₁ n₃ e tau else height5 t n₀ n₁ n₃ e tau)

private theorem valid0 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5420101≤wf) (wfhi : wf≤5528231) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ce : 0≤e) (ct : 0≤tau) (gl : 20972≤g) (gu : g≤32799)
    (charge : e+3*n₃≤63426) (fit : 3*1481627+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0≤room0 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  have f : room0 (wf-5242874) n₀ n₁ n₃ e tau+1≤0 := by omega
  unfold room0 at f
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, f]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, f]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, f]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, f]

private theorem valid1 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5420101≤wf) (wfhi : wf≤5528231) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ce : 0≤e) (ct : 0≤tau) (gl : 20972≤g) (gu : g≤32799)
    (charge : e+3*n₃≤63426) (fit : 3*1481627+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0≤room1 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  have f : room1 (wf-5242874) n₀ n₁ n₃ e tau+1≤0 := by omega
  unfold room1 at f
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, f]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, f]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, f]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, f]

private theorem valid2 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5420101≤wf) (wfhi : wf≤5528231) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ce : 0≤e) (ct : 0≤tau) (gl : 20972≤g) (gu : g≤32799)
    (charge : e+3*n₃≤63426) (fit : 3*1481627+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height0 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height0 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]

private theorem valid3 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5420101≤wf) (wfhi : wf≤5528231) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ce : 0≤e) (ct : 0≤tau) (gl : 20972≤g) (gu : g≤32799)
    (charge : e+3*n₃≤63426) (fit : 3*1481627+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height1 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height1 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]

private theorem valid4 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5420101≤wf) (wfhi : wf≤5528231) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ce : 0≤e) (ct : 0≤tau) (gl : 20972≤g) (gu : g≤32799)
    (charge : e+3*n₃≤63426) (fit : 3*1481627+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height2 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height2 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]

private theorem valid5 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5420101≤wf) (wfhi : wf≤5528231) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ce : 0≤e) (ct : 0≤tau) (gl : 20972≤g) (gu : g≤32799)
    (charge : e+3*n₃≤63426) (fit : 3*1481627+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height3 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height3 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]

private theorem valid6 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5420101≤wf) (wfhi : wf≤5528231) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ce : 0≤e) (ct : 0≤tau) (gl : 20972≤g) (gu : g≤32799)
    (charge : e+3*n₃≤63426) (fit : 3*1481627+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height4 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height4 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]

private theorem valid7 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5420101≤wf) (wfhi : wf≤5528231) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ce : 0≤e) (ct : 0≤tau) (gl : 20972≤g) (gu : g≤32799)
    (charge : e+3*n₃≤63426) (fit : 3*1481627+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height5 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height5 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wflo, wfhi, z0, z1, z3, ce, ct, gl, gu, charge, fit, tax, u, h]

theorem pass_of_tax {q : ℕ} (hq : q=1 ∨ q=2) {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5420101≤wf) (wfhi : wf≤5528231) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ce : 0≤e) (ct : 0≤tau) (gl : 20972≤g) (gu : g≤32799)
    (charge : e+3*n₃≤63426) (fit : 3*1481627+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : encodedPass q wf n₀ n₁ n₃ e tau := by
  rcases hq with rfl|rfl
  · simp only [encodedPass, ite_eq_left rfl]
    exact ⟨valid0 wflo wfhi z0 z1 z3 ce ct gl gu charge fit tax upper,
      valid1 wflo wfhi z0 z1 z3 ce ct gl gu charge fit tax upper,
      valid2 wflo wfhi z0 z1 z3 ce ct gl gu charge fit tax upper,
      valid3 wflo wfhi z0 z1 z3 ce ct gl gu charge fit tax upper,
      valid4 wflo wfhi z0 z1 z3 ce ct gl gu charge fit tax upper⟩
  · simp only [encodedPass, if_neg (by decide : ¬(2:ℕ)=1)]
    exact ⟨valid0 wflo wfhi z0 z1 z3 ce ct gl gu charge fit tax upper,
      valid1 wflo wfhi z0 z1 z3 ce ct gl gu charge fit tax upper,
      valid5 wflo wfhi z0 z1 z3 ce ct gl gu charge fit tax upper,
      valid6 wflo wfhi z0 z1 z3 ce ct gl gu charge fit tax upper,
      valid7 wflo wfhi z0 z1 z3 ce ct gl gu charge fit tax upper⟩


end ProximityPrize.SubmissionBinaryLower.B6412PureTiltBounds
