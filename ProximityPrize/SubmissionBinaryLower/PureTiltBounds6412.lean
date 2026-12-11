import ProximityPrize.SubmissionBinaryLower.BandCollarGeometry6411
import ProximityPrize.SubmissionBinaryLower.Native6407Caps
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412PureTiltBounds
open B6411BandCollar B6407IntFarkas
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

def room0 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := 320791279-512*t-640*n₀-640*n₁-640*e-896*tau
def room1 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := 320791280-513*t-640*n₀-640*n₁-640*e-895*tau
def height0 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -3246683439382346992+33386409907014*t+317607724390588*n₀+64392253503804*n₁+203408914493188*n₃+14655599040*e-28898847865216*tau
def height1 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -3226138293580208902+33289985919144*t+317316313129398*n₀+64267554273974*n₁+203579994860688*n₃+23674903040*e-28903036902656*tau
def height2 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -3239437557143430342+33292990113064*t+317325304668598*n₀+64276545813174*n₁+203579994860688*n₃+32666442240*e-28894644778496*tau
def height3 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -6493366834400659786+66772819350210*t+635215444369526*n₀+128784506113270*n₁+406817826161420*n₃+29311198080*e-57797695329024*tau
def height4 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -6452276542796383606+66579971374470*t+634632621847146*n₀+128535107653610*n₁+407159986896420*n₃+47349806080*e-57806073403904*tau
def height5 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -6478875069922826486+66585979762310*t+634650604925546*n₀+128553090732010*n₁+407159986896420*n₃+65332884480*e-57789289155584*tau

def encodedPass (q : ℕ) (wf n₀ n₁ n₃ e tau : ℤ) : Prop :=
  let t := wf-5242874
  0≤room0 t n₀ n₁ n₃ e tau ∧ 0≤room1 t n₀ n₁ n₃ e tau ∧
    0<(if q=1 then height0 t n₀ n₁ n₃ e tau else height3 t n₀ n₁ n₃ e tau) ∧
    0<(if q=1 then height1 t n₀ n₁ n₃ e tau else height4 t n₀ n₁ n₃ e tau) ∧
    0<(if q=1 then height2 t n₀ n₁ n₃ e tau else height5 t n₀ n₁ n₃ e tau)

private theorem valid0 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5454043≤wf) (wfhi : wf≤5519477) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤26999)
    (charge : e+3*n₃≤47821) (fit : 3*1481948+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0≤room0 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  have f : room0 (wf-5242874) n₀ n₁ n₃ e tau+1≤0 := by omega
  unfold room0 at f
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, z0, z3, gu, charge, tax, u, f]
  · unfold upper1 at u
    linarith only [wflo, z0, z3, gu, charge, tax, u, f]
  · unfold upper2 at u
    linarith only [wflo, z0, z3, gu, charge, tax, u, f]
  · unfold upper3 at u
    linarith only [wflo, z0, z3, gu, charge, tax, u, f]

private theorem valid1 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5454043≤wf) (wfhi : wf≤5519477) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤26999)
    (charge : e+3*n₃≤47821) (fit : 3*1481948+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0≤room1 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  have f : room1 (wf-5242874) n₀ n₁ n₃ e tau+1≤0 := by omega
  unfold room1 at f
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wflo, z0, z3, gu, charge, tax, u, f]
  · unfold upper1 at u
    linarith only [wflo, z0, z3, gu, charge, tax, u, f]
  · unfold upper2 at u
    linarith only [wflo, z0, z3, gu, charge, tax, u, f]
  · unfold upper3 at u
    linarith only [wflo, z0, z3, gu, charge, tax, u, f]

private theorem valid2 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5454043≤wf) (wfhi : wf≤5519477) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤26999)
    (charge : e+3*n₃≤47821) (fit : 3*1481948+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height0 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height0 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]

private theorem valid3 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5454043≤wf) (wfhi : wf≤5519477) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤26999)
    (charge : e+3*n₃≤47821) (fit : 3*1481948+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height1 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height1 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]

private theorem valid4 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5454043≤wf) (wfhi : wf≤5519477) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤26999)
    (charge : e+3*n₃≤47821) (fit : 3*1481948+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height2 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height2 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]

private theorem valid5 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5454043≤wf) (wfhi : wf≤5519477) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤26999)
    (charge : e+3*n₃≤47821) (fit : 3*1481948+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height3 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height3 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]

private theorem valid6 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5454043≤wf) (wfhi : wf≤5519477) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤26999)
    (charge : e+3*n₃≤47821) (fit : 3*1481948+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height4 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height4 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]

private theorem valid7 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5454043≤wf) (wfhi : wf≤5519477) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤26999)
    (charge : e+3*n₃≤47821) (fit : 3*1481948+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0<height5 (wf-5242874) n₀ n₁ n₃ e tau := by
  by_contra! h
  unfold height5 at h
  rcases upper with u|u|u|u
  · unfold upper0 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]
  · unfold upper1 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]
  · unfold upper2 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]
  · unfold upper3 at u
    linarith only [wfhi, z0, z1, z3, charge, fit, tax, u, h]

theorem pass_of_tax {q : ℕ} (hq : q=1 ∨ q=2) {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5454043≤wf) (wfhi : wf≤5519477) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤26999)
    (charge : e+3*n₃≤47821) (fit : 3*1481948+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : encodedPass q wf n₀ n₁ n₃ e tau := by
  rcases hq with rfl|rfl
  · simp only [encodedPass, if_pos rfl]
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

#print axioms pass_of_tax

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true,108,1330658079,485,1079,432294,1255961248,1330696546*q,0,0⟩

theorem priced_check (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 2048 9584 10084097151 21105279 q (72035840*q)
      (90502475962130480*q) (priceWitness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

#print axioms priced_check
end ProximityPrize.SubmissionBinaryLower.B6412PureTiltBounds
