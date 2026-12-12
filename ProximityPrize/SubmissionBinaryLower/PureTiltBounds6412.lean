import ProximityPrize.SubmissionBinaryLower.BandCollarGeometry6411
import ProximityPrize.SubmissionBinaryLower.Native6407Caps
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412PureTiltBounds
open B6411BandCollar B6407IntFarkas
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

def room0 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := 329012965-512*t-640*n₀-640*n₁-392*e-896*tau
def room1 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := 329012966-513*t-640*n₀-640*n₁-392*e-895*tau
def height0 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -4751478432834890708+33110316910004*t+317607657347388*n₀+64392186460604*n₁+202948085814788*n₃+8983231355824*e-28898851879296*tau
def height1 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -4731186402134825878+33014053709159*t+317316245974198*n₀+64267487118774*n₁+203118965478288*n₃+8940562996664*e-28903040916736*tau
def height2 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -4744601174466733398+33017057903079*t+317325237513398*n₀+64276478657974*n₁+203118965478288*n₃+8946070314424*e-28894648792576*tau
def height3 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -9502956800403313626+66220633360025*t+635215310283126*n₀+128784372026870*n₁+405896168811020*n₃+17966462586904*e-57797703357184*tau
def height4 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -9462372739003183966+66028106958335*t+634632487536746*n₀+128534973343210*n₁+406237928138020*n₃+17881125868584*e-57806081432064*tau
def height5 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -9489202283666999006+66034115346175*t+634650470615146*n₀+128552956421610*n₁+406237928138020*n₃+17892140504104*e-57789297183744*tau

def encodedPass (q : ℕ) (wf n₀ n₁ n₃ e tau : ℤ) : Prop :=
  let t := wf-5242874
  0≤room0 t n₀ n₁ n₃ e tau ∧ 0≤room1 t n₀ n₁ n₃ e tau ∧
    0<(if q=1 then height0 t n₀ n₁ n₃ e tau else height3 t n₀ n₁ n₃ e tau) ∧
    0<(if q=1 then height1 t n₀ n₁ n₃ e tau else height4 t n₀ n₁ n₃ e tau) ∧
    0<(if q=1 then height2 t n₀ n₁ n₃ e tau else height5 t n₀ n₁ n₃ e tau)

private theorem valid0 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5416601≤wf) (wfhi : wf≤5530446) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤33499)
    (charge : e+3*n₃≤67270) (fit : 3*1481546+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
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
    (wflo : 5416601≤wf) (wfhi : wf≤5530446) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤33499)
    (charge : e+3*n₃≤67270) (fit : 3*1481546+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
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
    (wflo : 5416601≤wf) (wfhi : wf≤5530446) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤33499)
    (charge : e+3*n₃≤67270) (fit : 3*1481546+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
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
    (wflo : 5416601≤wf) (wfhi : wf≤5530446) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤33499)
    (charge : e+3*n₃≤67270) (fit : 3*1481546+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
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
    (wflo : 5416601≤wf) (wfhi : wf≤5530446) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤33499)
    (charge : e+3*n₃≤67270) (fit : 3*1481546+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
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
    (wflo : 5416601≤wf) (wfhi : wf≤5530446) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤33499)
    (charge : e+3*n₃≤67270) (fit : 3*1481546+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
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
    (wflo : 5416601≤wf) (wfhi : wf≤5530446) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤33499)
    (charge : e+3*n₃≤67270) (fit : 3*1481546+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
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
    (wflo : 5416601≤wf) (wfhi : wf≤5530446) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤33499)
    (charge : e+3*n₃≤67270) (fit : 3*1481546+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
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
    (wflo : 5416601≤wf) (wfhi : wf≤5530446) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (gu : g≤33499)
    (charge : e+3*n₃≤67270) (fit : 3*1481546+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g)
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
