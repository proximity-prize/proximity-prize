import ProximityPrize.SubmissionBinaryLower.BandCollarGeometry6411
import ProximityPrize.SubmissionBinaryLower.Native6407Caps
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412PureTiltBounds
open B6411BandCollar B6407IntFarkas
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

def room0 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := 286696069-452*t-552*n₀-552*n₁-312*e-720*tau
def room1 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := 286696070-453*t-552*n₀-552*n₁-312*e-719*tau
def height0 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -3195218553964979232+17700256540376*t+174559593737288*n₀+35456798693012*n₁+126713056639864*n₃+10008846129364*e-15031979092560*tau
def height1 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -3177250390382729862+17631685013051*t+174352932102038*n₀+35366318502302*n₁+126833347114504*n₃+9972670724224*e-15034151844960*tau
def height2 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -3184412616919351662+17633612804651*t+174357939846038*n₀+35371326246302*n₁+126833347114504*n₃+9975501188224*e-15029797268160*tau
def height3 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -6390437053588274434+35400512775473*t+349119184464574*n₀+70913596774710*n₁+253426111095164*n₃+20017692086168*e-30063957925920*tau
def height4 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -6354500726423775694+35263369720823*t+348705861194074*n₀+70732636393290*n₁+253666692044444*n₃+19945341275888*e-30068303430720*tau
def height5 (t n₀ n₁ n₃ e tau : ℤ) : ℤ := -6368825179497019294+35267225304023*t+348715876682074*n₀+70742651881290*n₁+253666692044444*n₃+19951002203888*e-30059594277120*tau

def encodedPass (q : ℕ) (wf n₀ n₁ n₃ e tau : ℤ) : Prop :=
  let t := wf-5242874
  0≤room0 t n₀ n₁ n₃ e tau ∧ 0≤room1 t n₀ n₁ n₃ e tau ∧
    0<(if q=1 then height0 t n₀ n₁ n₃ e tau else height3 t n₀ n₁ n₃ e tau) ∧
    0<(if q=1 then height1 t n₀ n₁ n₃ e tau else height4 t n₀ n₁ n₃ e tau) ∧
    0<(if q=1 then height2 t n₀ n₁ n₃ e tau else height5 t n₀ n₁ n₃ e tau)

def TiltTax (wf n₀ n₁ n₃ e tau g : ℤ) : Prop :=
  27*tau≤2*(9*wf-25*1048575+5-11*2097152+11*n₀+10*n₁-18*n₃)+
    7*(wf-5242874)+10*g+20*n₀+12*n₁+16*e+20*n₃ ∨
  3*tau≤wf-5242874+2*(g+n₀+n₁+n₃+e)

private theorem valid0 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5405001≤wf) (wfhi : wf≤5535847) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75002) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : TiltTax wf n₀ n₁ n₃ e tau g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0≤room0 (wf-5242874) n₀ n₁ n₃ e tau := by
  unfold room0
  rcases tax with t|t <;>
    rcases upper with u|u|u|u <;>
    simp only [upper0,upper1,upper2,upper3] at u <;>
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, t, u]

private theorem valid1 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5405001≤wf) (wfhi : wf≤5535847) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75002) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : TiltTax wf n₀ n₁ n₃ e tau g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : 0≤room1 (wf-5242874) n₀ n₁ n₃ e tau := by
  unfold room1
  rcases tax with t|t <;>
    rcases upper with u|u|u|u <;>
    simp only [upper0,upper1,upper2,upper3] at u <;>
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, t, u]

private theorem valid2 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5405001≤wf) (wfhi : wf≤5535847) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75002) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : TiltTax wf n₀ n₁ n₃ e tau g)
    : 0<height0 (wf-5242874) n₀ n₁ n₃ e tau := by
  unfold height0
  rcases tax with t|t <;>
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, t]

private theorem valid3 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5405001≤wf) (wfhi : wf≤5535847) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75002) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : TiltTax wf n₀ n₁ n₃ e tau g)
    : 0<height1 (wf-5242874) n₀ n₁ n₃ e tau := by
  unfold height1
  rcases tax with t|t <;>
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, t]

private theorem valid4 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5405001≤wf) (wfhi : wf≤5535847) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75002) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : TiltTax wf n₀ n₁ n₃ e tau g)
    : 0<height2 (wf-5242874) n₀ n₁ n₃ e tau := by
  unfold height2
  rcases tax with t|t <;>
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, t]

private theorem valid5 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5405001≤wf) (wfhi : wf≤5535847) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75002) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : TiltTax wf n₀ n₁ n₃ e tau g)
    : 0<height3 (wf-5242874) n₀ n₁ n₃ e tau := by
  unfold height3
  rcases tax with t|t <;>
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, t]

private theorem valid6 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5405001≤wf) (wfhi : wf≤5535847) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75002) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : TiltTax wf n₀ n₁ n₃ e tau g)
    : 0<height4 (wf-5242874) n₀ n₁ n₃ e tau := by
  unfold height4
  rcases tax with t|t <;>
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, t]

private theorem valid7 {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5405001≤wf) (wfhi : wf≤5535847) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75002) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃) (tax : TiltTax wf n₀ n₁ n₃ e tau g)
    : 0<height5 (wf-5242874) n₀ n₁ n₃ e tau := by
  unfold height5
  rcases tax with t|t <;>
    linarith only [wflo, wfhi, z0, z1, z3, ze, gl, gu, charge, fit, t]

theorem pass_of_tax {q : ℕ} (hq : q=1 ∨ q=2) {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5405001≤wf) (wfhi : wf≤5535847) (z0 : 0≤n₀)
    (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (gl : 20972≤g) (gu : g≤34999)
    (charge : e+3*n₃≤75002) (fit : 3*1481386+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (tax : TiltTax wf n₀ n₁ n₃ e tau g)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0) :
    encodedPass q wf n₀ n₁ n₃ e tau := by
  rcases hq with rfl|rfl
  · exact ⟨valid0 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      valid1 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      valid2 wflo wfhi z0 z1 z3 ze gl gu charge fit tax,
      valid3 wflo wfhi z0 z1 z3 ze gl gu charge fit tax,
      valid4 wflo wfhi z0 z1 z3 ze gl gu charge fit tax⟩
  · exact ⟨valid0 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      valid1 wflo wfhi z0 z1 z3 ze gl gu charge fit tax upper,
      valid5 wflo wfhi z0 z1 z3 ze gl gu charge fit tax,
      valid6 wflo wfhi z0 z1 z3 ze gl gu charge fit tax,
      valid7 wflo wfhi z0 z1 z3 ze gl gu charge fit tax⟩

end ProximityPrize.SubmissionBinaryLower.B6412PureTiltBounds
