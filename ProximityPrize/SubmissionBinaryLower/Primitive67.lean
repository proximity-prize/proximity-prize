import ProximityPrize.SubmissionBinaryLower.Squeeze67
import ProximityPrize.SubmissionBinaryLower.Unit67
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial B6444Field
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

private theorem lower67 {m:ℕ} {a:F[X]} {x:F} (u:a.eval x=0) (d:a.natDegree≤m):
 ∃r:F[X],a=(Polynomial.X-C x)*r ∧ r.natDegree≤m-1 ∧ (a≠0→0<m):=by
 obtain ⟨r,e⟩:=dvd_iff_isRoot.mpr (show a.IsRoot x from u)
 refine ⟨r,e,?_⟩
 by_cases zr:r=0
 ·simp [zr] at e
  simp [zr,e]
 rw[e,natDegree_mul (X_sub_C_ne_zero x) zr,natDegree_X_sub_C] at d
 exact ⟨by omega,fun _=>by omega⟩

theorem primitive67 [IsAlgClosed F] [PerfectRing F 2] (η:BF64 →+* F)
 {e p a b c d f g:F[X]} {m:ℕ}
 (cp:IsCoprime e p) (en:e≠0) (top:246≤max p.natDegree e.natDegree)
 (dp:p.natDegree≤269) (de:e.natDegree≤269) (dm:m≤22)
 (da:a.natDegree≤m) (db:b.natDegree≤m) (dc:c.natDegree≤m)
 (dd:d.natDegree≤m) (df:f.natDegree≤m) (dg:g.natDegree≤m)
 (nz:a≠0∨b≠0∨(c≠0∧e.natDegree≤21))
 (low:(a*p^2+b*p*e+c*e^2)*linear η rowH+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^64*(linear η lowIndex4)^2+b^64*linear η lowIndex4+c^64)=
  e*(linear η rowY*(a^64*(linear η lowIndex4)^2+b^64*linear η lowIndex4+c^64)+
  (d^64*(linear η lowIndex4)^2+f^64*linear η lowIndex4+g^64))):False:=by
 induction m using Nat.strong_induction_on generalizing a b c d f g with
 | ind m ih=>
  by_cases prim:Prim67 a b c d f g
  ·have dl:∀x:F,(derivative (linear η lowIndex4)).eval x≠0:=by
    obtain ⟨r,nr,eq⟩:=derivLow67 η
    intro x;rw[eq,eval_C];exact nr
   obtain ⟨za,zb,hp,dd',df',dg',M,mn,eq,cap⟩:=squeeze67 (shape67 η) (degH67 η) dl
     cp en top dp de (da.trans dm) (db.trans dm) (dc.trans dm) (dd.trans dm) (df.trans dm)
     (dg.trans dm) (nz.imp_right (fun h=> h.imp_right And.left)) prim low high
   obtain ⟨cn,es⟩:c≠0∧e.natDegree≤21:=by simpa only[za,zb,ne_eq,not_true_eq_false,false_or] using nz
   apply unit67 η mn cn en es hp dp dd' df' dg' eq cap
   ·simpa only[za,zb,zero_mul,zero_add] using low
   simpa only[za,zb,zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] using high
  unfold Prim67 at prim
  push Not at prim
  obtain ⟨x,za,zb,zc,zd,zf,zg,_⟩:=prim
  obtain ⟨A,ea,ua,ha⟩:=lower67 za da
  obtain ⟨B,eb,ub,hb⟩:=lower67 zb db
  obtain ⟨C₀,ec,uc,hc⟩:=lower67 zc dc
  obtain ⟨D,ed,ud,_⟩:=lower67 zd dd
  obtain ⟨V,ef,uf,_⟩:=lower67 zf df
  obtain ⟨G,eg,ug,_⟩:=lower67 zg dg
  have pos:0<m:=nz.elim ha (fun h=>h.elim hb (fun t=>hc t.1))
  apply ih (m-1) (by omega) (by omega) ua ub uc ud uf ug
  ·rw[ea,eb,ec] at nz
   exact nz.imp right_ne_zero_of_mul (fun h=>h.imp right_ne_zero_of_mul (fun t=>⟨right_ne_zero_of_mul t.1,t.2⟩))
  ·apply mul_left_cancel₀ (X_sub_C_ne_zero x)
   rw[ea,eb,ec,ed,ef,eg] at low
   linear_combination low
  apply mul_left_cancel₀ (pow_ne_zero 64 (X_sub_C_ne_zero x))
  rw[ea,eb,ec,ed,ef,eg] at high
  simp only[mul_pow] at high
  linear_combination high
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
