import ProximityPrize.SubmissionBinaryLower.Refund73
import ProximityPrize.SubmissionBinaryLower.RoundTollAstra73
import ProximityPrize.SubmissionBinaryLower.RoundToll71
import ProximityPrize.SubmissionBinaryLower.RatioSlack71
import ProximityPrize.SubmissionBinaryLower.MarkAt71
import ProximityPrize.SubmissionBinaryLower.TAsymJet70
import ProximityPrize.SubmissionBinaryLower.TZ3high70
import ProximityPrize.SubmissionBinaryLower.TModThree70
import ProximityPrize.SubmissionBinaryLower.RatioStep70
import ProximityPrize.SubmissionBinaryLower.RatioPoint69
import ProximityPrize.SubmissionBinaryLower.Bypass69
import ProximityPrize.SubmissionBinaryLower.TMoveAt69
import ProximityPrize.SubmissionBinaryLower.OrderBills69
import ProximityPrize.SubmissionBinaryLower.TLongCaps68
import ProximityPrize.SubmissionBinaryLower.TSharp68
import ProximityPrize.SubmissionBinaryLower.TLongCaps69
import ProximityPrize.SubmissionBinaryLower.TLongShort69
import ProximityPrize.SubmissionBinaryLower.TLongArc69
import ProximityPrize.SubmissionBinaryLower.TZHFirst70
import ProximityPrize.SubmissionBinaryLower.TZHLast70
import ProximityPrize.SubmissionBinaryLower.TZ5Locator67
import ProximityPrize.SubmissionBinaryLower.TZ5Plain67
import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.TZ5Log67
import ProximityPrize.SubmissionBinaryLower.TZHFirst64x70
import ProximityPrize.SubmissionBinaryLower.TZThree66
import ProximityPrize.SubmissionBinaryLower.TLocalLong64
import ProximityPrize.SubmissionBinaryLower.TLocalF3std64
import ProximityPrize.SubmissionBinaryLower.JointPair69
import ProximityPrize.SubmissionBinaryLower.TLocalF2Short70
import ProximityPrize.SubmissionBinaryLower.RatioLocal069
import ProximityPrize.SubmissionBinaryLower.TUhstd70
import ProximityPrize.SubmissionBinaryLower.TU3hi70
import ProximityPrize.SubmissionBinaryLower.ThinSite69
import ProximityPrize.SubmissionBinaryLower.TLocalThin369
import ProximityPrize.SubmissionBinaryLower.TU3lo70
import ProximityPrize.SubmissionBinaryLower.EvenCuts47

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.T60
section
set_option maxHeartbeats 6900000
set_option maxRecDepth 7000
private theorem frzhfirst71Cost72 {i b v k r e w g a z u n D y c H:ℤ} {j:ℕ} (mid:Middle69 i v k r e w g a)
 (ft:Frame j 0 i b v k r e w g a z u n D) (hj:5≤j)
 (tw:(e+u)%4≤1) (hb:H=32 ∨ 128≤H) (lower:g≤0∨H≤g) (upper:g≤H∨2*H≤g)
 (hdv:32∣H) (gt3:g≤2*H ∨ 3*H≤g) (cd:g≤H ∨ 3*H≤g ∨ g≤c) (cn:0≤c) (cg:g-H≤c)
 (yl:-((e+u)%2)≤y) (rise:g=H → H+2≤e+u → 3*H≤2*(y+e+u))
 (prev:0≤5*k+5*r-2*e-3*w-3*g+12*i-12*v+3*D+1*c+2*y) :
 0≤6900*k+5800*r-2100*e-3950*w-3700*g+14550*i-15367*v+3700*D+750*c+3200*y:=by
 have prev0:=prev
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 have gd0:32∣g:=dvd_trans (show (2:ℤ)^5∣2^j from pow_dvd_pow _ hj) gd
 have zd4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 simp only[pow_zero,one_mul,cond_true] at ord cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·by_contra! hbad
  have sbad:14550*i-15367*v+6900*k+5800*r-2100*e-3950*w-3700*g+3700*D+750*c+3200*y≤ -1:=by clear * - hbad;omega
  have sd1:2*e+(u-z)-4*((e+(u-z))/4)+D≥0:=by clear * - tw lo en eu zd4;omega
  have sd2:2-2*e-(u-z)+4*((e+(u-z))/4)+D≥0:=by clear * - tw lo en eu zd4;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sfhi:e+(u-z)-4*((e+(u-z))/4)≤1:=by clear * - tw zd4;omega
  have sminus:-w≤k+i:=by clear * - ki zero ii;omega
  have sold:12*i-12*v+5*k+5*r-2*e-3*w-3*g+3*D+1*c+2*y≥0:=by clear * - prev0;omega
  have sre:e≤r:=by clear * - er rn eu en;omega
  have swv:w≤r+i-2*v:=by clear * - wi ii iv z3;omega
  have syl:4*((e+(u-z))/4)-e-(u-z)≤y:=by clear * - yl tw zd4;omega
  have syl0:-1≤y:=by clear * - yl;omega
  have sz3a:v≤0∨2≤r:=by clear * - z3 ii iv;omega
  rcases lt_or_ge (((e+(u-z))/4)) (0) with t0|t0
  ·linarith only[bn,iv,en,ki,so,ord,sdp,sfhi,cn,sbad,syl0,g0,t0,sminus]
  ·rcases lt_or_ge (e) (1) with t1|t1
   ·linarith only[ii,ord,swv,syl,sbad,sold,sre,sd1,wi,g0,t0,t1]
   ·rcases sz3a with t2|t2
    ·rcases lt_or_ge (k) (1) with t3|t3
     ·linarith only[bn,vn,so,ord,cn,syl,sbad,sold,sre,sd2,g0,t3,t0,t1]
     ·linarith only[ii,ord,syl,sbad,sold,sre,sd2,wi,g0,t3,t0,t1,t2]
    ·linarith only[ii,bn,iv,so,ord,syl,sbad,sold,sd2,wi,g0,t0,t1,t2]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·by_contra! hbad
  have sbad:14550*i-15367*v+6900*k+5800*r-2100*e-3950*w-3700*g+3700*D+750*c+3200*y≤ -1:=by clear * - hbad;omega
  have sbg:32≤g:=by clear * - gd0 ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have syl0:-1≤y:=by clear * - yl;omega
  linarith only[ii,bn,iv,eu,so,sdp,wc,sbg,cn,sbad,syl0,gr]
 ·by_contra! hbad
  have sbad:14550*i-15367*v+6900*k+5800*r-2100*e-3950*w-3700*g+3700*D+750*c+3200*y≤ -1:=by clear * - hbad;omega
  have skv:e+2*v-i≤k:=by clear * - ii iv bn so kn er rn en eu vr ve;omega
  have syl2:-e≤y:=by clear * - yl en eu un;omega
  linarith only[bn,vn,syl2,so,zn,ord,cn,sbad,lg,un,skv]
 ·by_contra! hbad
  have sbad:14550*i-15367*v+6900*k+5800*r-2100*e-3950*w-3700*g+3700*D+750*c+3200*y≤ -1:=by clear * - hbad;omega
  have sbg:32≤g:=by clear * - gd0 ge;omega
  have sd1:2*e+u-4*((e+u)/4)+D≥0:=by clear * - tw lo en eu;omega
  have sd2:2-2*e-u+4*((e+u)/4)+D≥0:=by clear * - tw lo en eu;omega
  have sdelta:g≤3*H-32∨3*H+32≤g∨a+2*r-w≤0∨3≤a+2*r-w:=by clear * - gd0 hdv wm;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sev:v≤e:=by clear * - ve ii iv en;omega
  have sfhi:e+u-4*((e+u)/4)≤1:=by clear * - tw;omega
  have sflo:0≤e+u-4*((e+u)/4):=by clear * - ii;omega
  have sgd0:g=32*(g/32):=by clear * - gd0;omega
  have shidden: 0≤ 3*k+7*r-4*e-5*w+12*i-12*v+3*D:=by
   clear * - wm wp wv er en eu ii iv vn bn so tw ord zz lo an
   have a0:w=2*r+1 → k=r-1 → 0≤D:=by
    intro hw hk
    have t:u=2*r:=by omega
    rw[t] at lo;omega
   have b0:w=2*r → k=r → 0≤D:=by
    intro hw hk
    have t:u=2*r:=by omega
    rw[t] at lo;omega
   have c0:w=2*r-1 → k=r → e=1 → False:=by
    intro hw hk he
    have t:e+u=2*(r-e)+2:=by omega
    rw[t] at tw
    clear * - tw er
    omega
   have d0:w=2*r → i=0 → e=0:=by
    intro hw hi
    by_contra h
    have g0:3*r=2*g:=by omega
    have t:r=2*(g-r):=by omega
    omega
   by_cases h0:w=2*r+1 <;>by_cases h1:w=2*r <;>by_cases h2:w=2*r-1 <;>by_cases ki:k=r-1 <;>by_cases kj:k=r <;> by_cases he:e=1 <;> omega
  have slge:H≤g:=by clear * - lower ge;omega
  have smc:g=H∨2*g≤3*c:=by clear * - upper ge lower cg cd;omega
  have sold:12*i-12*v+5*k+5*r-2*e-3*w-3*g+3*D+1*c+2*y≥0:=by clear * - prev0;omega
  have sqx:4*((k-3*r+w-e)/4)=k-3*r+w-e-(e+u-4*((e+u)/4)):=by clear * - er en eu ord zz;omega
  have srise:2*H≤g∨e+u≤H+1∨3*H≤2*(y+e+u):=by clear * - rise upper lower ge;omega
  have sva:v≤0∨a=1:=by clear * - va ii iv;omega
  have syl:4*((e+u)/4)-e-u≤y:=by clear * - yl tw;omega
  have syl0:-1≤y:=by clear * - yl;omega
  rcases lt_or_ge (((r-e)/2)) (11) with t0|t0
  ·rcases lt_or_ge (((k-3*r+w-e)/4)) (0) with t1|t1
   ·linarith only[bn,vn,iv,eu,sern,so,an,sbg,wm,sfhi,t0,sqx,t1]
   ·rcases smc with t2|t2
    ·rcases srise with t3|t3|t3
     ·linarith only[t2,sbg,t3]
     ·linarith only[bn,vn,iv,eu,sern,so,an,zn,ord,sbg,wm,slge,t0,t3]
     ·linarith only[vn,eu,sern,an,ord,t2,sdp,zz,sbg,wm,wv,sflo,cn,sbad,t0,sqx,t1,t3]
    ·linarith only[vn,eu,sern,an,t2,sdp,sbg,wm,wv,sflo,sbad,syl0,t0,sqx,t1]
  ·rcases lt_or_ge ((g/32)) (2) with t1|t1
   ·rcases lt_or_ge (((k-3*r+w-e)/4)) (0) with t2|t2
    ·rcases srise with t3|t3|t3
     ·rcases hb with t4|t4
      ·linarith only[sgd0,t4,t1,t3]
      ·linarith only[sgd0,t4,t1,t3]
     ·linarith only[ii,bn,vn,en,so,an,zn,ord,sdp,sbg,wm,sfhi,cn,syl,sbad,slge,t3]
     ·rcases hb with t4|t4
      ·rcases sva with t5|t5
       ·linarith only[ii,bn,eu,so,sgd0,ord,sdp,zz,wp,sbad,sold,sd2,sqx,t1,t2,t3,t4,t5]
       ·linarith only[ii,bn,iv,eu,so,sgd0,ord,sdp,zz,wm,sbad,sold,sd2,sqx,t1,t2,t3,t4,t5]
      ·linarith only[ii,iv,eu,ki,sgd0,ord,sdp,zz,wv,wp,sbad,sold,t1,t3,t4]
    ·rcases upper with t3|t3
     ·rcases srise with t4|t4|t4
      ·linarith only[sbg,t3,t4]
      ·linarith only[bn,vn,iv,en,sern,so,an,zn,ord,wm,sflo,slge,t0,sqx,t2,t4]
      ·linarith only[ii,en,sern,sgd0,ord,zz,wv,wp,cn,sbad,sd1,t0,sqx,t1,t2,t3,t4]
     ·linarith only[ii,en,sern,sgd0,wp,sflo,cg,sbad,syl0,sev,sd1,t0,sqx,t1,t2,t3]
   ·rcases lt_or_ge (((r-e)/2)) (21) with t2|t2
    ·linarith only[vn,iv,eu,sern,an,sgd0,wm,wv,t2,t1]
    ·rcases smc with t3|t3
     ·rcases srise with t4|t4|t4
      ·linarith only[sgd0,t4,t1,t3]
      ·linarith only[ii,bn,vn,en,so,an,zn,sgd0,ord,sdp,wm,sfhi,cn,syl,sbad,slge,t4,t1]
      ·rcases sva with t5|t5
       ·linarith only[bn,iv,eu,so,sgd0,ord,sdp,zz,wp,sbad,sold,shidden,t4,t1,t3,t5]
       ·linarith only[bn,iv,eu,so,sgd0,ord,sdp,zz,wm,wp,sbad,sold,shidden,t4,t1,t3,t5]
     ·rcases lt_or_ge (((k-3*r+w-e)/4)) (0) with t4|t4
      ·rcases sdelta with t5|t5|t5|t5
       ·rcases cd with t6|t6|t6
        ·rcases srise with t7|t7|t7
         ·linarith only[sgd0,t7,t1,t6]
         ·linarith only[ii,bn,vn,en,so,an,zn,sgd0,ord,sdp,wm,syl,sbad,sd2,slge,t7,t1,t3]
         ·linarith only[ii,bn,vn,eu,so,sgd0,ord,sdp,zz,wv,wp,sbad,t7,t1,t3,t6]
        ·linarith only[t5,t6]
        ·linarith only[ii,bn,vn,en,sern,so,an,wm,wv,syl,sbad,sd2,sqx,t2,t4,t6]
       ·linarith only[ii,bn,vn,en,so,an,wm,sfhi,cg,syl,sbad,sd2,sqx,t5,t4]
       ·linarith only[bn,vn,iv,eu,so,an,sfhi,sqx,t5,t4]
       ·rcases lt_or_ge (3*((r-e)/2)-g) (2) with t6|t6
        ·rcases lt_or_ge (e) (1) with t7|t7
         ·linarith only[sern,wm,t7,t5,t6]
         ·rcases lt_or_ge (v) (1) with t8|t8
          ·linarith only[ii,bn,so,sdp,wm,syl,sbad,sd2,sqx,t7,t5,t8,t4,t3]
          ·linarith only[ii,bn,so,an,sdp,wm,wv,syl,sbad,sd2,t7,t8,t3]
        ·linarith only[ii,bn,en,sern,so,sdp,wp,sfhi,syl,sbad,sev,t6,t3]
      ·linarith only[ii,vn,en,an,wm,wv,syl,sbad,sd1,sqx,t4,t3]

private theorem frzhfirst5Cost72 {i b v k r e w g a z u n D y c:ℤ}
 (mid:Middle69 i v k r e w g a) (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4≤1) (hc:c=g-g%64)
 (yl:-((e+u)%2)≤y) (rise:g=32 → 34≤e+u → 48≤y+e+u) :
 0≤6900*k+5800*r-2100*e-3950*w-3700*g+14550*i-15367*v+3700*D+750*c+3200*y:=by
 have gd:=ft.gd
 have gn:0≤g:=by
  rcases ft.cases with h|h<;>omega
 norm_num at gd
 exact frzhfirst71Cost72 (H:=32) mid ft le_rfl tw (.inl rfl)
  (by omega) (by omega) dvd_rfl (by omega) (by omega) (by omega) (by omega)
  yl (by intro h hi;have t:=rise h hi;omega) (z5_plain67 ft tw hc yl rise)

private theorem frzhfirst64x70Cost72 {i b v k r e w g a z u n D y c H:ℤ} {j:ℕ} (mid:Middle69 i v k r e w g a)
 (ft:Frame j 0 i b v k r e w g a z u n D) (hj:6≤j)
 (tw:(e+u)%4≤1) (hb:64=H) (lower:g≤0∨H≤g) (upper:g≤H∨2*H≤g)
 (hdv:64∣H) (gt3:g≤2*H ∨ 3*H≤g) (gt4:g≤3*H ∨ 4*H≤g) (cd:g≤H ∨ 3*H≤g ∨ g≤c) (cn:0≤c) (cg:g-H≤c)
 (yl:-((e+u)%2)≤y) (rise:g=H → 5*H+8≤4*(e+u) → 6*H≤4*(y+e+u)) :
 0≤19401*k+26399*r-10605*e-11731*w-15794*g+114042*i-55418*b-55418*v+15794*D+1353*c+3607*y:=by
 have prev0:=frzhfirst64x70 mid ft hj tw hb lower upper hdv gt3 gt4 cd cn cg yl rise
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 have gd0:64∣g:=dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ hj) gd
 have zd4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 simp only[pow_zero,one_mul,cond_true] at ord cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·by_contra! hbad
  have sbad:114042*i-55418*b-55418*v+19401*k+26399*r-10605*e-11731*w-15794*g+15794*D+1353*c+3607*y≤ -1:=by clear * - hbad;omega
  have sd2:2-2*e-(u-z)+4*((e+(u-z))/4)+D≥0:=by clear * - tw lo en eu zd4;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*((u-z)/2)-(u-z)≤D:=by clear * - lo zd4;omega
  have skv:2*v-i≤k:=by clear * - ii iv ki bn so z3;omega
  have sminus:-w≤k+i:=by clear * - ki zero ii;omega
  have sold:90*i-45*b-42*v+15*k+20*r-8*e-9*w-12*g+12*D+1*c+3*y≥0:=by clear * - prev0;omega
  have sr2:2*v≤r:=by clear * - ii iv z3 rn;omega
  have sre:e≤r:=by clear * - er rn eu en;omega
  have suhi:(u-z)-2*((u-z)/2)≤1:=by clear * - ii;omega
  have swv:w≤r+i-2*v:=by clear * - wi ii iv z3;omega
  have syl:4*((e+(u-z))/4)-e-(u-z)≤y:=by clear * - yl tw zd4;omega
  rcases lt_or_ge (((u-z)/2)) (0) with t0|t0
  ·linarith only[ii,bi,eu,ord,sdp,suhi,cn,syl,sbad,sold,sd2,g0,t0,sminus,skv]
  ·linarith only[ii,bi,ord,sdu,swv,cn,sbad,sold,sre,wi,g0,t0,sr2]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·by_contra! hbad
  have sbad:114042*i-55418*b-55418*v+19401*k+26399*r-10605*e-11731*w-15794*g+15794*D+1353*c+3607*y≤ -1:=by clear * - hbad;omega
  have sbg:64≤g:=by clear * - gd0 ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have syl0:-1≤y:=by clear * - yl;omega
  linarith only[ii,bi,iv,eu,so,sdp,wc,sbg,cn,sbad,syl0,gr]
 ·by_contra! hbad
  have sbad:114042*i-55418*b-55418*v+19401*k+26399*r-10605*e-11731*w-15794*g+15794*D+1353*c+3607*y≤ -1:=by clear * - hbad;omega
  have skv:e+2*v-i≤k:=by clear * - ii iv bn so kn er rn en eu vr ve;omega
  have sold:90*i-45*b-42*v+15*k+20*r-8*e-9*w-12*g+12*D+1*c+3*y≥0:=by clear * - prev0;omega
  have syl2:-e≤y:=by clear * - yl en eu un;omega
  linarith only[ii,bi,en,syl2,rn,zn,ord,cn,sbad,sold,lg,un,skv]
 ·by_contra! hbad
  have sbad:114042*i-55418*b-55418*v+19401*k+26399*r-10605*e-11731*w-15794*g+15794*D+1353*c+3607*y≤ -1:=by clear * - hbad;omega
  have sbg:64≤g:=by clear * - gd0 ge;omega
  have sd2:2-2*e-u+4*((e+u)/4)+D≥0:=by clear * - tw lo en eu;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*(u/2)-u≤D:=by clear * - lo;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sev:v≤e:=by clear * - ve ii iv en;omega
  have sfhi:e+u-4*((e+u)/4)≤1:=by clear * - tw;omega
  have sflo:0≤e+u-4*((e+u)/4):=by clear * - ii;omega
  have sgd0:g=64*(g/64):=by clear * - gd0;omega
  have sgt:g≤2*H∨3*H≤g:=by clear * - gt3;omega
  have shidden: 0≤ 3*k+7*r-4*e-5*w+12*i-12*v+3*D:=by
   clear * - wm wp wv er en eu ii iv vn bn so tw ord zz lo an
   have a0:w=2*r+1 → k=r-1 → 0≤D:=by
    intro hw hk
    have t:u=2*r:=by omega
    rw[t] at lo;omega
   have b0:w=2*r → k=r → 0≤D:=by
    intro hw hk
    have t:u=2*r:=by omega
    rw[t] at lo;omega
   have c0:w=2*r-1 → k=r → e=1 → False:=by
    intro hw hk he
    have t:e+u=2*(r-e)+2:=by omega
    rw[t] at tw
    clear * - tw er
    omega
   have d0:w=2*r → i=0 → e=0:=by
    intro hw hi
    by_contra h
    have g0:3*r=2*g:=by omega
    have t:r=2*(g-r):=by omega
    omega
   by_cases h0:w=2*r+1 <;>by_cases h1:w=2*r <;>by_cases h2:w=2*r-1 <;>by_cases ki:k=r-1 <;>by_cases kj:k=r <;> by_cases he:e=1 <;> omega
  have slge:H≤g:=by clear * - lower ge;omega
  have smc:g=H∨2*g≤3*c:=by clear * - upper ge lower cg cd;omega
  have sold:90*i-45*b-42*v+15*k+20*r-8*e-9*w-12*g+12*D+1*c+3*y≥0:=by clear * - prev0;omega
  have srise:2*H≤g∨4*(e+u)≤5*H+7∨6*H≤4*(y+e+u):=by clear * - rise upper lower ge;omega
  have suhi:u-2*(u/2)≤1:=by clear * - ii;omega
  have sva:v≤0∨a=1:=by clear * - va ii iv;omega
  have syl:4*((e+u)/4)-e-u≤y:=by clear * - yl tw;omega
  have syl0:-1≤y:=by clear * - yl;omega
  rcases lt_or_ge (y) (17) with t0|t0
  ·rcases lt_or_ge (i) (1) with t1|t1
   ·rcases lt_or_ge (((r-e)/2)) (22) with t2|t2
    ·rcases lt_or_ge (((e+u)/4)) (22) with t3|t3
     ·linarith only[bn,vn,eu,sern,so,an,zn,ord,sbg,wm,sfhi,t3,t1,t2]
     ·rcases sva with t4|t4
      ·rcases upper with t5|t5
       ·rcases lt_or_ge (w) (86) with t6|t6
        ·rcases srise with t7|t7|t7
         ·linarith only[t7,t5,hb]
         ·linarith only[bn,vn,eu,sern,so,an,zn,ord,wm,slge,t1,t2,t7,hb]
         ·linarith only[ii,bi,eu,an,ord,sdp,zz,wm,sflo,cn,sbad,slge,t3,t4,t6,t7,hb]
        ·linarith only[eu,sern,wp,t1,t2,t6,t5,hb]
       ·linarith only[vn,eu,sern,an,wm,wv,t1,t2,t5,hb]
      ·linarith only[eu,sern,sbg,wm,wp,t4,t1,t2]
    ·rcases smc with t3|t3
     ·rcases sva with t4|t4
      ·rcases lt_or_ge (2*r-w) (2) with t5|t5
       ·linarith only[en,sern,wp,t3,t1,t2,t5,hb]
       ·rcases srise with t6|t6|t6
        ·linarith only[t3,t6,hb]
        ·rcases lt_or_ge (r) (45) with t7|t7
         ·linarith only[bn,vn,en,so,an,zn,ord,wm,slge,t1,t6,t7,hb]
         ·rcases lt_or_ge (((e+u)/4)) (21) with t8|t8
          ·rcases lt_or_ge (k) (42) with t9|t9
           ·linarith only[bi,vn,eu,so,an,sdp,wm,cn,sbad,t9,syl0,slge,t1,hb]
           ·rcases lt_or_ge (((r-e)/2)) (23) with t10|t10
            ·linarith only[ii,bi,sern,an,zn,ord,wm,cn,syl,sbad,t9,sd2,t3,t4,t7,t10,t8,hb]
            ·linarith only[ii,bi,en,sern,so,sdp,wp,cn,syl,sbad,sd2,t3,t4,t10,hb]
          ·linarith only[sflo,t6,t8,hb]
        ·linarith only[ii,bi,en,sern,so,ord,sdp,zz,cn,sbad,t3,t4,t2,t6,t5,hb]
      ·rcases srise with t5|t5|t5
       ·linarith only[t3,t5,hb]
       ·rcases lt_or_ge (((r-e)/2)) (23) with t6|t6
        ·linarith only[bn,vn,eu,sern,so,zn,ord,wm,slge,t4,t1,t6,t5,hb]
        ·linarith only[ii,bi,en,sern,so,sdp,wm,cn,sbad,syl0,sev,t3,t4,t6,hb]
       ·linarith only[ii,bi,iv,sern,so,ord,sdp,zz,wm,cn,sbad,sev,t3,t4,t2,t5,hb]
     ·rcases upper with t4|t4
      ·linarith only[ii,bi,vn,sern,so,sdp,wv,syl,sbad,sev,sd2,t3,t4,t2,hb]
      ·rcases lt_or_ge (c) (86) with t5|t5
       ·linarith only[t3,t4,t5,hb]
       ·rcases lt_or_ge (((e+u)/4)) (43) with t6|t6
        ·linarith only[ii,bi,iv,so,an,zn,ord,sdp,wm,sfhi,sbad,sold,sev,t4,t6,t5,hb]
        ·rcases sgt with t7|t7
         ·linarith only[ii,bi,eu,an,ord,sdp,zz,wm,wv,sflo,syl,sbad,shidden,t6,t7,t5,hb]
         ·rcases lt_or_ge ((u/2)) (127) with t8|t8
          ·linarith only[ii,bi,vn,eu,so,an,zn,ord,sdp,suhi,wm,sfhi,cg,syl,sbad,t7,t8,hb]
          ·rcases lt_or_ge ((g/64)) (4) with t9|t9
           ·rcases lt_or_ge (((r-e)/2)) (65) with t10|t10
            ·rcases sva with t11|t11
             ·rcases lt_or_ge (r) (129) with t12|t12
              ·linarith only[bi,vn,sern,an,wm,cg,sbad,sold,shidden,t1,t12,t7,t10,hb]
              ·linarith only[ii,bi,eu,so,sgd0,sdp,cg,sbad,sold,t9,shidden,t11,t12,hb]
             ·linarith only[ii,bi,sern,so,ord,sdu,zz,wm,syl,sbad,sold,sd2,shidden,t3,t11,t7,t10,t8,hb]
            ·linarith only[ii,bi,iv,en,sern,so,sgd0,sdp,wv,syl,sbad,t9,sd2,t3,t10]
           ·linarith only[ii,bi,vn,eu,so,an,sgd0,sdp,wm,wv,cg,syl,sbad,t9,sd2,hb]
   ·rcases lt_or_ge (r) (43) with t2|t2
    ·linarith only[vn,iv,an,sbg,wm,wv,t2]
    ·rcases smc with t3|t3
     ·rcases lt_or_ge (y) (10) with t4|t4
      ·rcases lt_or_ge (b) (1) with t5|t5
       ·linarith only[iv,eu,so,sdp,wp,cg,syl,sbad,sd2,t3,t1,t2,t5,hb]
       ·rcases srise with t6|t6|t6
        ·linarith only[t3,t6,hb]
        ·rcases lt_or_ge (((e+u)/4)) (21) with t7|t7
         ·linarith only[bi,vn,en,so,an,zn,ord,sdp,wm,cn,syl,sbad,sd2,slge,t1,t7,hb]
         ·linarith only[sflo,t6,t7,hb]
        ·rcases lt_or_ge (2*r-w) (0) with t7|t7
         ·linarith only[bi,iv,ord,sdp,zz,wp,cn,sbad,t3,t4,t1,t2,t6,t7,hb]
         ·linarith only[bi,iv,eu,so,ord,sdp,zz,cn,sbad,t3,t4,t1,t6,t7,hb]
      ·rcases lt_or_ge (((e+u)/4)) (22) with t5|t5
       ·linarith only[bi,iv,eu,so,zn,ord,sdp,cn,sbad,sd2,t3,t4,t1,t2,t5,hb]
       ·linarith only[bi,iv,eu,ord,sdp,zz,wp,sflo,cn,sbad,t3,t4,t1,t2,t5,hb]
     ·linarith only[bi,vn,eu,so,an,sdp,wm,wv,syl,sbad,sd2,t3,t1]
  ·rcases lt_or_ge (((r-e)/2)) (22) with t1|t1
   ·linarith only[bi,vn,eu,sern,so,an,sdp,sbg,wm,cn,sbad,shidden,t0,t1]
   ·rcases upper with t2|t2
    ·linarith only[ii,bi,iv,en,sern,so,sdp,wv,cg,sbad,t0,t1,t2,hb]
    ·linarith only[ii,bi,iv,so,an,sdp,wm,cg,sbad,sev,shidden,t0,t2,hb]

private theorem frzhlast70Cost72 {i b v k r e w g a z u n D y H E:ℤ} {j:ℕ} (mid:Middle69 i v k r e w g a)
 (ft:Frame j 0 i b v k r e w g a z u n D) (hj:6≤j)
 (tw:(e+u)%4≤1) (hb:64≤H) (lower:g≤0∨H≤g) (upper:g≤H∨2*H≤g)
 (ep:1≤E) (es:8*E=H ∨ 16*E≤H)
 (yl:-E-(e+u)%2≤ y) (ny0:u=0 → 0<n → n-E-(n+e)%2≤ y)
 (zy0:g=0 → (0≤e+u-z → -(e+u-z)≤y) ∧ (e+u-z<0 → e+u-z-2≤y))
 (roundG:e+u+y≤g ∨ g+2*E≤e+u+y) (round2:e+u+y≤g+2*E ∨ g+4*E≤e+u+y) :
 0≤66800*k+54900*r-24700*e-11000*w-62225*g+165600*i-60400*b-147257*v+30200*D+36600*y:=by
 have prev0:=frzhlast70 mid ft hj tw hb lower upper ep es yl ny0 zy0 roundG round2
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 have gd0:64∣g:=dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ hj) gd
 have zd4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 simp only[pow_zero,one_mul,cond_true] at ord cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have zy0a:=zy0 g0
  have az0:¬(r=1 ∧ w=1):=fun p=>mz g0 p.1 p.2
  by_contra! hbad
  have sbad:165600*i-60400*b-147257*v+66800*k+54900*r-24700*e-11000*w-62225*g+30200*D+36600*y≤ -1:=by clear * - hbad;omega
  have sd1:2*e+(u-z)-4*((e+(u-z))/4)+D≥0:=by clear * - tw lo en eu zd4;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sfhi:e+(u-z)-4*((e+(u-z))/4)≤1:=by clear * - tw zd4;omega
  have sflo:0≤e+(u-z)-4*((e+(u-z))/4):=by clear * - ii;omega
  have skv:2*v-i≤k:=by clear * - ii iv ki bn so z3;omega
  have sminus:-w≤k+i:=by clear * - ki zero ii;omega
  have smz:r≤0∨2≤r∨w≤0∨2≤w:=by clear * - az0;omega
  have sold:32*i-13*b-18*v+8*k+7*r-3*e-2*w-7*g+4*D+4*y≥0:=by clear * - prev0;omega
  have sr2:2*v≤r:=by clear * - ii iv z3 rn;omega
  have sre:e≤r:=by clear * - er rn eu en;omega
  have sulo:0≤(u-z)-2*((u-z)/2):=by clear * - ii;omega
  have swv:w≤r+i-2*v:=by clear * - wi ii iv z3;omega
  have sz3a:v≤0∨2≤r:=by clear * - z3 ii iv;omega
  have szy:e+u-z≤ -1∨z-e-u≤y:=by clear * - zy0a;omega
  have szy2:0≤e+u-z∨e+u-z-2≤y:=by clear * - zy0a;omega
  rcases lt_or_ge (y) (0) with t0|t0
  ·rcases szy with t1|t1
   ·rcases lt_or_ge (((u-z)/2)) (0) with t2|t2
    ·rcases lt_or_ge (((e+(u-z))/4)) (0) with t3|t3
     ·rcases lt_or_ge (y) (-3) with t4|t4
      ·rcases lt_or_ge (((r-e)/2)) (2) with t5|t5
       ·rcases ms with t6|t6
        ·linarith only[vn,iv,sern,ki,an,ord,sfhi,g0,t3,t6,t5]
        ·linarith only[en,sern,ord,sfhi,t3,t6,t5]
       ·rcases szy2 with t6|t6
        ·linarith only[t1,t6]
        ·rcases lt_or_ge (((e+(u-z))/4)) (-1) with t7|t7
         ·linarith only[bi,iv,en,so,ord,sdp,sfhi,sbad,g0,t6,t7,sminus,skv]
         ·rcases lt_or_ge (v) (1) with t8|t8
          ·linarith only[ii,bi,sern,ki,so,ord,sbad,sd1,g0,t6,t7,t5,t8]
          ·linarith only[ii,bi,en,sern,ord,sdp,sbad,sd1,g0,t6,t7,t5,skv,t8]
      ·linarith only[bi,vn,iv,en,ord,sdp,sfhi,sbad,g0,t3,t4,sminus,skv]
     ·linarith only[sflo,t3,t1]
    ·linarith only[en,sulo,t1,t2]
   ·rcases lt_or_ge (i) (1) with t2|t2
    ·rcases sz3a with t3|t3
     ·rcases smz with t4|t4|t4|t4
      ·linarith only[bn,ord,swv,sbad,sold,sre,g0,t3,t4,t1,t2]
      ·linarith only[ii,bi,eu,so,ord,sdp,swv,sbad,g0,t3,t4,t1]
      ·linarith only[ii,bi,ord,sdp,swv,sbad,sre,g0,t3,t4,t0,t1]
      ·linarith only[bi,vn,eu,so,ord,sdp,swv,sbad,g0,t4,t1,t2]
     ·linarith only[ii,bi,iv,eu,so,ord,sdp,swv,sbad,g0,t3,t1]
    ·linarith only[bi,iv,eu,so,ord,sdp,swv,sbad,sre,g0,t1,t2]
  ·rcases zl with t1|t1
   ·linarith only[ii,bi,vn,so,sbad,sre,wi,g0,t0,t1,sr2]
   ·linarith only[bi,so,sbad,sold,sre,g0,t0,t1,sminus,skv]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·by_contra! hbad
  have sbad:165600*i-60400*b-147257*v+66800*k+54900*r-24700*e-11000*w-62225*g+30200*D+36600*y≤ -1:=by clear * - hbad;omega
  have sbg:64≤g:=by clear * - gd0 ge;omega
  have sd2:2-2*e-u+4*((e+u)/4)+D≥0:=by clear * - tw lo en eu;omega
  have sfhi:e+u-4*((e+u)/4)≤1:=by clear * - tw;omega
  have slge:H≤g:=by clear * - lower ge;omega
  have srg:g+e≤r:=by clear * - gr gd0 er en eu;omega
  have ss8:8*E≤H:=by clear * - es ep;omega
  have syl:4*((e+u)/4)-e-u-E≤y:=by clear * - yl tw;omega
  rcases far with t0|t0
  ·linarith only[ii,bi,iv,en,so,sbg,sfhi,syl,sbad,sd2,slge,t0,srg,ss8]
  ·linarith only[ii,bi,iv,en,ki,so,sbg,sfhi,syl,sbad,sd2,slge,t0,ss8]
 ·have ny0a:=ny0 un np
  by_contra! hbad
  have sbad:165600*i-60400*b-147257*v+66800*k+54900*r-24700*e-11000*w-62225*g+30200*D+36600*y≤ -1:=by clear * - hbad;omega
  have sbg:64≤g:=by clear * - gd0 ge;omega
  have sdpos:0≤D:=by clear * - lo un;omega
  have sev:v≤e:=by clear * - ve ii iv en;omega
  have sg1:n+e≤g-1∨g-e-E≤y:=by clear * - ny0a gd0;omega
  have skv:e+2*v-i≤k:=by clear * - ii iv bn so kn er rn en eu vr ve;omega
  have sng:8*E≤g:=by clear * - es ep lower ge;omega
  have snv:a+2*g-w-r≤n∨2*g-r-i≤2*n:=by clear * - nv0;omega
  have sny:2*((n+e)/2)-e-E≤y:=by clear * - ny0a;omega
  have sny1:n+e-1≤2*((n+e)/2):=by clear * - ii;omega
  have sre:e≤r:=by clear * - er rn eu en;omega
  have syl2:n-E+e-1≤y∨n-E-e≤y:=by clear * - ny0a;omega
  rcases snv with t0|t0
  ·linarith only[ii,bi,vn,eu,so,an,zn,ord,sbg,sbad,sng,lg,un,sny,sdpos,sny1,t0]
  ·rcases sg1 with t1|t1
   ·rcases lt_or_ge (w) (2) with t2|t2
    ·linarith only[bi,iv,ord,zz,sbad,sev,skv,sng,lg,un,sny,sny1,t0,t2,t1]
    ·rcases lt_or_ge (i) (1) with t3|t3
     ·linarith only[bi,iv,eu,so,zn,ord,sbad,sng,lg,un,sny,t3,sny1,t0,t2]
     ·rcases syl2 with t4|t4
      ·linarith only[bi,vn,iv,en,so,zn,ord,sbad,sng,lg,un,t4,t0,t2]
      ·linarith only[bi,iv,eu,so,ord,zz,sbad,sng,lg,un,t4,t3,t0,t1]
   ·linarith only[ii,bi,en,so,zn,ord,sbad,sre,skv,sng,lg,un,t1]
 ·by_contra! hbad
  have sbad:165600*i-60400*b-147257*v+66800*k+54900*r-24700*e-11000*w-62225*g+30200*D+36600*y≤ -1:=by clear * - hbad;omega
  have sbg:64≤g:=by clear * - gd0 ge;omega
  have sd2:2-2*e-u+4*((e+u)/4)+D≥0:=by clear * - tw lo en eu;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sfhi:e+u-4*((e+u)/4)≤1:=by clear * - tw;omega
  have slge:H≤g:=by clear * - lower ge;omega
  have sold:32*i-13*b-18*v+8*k+7*r-3*e-2*w-7*g+4*D+4*y≥0:=by clear * - prev0;omega
  have ss8:8*E≤H:=by clear * - es ep;omega
  have syl:4*((e+u)/4)-e-u-E≤y:=by clear * - yl tw;omega
  have syr:e+u+y≤g∨g+2*E≤e+u+y:=by clear * - roundG;omega
  rcases syr with t0|t0
  ·linarith only[ii,bi,vn,eu,so,an,zn,ord,sdp,sbg,wm,sfhi,syl,sbad,slge,t0,ss8]
  ·rcases lt_or_ge (k-r) (0) with t1|t1
   ·linarith only[vn,iv,eu,so,an,ord,sdp,zz,sbg,wm,syl,sbad,sold,sd2,t0,t1]
   ·linarith only[ii,bi,vn,eu,an,ord,zz,sbg,wm,wv,syl,sbad,sold,sd2,t0,t1]

private theorem ordinaryCost72 {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
 (mid:Middle69 i v k r e w g a)
 (ft:Frame j 0 i b v k r e w g a z u n D) (hj:4≤j)
 (hl : -2≤y) (tw : -((e+u)%4)≤y) (near:u=0 → 4*((e+n)/4)≤e+y) :
 0≤192336*k+126064*r-59792*e-12960*w-178253*g+390560*i+16992*b-385264*v+66272*D+126064*y:=by
 have prev0:=fruhstd70 mid ft hj hl tw near
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 have gd0:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 simp only[pow_zero,one_mul,cond_true] at ord cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have az0:¬(r=1 ∧ w=1):=fun p=>mz g0 p.1 p.2
  have mt0:=mtr g0
  by_contra! hbad
  have sbad:390560*i+16992*b-385264*v+192336*k+126064*r-59792*e-12960*w-178253*g+66272*D+126064*y≤ -1:=by clear * - hbad;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*((u-z)/2)-(u-z)≤D:=by clear * - lo zd4;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sfhi:e+(u-z)-4*((e+(u-z))/4)≤3:=by clear * - ii zd4;omega
  have skv:2*v-i≤k:=by clear * - ii iv ki bn so z3;omega
  have sminus:-w≤k+i:=by clear * - ki zero ii;omega
  have smt:v≤0∨k=1-2*w∨2+r-2*w≤2*k:=by clear * - mt0 ii iv;omega
  have smz:r≤0∨2≤r∨w≤0∨2≤w:=by clear * - az0;omega
  have sold:108*i+8*b-109*v+54*k+36*r-17*e-4*w-50*g+19*D+35*y≥0:=by clear * - prev0;omega
  have sr2:2*v≤r:=by clear * - ii iv z3 rn;omega
  have sre:e≤r:=by clear * - er rn eu en;omega
  have stw:4*((e+(u-z))/4)-e-(u-z)≤y:=by clear * - tw zd4;omega
  have suhi:(u-z)-2*((u-z)/2)≤1:=by clear * - ii;omega
  have sulo:0≤(u-z)-2*((u-z)/2):=by clear * - ii;omega
  have swv:w≤r+i-2*v:=by clear * - wi ii iv z3;omega
  have sz3a:v≤0∨2≤r:=by clear * - z3 ii iv;omega
  rcases lt_or_ge (((e+(u-z))/4)) (0) with t0|t0
  ·rcases lt_or_ge (((u-z)/2)) (0) with t1|t1
   ·rcases ms with t2|t2
    ·rcases lt_or_ge (((r-e)/2)) (1) with t3|t3
     ·linarith only[vn,iv,sern,ki,an,ord,sfhi,t3,t0,t2,g0]
     ·rcases lt_or_ge (((u-z)/2)) (-1) with t4|t4
      ·linarith only[ii,bn,sern,so,ord,sdp,suhi,sbad,t3,t4,skv,g0,sminus,hl]
      ·rcases lt_or_ge (u-z) (-1) with t5|t5
       ·linarith only[ii,bn,en,sern,so,ord,sdu,sbad,t3,t4,t5,skv,g0,hl]
       ·rcases lt_or_ge (D) (0) with t6|t6
        ·rcases lt_or_ge (i) (1) with t7|t7
         ·rcases lt_or_ge (w) (1) with t8|t8
          ·rcases lt_or_ge (v) (1) with t9|t9
           ·linarith only[ii,bn,en,sern,ord,sdu,sbad,t9,t3,t4,t5,t8,g0,hl]
           ·rcases smt with t10|t10|t10
            ·linarith only[t9,t10]
            ·linarith only[ii,bn,en,ord,sdu,sfhi,sbad,t9,t4,t0,t10,skv,g0,hl]
            ·linarith only[ii,bn,en,ord,sdu,sfhi,sbad,t9,t4,t0,t10,skv,g0,hl]
          ·linarith only[bn,vn,en,so,ord,sdu,sfhi,sbad,t4,t0,t7,t8,g0,hl]
         ·linarith only[bn,iv,en,sern,ki,so,sdp,sbad,t3,t7,g0,hl]
        ·rcases lt_or_ge (v) (1) with t7|t7
         ·linarith only[ii,bn,en,sern,so,ord,sbad,t3,t6,t7,t5,g0,hl]
         ·linarith only[ii,bn,en,sern,ord,suhi,sbad,t3,t1,t6,t7,skv,g0,hl]
    ·rcases lt_or_ge (D) (0) with t3|t3
     ·rcases lt_or_ge (i) (1) with t4|t4
      ·rcases lt_or_ge (r) (3) with t5|t5
       ·rcases lt_or_ge (k) (1) with t6|t6
        ·linarith only[bn,vn,so,ord,suhi,t4,t1,t2,t6]
        ·rcases lt_or_ge (v) (1) with t7|t7
         ·linarith only[ii,bn,ord,sdp,suhi,sfhi,sbad,t0,t1,t2,t6,t7,g0,hl]
         ·rcases smt with t8|t8|t8
          ·linarith only[t7,t8]
          ·linarith only[ord,suhi,t4,t1,t7,t5,skv,t8]
          ·linarith only[ord,suhi,t1,t5,t8]
       ·linarith only[ii,bn,vn,ord,sdp,sfhi,sbad,t0,t2,t5,skv,g0,hl]
      ·linarith only[bn,vn,en,ord,sdp,sfhi,sbad,t4,t0,t2,skv,g0,hl]
     ·rcases lt_or_ge (v) (1) with t4|t4
      ·linarith only[ii,bn,en,so,ord,sfhi,sbad,t3,t4,t0,t2,g0,hl]
      ·linarith only[ii,bn,en,ord,sfhi,sbad,t3,t4,t0,t2,skv,g0,hl]
   ·linarith only[en,sulo,sfhi,t0,t1]
  ·rcases lt_or_ge (i) (1) with t1|t1
   ·rcases lt_or_ge (D) (1) with t2|t2
    ·rcases lt_or_ge (((r-e)/2)) (1) with t3|t3
     ·rcases lt_or_ge (((u-z)/2)) (1) with t4|t4
      ·rcases smz with t5|t5|t5|t5
       ·linarith only[bi,vn,ord,swv,sbad,sold,sre,t0,t1,stw,t5,g0]
       ·linarith only[eu,sern,t3,t5]
       ·rcases sz3a with t6|t6
        ·linarith only[ii,bi,ord,sbad,sold,sre,t0,t6,stw,t5,g0]
        ·linarith only[eu,sern,t3,t6]
       ·linarith only[bn,vn,eu,sern,so,ord,suhi,t3,t4,t1,t5]
      ·linarith only[ii,bn,eu,rn,ord,sulo,sdu,swv,sbad,t4,wi,g0,hl]
     ·linarith only[ii,bn,iv,eu,sern,so,ord,sdp,swv,sbad,t3,t0,stw,g0]
    ·linarith only[ii,bn,eu,so,ord,swv,sbad,sre,t0,t2,stw,sr2,g0]
   ·linarith only[iv,eu,so,ord,sdp,swv,sbad,sold,sre,t0,t1,stw,g0]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·by_contra! hbad
  have sbad:390560*i+16992*b-385264*v+192336*k+126064*r-59792*e-12960*w-178253*g+66272*D+126064*y≤ -1:=by clear * - hbad;omega
  have sbg:16≤g:=by clear * - gd0 ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  rcases far with t0|t0
  ·linarith only[ii,bn,iv,eu,so,sdp,sbg,sbad,t0,gr,hl]
  ·linarith only[ii,bn,iv,eu,ki,so,sdp,sbg,sbad,t0,hl]
 ·have ny0a:=near un
  by_contra! hbad
  have sbad:390560*i+16992*b-385264*v+192336*k+126064*r-59792*e-12960*w-178253*g+66272*D+126064*y≤ -1:=by clear * - hbad;omega
  have sbg:16≤g:=by clear * - gd0 ge;omega
  have sdpos:0≤D:=by clear * - lo un;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sev:v≤e:=by clear * - ve ii iv en;omega
  have snear:n-3≤y:=by clear * - ny0a;omega
  have snv:a+2*g-w-r≤n∨2*g-r-i≤2*n:=by clear * - nv0;omega
  have sre:e≤r:=by clear * - er rn eu en;omega
  have ss1:n+e≤g-1∨g≤e+y:=by clear * - ny0a gd0;omega
  have ss2:n+e≤g-5∨g-4≤e+y:=by clear * - ny0a gd0;omega
  rcases snv with t0|t0
  ·linarith only[ii,bn,vn,eu,so,an,zn,ord,sbg,sbad,t0,np,un,snear,sdpos]
  ·rcases ss1 with t1|t1
   ·rcases lt_or_ge (b) (1) with t2|t2
    ·rcases lt_or_ge (w) (2) with t3|t3
     ·rcases lt_or_ge (((r-e)/2)) (2) with t4|t4
      ·linarith only[ii,bn,sern,ord,zz,sbg,sbad,sev,t3,lg,t4,t0,t1,un,snear]
      ·linarith only[ii,bn,iv,sern,ord,zz,sbg,sbad,sev,t3,lg,t4,t0,un,snear]
     ·rcases ss2 with t4|t4
      ·linarith only[ii,bn,iv,so,ord,zz,sbg,sbad,sev,lg,t4,t0,un,snear]
      ·rcases lt_or_ge (((r-e)/2)) (2) with t5|t5
       ·rcases lt_or_ge (e) (1) with t6|t6
        ·linarith only[bn,vn,iv,so,zn,ord,sbg,sbad,t3,lg,t4,un,t6]
        ·linarith only[bn,iv,sern,so,ord,zz,sbg,sbad,lg,t0,t1,un,t6,t5,snear]
       ·linarith only[ii,bn,iv,eu,sern,so,ord,zz,sbg,sbad,lg,t4,un,t5]
    ·linarith only[bi,iv,en,so,ord,zz,sbg,sbad,lg,t0,t1,t2,un,snear]
   ·linarith only[ii,bn,iv,eu,so,ord,zz,sbg,sbad,sre,lg,t1,un]
 ·by_contra! hbad
  have sbad:390560*i+16992*b-385264*v+192336*k+126064*r-59792*e-12960*w-178253*g+66272*D+126064*y≤ -1:=by clear * - hbad;omega
  have sbg:16≤g:=by clear * - gd0 ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sfhi:e+u-4*((e+u)/4)≤3:=by clear * - ii;omega
  have sgd0:g=16*(g/16):=by clear * - gd0;omega
  have sold:108*i+8*b-109*v+54*k+36*r-17*e-4*w-50*g+19*D+35*y≥0:=by clear * - prev0;omega
  have stw:4*((e+u)/4)-e-u≤y:=by clear * - tw;omega
  have sva:v≤0∨a=1:=by clear * - va ii iv;omega
  rcases lt_or_ge (((e+u)/4)) (4) with t0|t0
  ·linarith only[ii,bn,vn,eu,so,an,zn,ord,sdp,sbg,wm,sfhi,sbad,t0,hl]
  ·rcases lt_or_ge ((g/16)) (2) with t1|t1
   ·rcases lt_or_ge (k-r) (-2) with t2|t2
    ·linarith only[bn,vn,eu,so,an,sgd0,ord,sdp,zz,wm,sbad,t0,t1,t2,stw,hl]
    ·rcases sva with t3|t3
     ·rcases lt_or_ge (((r-e)/2)) (6) with t4|t4
      ·rcases lt_or_ge (((e+u)/4)) (5) with t5|t5
       ·linarith only[bn,vn,iv,eu,sern,so,an,zn,ord,sbg,wm,sfhi,t4,t5]
       ·rcases lt_or_ge (k) (11) with t6|t6
        ·linarith only[vn,eu,so,an,ord,sdp,zz,sbg,wm,sbad,sold,t6,stw,t5,hl]
        ·linarith only[ii,bi,eu,sern,an,sgd0,wm,sbad,sold,t3,t4,t1,t6,hl]
      ·linarith only[ii,bn,sern,so,an,sgd0,ord,sdp,zz,wm,sbad,t3,t4,t0,t1,stw,hl]
     ·linarith only[ii,bi,vn,eu,so,sdp,sbg,wm,sbad,sold,t3,hl]
   ·linarith only[ii,bi,vn,eu,so,an,sgd0,sdp,wm,sbad,sold,t1,hl]

private theorem frzhmiddle71Cost72 {i b v k r e w g a z u n D y c H E:ℤ} {j:ℕ} (mid:Middle69 i v k r e w g a)
 (ft:Frame j 0 i b v k r e w g a z u n D) (hj:7≤j)
 (tw:(e+u)%4≤1) (hb:128≤H) (lower:g≤0∨H≤g) (upper:g≤H∨2*H≤g)
 (hdv:128∣H) (gt3:g≤2*H ∨ 3*H≤g) (cd:g≤H ∨ 3*H≤g ∨ g≤c) (cn:0≤c) (cg:g-H≤c)
 (hh:4*E=H)
 (yl:-E-(e+u)%2≤ y) (ny0:u=0 → 0<n → n-E-(n+e)%2≤ y)
 (zy0:g=0 → (0≤e+u-z → -(e+u-z)≤y) ∧ (e+u-z<0 → e+u-z-2≤y))
 (roundG:e+u+y≤g ∨ g+2*E≤e+u+y) (round2:e+u+y≤g+2*E ∨ g+4*E≤e+u+y) :
 0≤1000*k+1513*r-629*e-543*w-970*g+3260*i-45*b-3035*v+881*D+42*c+119*y:=by
 have prev0:=frzhmiddle71 mid ft hj tw hb lower upper hdv gt3 cd cn cg hh yl ny0 zy0 roundG round2
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 have gd0:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ hj) gd
 have zd4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 simp only[pow_zero,one_mul,cond_true] at ord cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have zy0a:=zy0 g0
  by_contra! hbad
  have sbad:3260*i-45*b-3035*v+1000*k+1513*r-629*e-543*w-970*g+881*D+42*c+119*y≤ -1:=by clear * - hbad;omega
  have skv:2*v-i≤k:=by clear * - ii iv ki bn so z3;omega
  have sminus:-w≤k+i:=by clear * - ki zero ii;omega
  have sold:57*i+20*b-72*v+24*k+36*r-15*e-13*w-23*g+21*D+1*c+3*y≥0:=by clear * - prev0;omega
  have sr2:2*v≤r:=by clear * - ii iv z3 rn;omega
  have sre:e≤r:=by clear * - er rn eu en;omega
  have swv:w≤r+i-2*v:=by clear * - wi ii iv z3;omega
  have szy:e+u-z≤ -1∨z-e-u≤y:=by clear * - zy0a;omega
  rcases zl with t0|t0
  ·linarith only[ii,bi,swv,cn,sbad,sold,sre,t0,sr2,g0,wi]
  ·rcases szy with t1|t1
   ·linarith only[ii,bi,iv,ord,cn,sbad,sold,t0,t1,sr2,skv,g0,sminus]
   ·linarith only[ii,bi,ord,cn,sbad,sold,sre,t0,t1,sr2,skv,g0,sminus]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·by_contra! hbad
  have sbad:3260*i-45*b-3035*v+1000*k+1513*r-629*e-543*w-970*g+881*D+42*c+119*y≤ -1:=by clear * - hbad;omega
  have sbg:128≤g:=by clear * - gd0 ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sold:57*i+20*b-72*v+24*k+36*r-15*e-13*w-23*g+21*D+1*c+3*y≥0:=by clear * - prev0;omega
  linarith only[ii,bi,iv,eu,so,sdp,sbg,gr,cn,sbad,sold,wc]
 ·have ny0a:=ny0 un np
  by_contra! hbad
  have sbad:3260*i-45*b-3035*v+1000*k+1513*r-629*e-543*w-970*g+881*D+42*c+119*y≤ -1:=by clear * - hbad;omega
  have sbg:128≤g:=by clear * - gd0 ge;omega
  have sgd0:g=128*(g/128):=by clear * - gd0;omega
  have shigh4:4*E≤g:=by clear * - hh lower ge;omega
  have skv:e+2*v-i≤k:=by clear * - ii iv bn so kn er rn en eu vr ve;omega
  have snv:a+2*g-w-r≤n∨2*g-r-i≤2*n:=by clear * - nv0;omega
  have sny:2*((n+e)/2)-e-E≤y:=by clear * - ny0a;omega
  have sny1:n+e-1≤2*((n+e)/2):=by clear * - ii;omega
  rcases snv with t0|t0
  ·linarith only[ii,bn,iv,eu,rn,so,an,zn,ord,sbg,cn,sbad,lg,t0,un,sny,sny1,shigh4]
  ·rcases lt_or_ge (((n+e)/2)) (64) with t1|t1
   ·linarith only[ii,bn,iv,en,so,zn,ord,sbg,cn,sbad,lg,t0,t1,un,sny,sny1,shigh4]
   ·rcases lt_or_ge ((g/128)) (2) with t2|t2
    ·linarith only[ii,bi,en,rn,so,zn,sgd0,ord,cn,sbad,lg,t1,t2,un,skv,sny,shigh4]
    ·rcases lt_or_ge (((n+e)/2)) (128) with t3|t3
     ·linarith only[ii,bi,en,so,zn,sgd0,ord,cn,sbad,t3,lg,t0,t2,un,skv,sny,sny1,shigh4]
     ·rcases lt_or_ge ((g/128)) (3) with t4|t4
      ·linarith only[ii,bi,vn,en,rn,zn,sgd0,ord,cn,sbad,t3,lg,t4,un,skv,sny,shigh4]
      ·rcases lt_or_ge (((n+e)/2)) (192) with t5|t5
       ·linarith only[ii,bn,iv,en,so,zn,sgd0,ord,cn,sbad,lg,t4,t0,un,t5,sny,sny1,shigh4]
       ·rcases lt_or_ge ((g/128)) (4) with t6|t6
        ·linarith only[ii,bi,en,rn,so,zn,sgd0,ord,cn,sbad,lg,un,t6,t5,skv,sny,shigh4]
        ·linarith only[ii,bi,en,rn,so,zn,sgd0,ord,cn,sbad,lg,t0,un,t6,skv,sny,sny1,shigh4]
 ·by_contra! hbad
  have sbad:3260*i-45*b-3035*v+1000*k+1513*r-629*e-543*w-970*g+881*D+42*c+119*y≤ -1:=by clear * - hbad;omega
  have sbg:128≤g:=by clear * - gd0 ge;omega
  have sd2:2-2*e-u+4*((e+u)/4)+D≥0:=by clear * - tw lo en eu;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*(u/2)-u≤D:=by clear * - lo;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sev:v≤e:=by clear * - ve ii iv en;omega
  have sfhi:e+u-4*((e+u)/4)≤1:=by clear * - tw;omega
  have sflo:0≤e+u-4*((e+u)/4):=by clear * - ii;omega
  have sgd0:g=128*(g/128):=by clear * - gd0;omega
  have slge:H≤g:=by clear * - lower ge;omega
  have sold:57*i+20*b-72*v+24*k+36*r-15*e-13*w-23*g+21*D+1*c+3*y≥0:=by clear * - prev0;omega
  have suhi:u-2*(u/2)≤1:=by clear * - ii;omega
  have sulo:0≤u-2*(u/2):=by clear * - ii;omega
  have sva:v≤0∨a=1:=by clear * - va ii iv;omega
  have syl:4*((e+u)/4)-e-u-E≤y:=by clear * - yl tw;omega
  have syr:e+u+y≤g∨g+2*E≤e+u+y:=by clear * - roundG;omega
  have syr2:e+u+y≤g+2*E∨g+4*E≤e+u+y:=by clear * - round2;omega
  rcases lt_or_ge (k) (85) with t0|t0
  ·rcases syr with t1|t1
   ·rcases lt_or_ge (v) (1) with t2|t2
    ·rcases lt_or_ge ((g/128)) (2) with t3|t3
     ·rcases lt_or_ge (((r-e)/2)) (45) with t4|t4
      ·linarith only[bn,vn,iv,sern,so,an,zn,ord,sbg,wm,sfhi,cn,syl,sbad,sd2,slge,t4,t1,hh]
      ·linarith only[ii,bn,en,sern,so,zn,sgd0,ord,sdp,sfhi,cn,syl,sbad,slge,t3,t4,t1,t2,hh]
     ·linarith only[bn,vn,iv,eu,so,an,sgd0,sdp,wm,sfhi,cn,syl,sbad,slge,t3,t0,hh]
    ·linarith only[bn,iv,eu,so,an,sdp,sbg,wm,sfhi,cn,syl,sbad,slge,t0,t2,hh]
   ·linarith only[vn,iv,eu,so,an,ord,sdp,zz,sbg,wm,cn,sbad,sold,t0,t1,hb,hh]
  ·rcases lt_or_ge (((r-e)/2)) (43) with t1|t1
   ·rcases syr with t2|t2
    ·linarith only[eu,sern,an,zn,ord,sbg,wm,sfhi,syl,slge,t0,t1,t2,hh]
    ·linarith only[bi,vn,eu,sern,an,ord,sdp,zz,sbg,wm,wv,cn,sbad,t0,t1,t2,hb,hh]
   ·rcases lt_or_ge ((u/2)) (84) with t2|t2
    ·rcases syr with t3|t3
     ·rcases lt_or_ge ((g/128)) (2) with t4|t4
      ·linarith only[ii,bi,iv,an,zn,sgd0,ord,wm,sfhi,cn,syl,sbad,sev,sd2,slge,t3,t4,t0,hh]
      ·linarith only[ii,bn,vn,eu,so,an,zn,sgd0,ord,sdp,suhi,wm,cn,syl,sbad,sd2,slge,t4,t2,hh]
     ·linarith only[ii,bn,iv,en,sern,so,an,zn,ord,sdp,suhi,wm,cn,sbad,t3,t1,t2,hb,hh]
    ·rcases syr with t3|t3
     ·rcases lt_or_ge ((g/128)) (3) with t4|t4
      ·rcases lt_or_ge (((r-e)/2)) (90) with t5|t5
       ·rcases lt_or_ge ((g/128)) (2) with t6|t6
        ·linarith only[en,sgd0,sulo,sfhi,syl,slge,t3,t2,t6,hh]
        ·linarith only[bn,vn,iv,sern,so,an,zn,sgd0,ord,wm,sfhi,cn,syl,sbad,sd2,slge,t3,t6,t5,hh]
       ·linarith only[ii,bn,iv,en,sern,so,zn,sgd0,ord,sdp,cn,syl,sbad,sd2,slge,t3,t4,t5,hh]
      ·rcases lt_or_ge (k-r) (-18) with t5|t5
       ·rcases lt_or_ge ((g/128)) (4) with t6|t6
        ·rcases lt_or_ge (r) (269) with t7|t7
         ·linarith only[bn,vn,so,an,zn,sgd0,ord,sdp,wm,cn,syl,sbad,sd2,slge,t3,t4,t7,t5,hh]
         ·linarith only[ii,bn,so,an,zn,sgd0,ord,sdp,wm,cn,syl,sbad,sev,sd2,slge,t3,t6,t7,hh]
        ·linarith only[ii,bn,vn,en,so,an,zn,sgd0,ord,sdp,wm,cn,syl,sbad,sd2,slge,t3,t6,hh]
       ·linarith only[ii,bi,en,an,zn,sgd0,ord,wm,sfhi,cn,syl,sbad,sev,sd2,slge,t3,t4,t5,hh]
     ·rcases syr2 with t4|t4
      ·rcases cd with t5|t5|t5
       ·rcases lt_or_ge ((g/128)) (2) with t6|t6
        ·linarith only[ii,bn,en,sern,so,sgd0,ord,sdp,zz,wv,cg,sbad,sev,t3,t1,t6,t5,hh]
        ·rcases lt_or_ge (r) (171) with t7|t7
         ·linarith only[vn,iv,an,sgd0,wm,wv,t6,t7]
         ·rcases lt_or_ge (((e+u)/4)) (86) with t8|t8
          ·rcases lt_or_ge (k-r) (0) with t9|t9
           ·linarith only[ii,bn,vn,so,an,zn,sgd0,ord,sdp,wm,cg,sbad,t9,sd2,t3,t6,t5,t8,hh]
           ·linarith only[ii,bi,an,zn,sgd0,ord,wm,sfhi,cg,sbad,t9,sev,sd2,t3,t6,t7,t5,t8,hh]
          ·rcases lt_or_ge ((g/128)) (3) with t9|t9
           ·linarith only[ii,bi,eu,sgd0,ord,sdp,zz,wv,wp,sflo,cg,sbad,t9,t3,t7,t5,t8,hh]
           ·rcases lt_or_ge (((r-e)/2)) (128) with t10|t10
            ·linarith only[bn,vn,eu,sern,so,an,sgd0,ord,sdp,zz,wm,wv,cg,sbad,t9,t3,t10,t5,hh]
            ·rcases lt_or_ge ((g/128)) (4) with t11|t11
             ·rcases lt_or_ge ((u/2)) (256) with t12|t12
              ·rcases sva with t13|t13
               ·linarith only[ii,bn,sern,so,an,zn,sgd0,ord,sdp,suhi,wm,cg,sbad,t9,t3,t12,t10,t5,t13,hh]
               ·linarith only[ii,bn,iv,sern,so,zn,sgd0,ord,sdp,suhi,wm,cg,sbad,t9,t3,t12,t10,t5,t13,hh]
              ·linarith only[ii,bi,eu,sern,sgd0,ord,sdu,zz,wv,wp,cg,sbad,t3,t11,t12,t10,t5,hh]
             ·rcases lt_or_ge (((r-e)/2)) (171) with t12|t12
              ·linarith only[bn,vn,eu,sern,so,an,sgd0,ord,sdp,zz,wm,wv,cg,sbad,t3,t11,t12,t5,hh]
              ·rcases lt_or_ge ((g/128)) (5) with t13|t13
               ·linarith only[ii,bn,vn,sern,so,an,sgd0,ord,sdp,zz,wm,wv,cg,sbad,t3,t12,t5,t13,hh]
               ·rcases lt_or_ge (((e+u)/4)) (214) with t14|t14
                ·linarith only[ii,bn,vn,eu,so,an,zn,sgd0,ord,sdp,wm,sfhi,cg,sbad,t14,t3,t5,t13,hh]
                ·rcases lt_or_ge ((g/128)) (6) with t15|t15
                 ·linarith only[ii,bi,vn,eu,sgd0,ord,sdp,zz,wv,wp,sflo,cg,sbad,t14,t3,t15,t5,hh]
                 ·rcases lt_or_ge (((r-e)/2)) (256) with t16|t16
                  ·linarith only[vn,iv,eu,sern,an,sgd0,wm,wv,t16,t15]
                  ·rcases lt_or_ge ((g/128)) (7) with t17|t17
                   ·linarith only[ii,bn,vn,sern,so,an,sgd0,ord,sdp,zz,wm,wv,cg,sbad,t3,t16,t17,t5,hh]
                   ·rcases lt_or_ge (((r-e)/2)) (299) with t18|t18
                    ·linarith only[bn,vn,eu,sern,so,an,sgd0,ord,sdp,zz,wm,wv,cg,sbad,t3,t17,t18,t5,hh]
                    ·rcases lt_or_ge ((g/128)) (8) with t19|t19
                     ·linarith only[ii,bn,vn,sern,so,an,sgd0,ord,sdp,zz,wm,wv,cg,sbad,t19,t3,t18,t5,hh]
                     ·rcases lt_or_ge (y) (170) with t20|t20
                      ·linarith only[ii,bi,vn,eu,sgd0,ord,sdp,zz,wv,wp,cg,sbad,t19,t3,t20,t5,hh]
                      ·rcases lt_or_ge ((g/128)) (9) with t21|t21
                       ·rcases lt_or_ge (((e+u)/4)) (342) with t22|t22
                        ·linarith only[ii,bn,vn,eu,t22,so,an,zn,sgd0,ord,sdp,wm,sfhi,cg,sbad,t19,t3,t5,hh]
                        ·linarith only[t22,sgd0,sflo,slge,t21,t4,t20,hh]
                       ·rcases lt_or_ge (((e+u)/4)) (385) with t22|t22
                        ·linarith only[ii,bn,vn,t22,so,an,zn,sgd0,ord,sdp,wm,wv,cg,sbad,sd2,t21,t3,t5,hh]
                        ·rcases lt_or_ge ((g/128)) (10) with t23|t23
                         ·linarith only[ii,bi,vn,eu,t22,sgd0,ord,sdp,zz,wv,wp,sflo,cg,sbad,t3,t23,t5,hh]
                         ·rcases lt_or_ge (y) (213) with t24|t24
                          ·linarith only[ii,bi,vn,eu,sgd0,ord,sdp,zz,wv,wp,cg,sbad,t3,t23,t24,t5,hh]
                          ·rcases lt_or_ge ((g/128)) (11) with t25|t25
                           ·linarith only[ii,bn,vn,eu,so,an,zn,sgd0,ord,sdp,wm,cg,sbad,slge,t4,t24,t25,hh]
                           ·linarith only[ii,bn,vn,eu,so,an,sgd0,ord,sdp,zz,wm,wv,cg,sbad,t3,t5,t25,hh]
       ·linarith only[ii,bn,vn,eu,so,an,zn,ord,sdp,wm,sfhi,cg,syl,sbad,t4,t5,hb,hh]
       ·linarith only[ii,bn,vn,eu,so,an,ord,sdp,zz,wm,wv,syl,sbad,sd2,t3,t5,hb,hh]
      ·linarith only[ii,bn,vn,eu,so,an,ord,sdp,zz,wm,wv,cg,syl,sbad,sd2,t4,hb,hh]

private theorem fru3lo70Cost72 {i b v k r e w g a z u n D y:ℤ} (pol:g=0 → w≤0 ∨ 1 ≤ i ∨ 2≤ a) (src:g=0 → e=1 → i+v=0) (mid:Middle69 i v k r e w g a)
 (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y)
 (adj:g=0 → u%4=3 → -1≤y) :
  0≤68250*k+57750*r-49276*e-36750*w-42000*g+207564*i-47796*b-149436*v+26250*(2*D)+72712*(if 0<g then e else 0)+13125*(g-g%16)+42000*y:=by
 have prev0:=fru3lo70 mid ft hp adj
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 obtain ⟨hl,h0z,hu1,hs,hnu⟩:=hp
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by clear * - g0;omega:¬0<g)] at prev0 ⊢
  have sx0:=src g0
  have px0:=pol g0
  have y0:=h0z g0
  have y3:=adj g0
  by_contra! hbad
  have sbad:207564*i-47796*b-149436*v+68250*k+57750*r-49276*e-36750*w-42000*g+26250*(2*D)+13125*(g-g%16)+42000*y≤ -1:=by clear * - hbad;omega
  have scn:0≤(g-g%16):=by clear * - gd g0;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have shu0:4*((u-4*(z/8))/4)+1≤(u-4*(z/8))∨0≤y:=by clear * - y0 zd;omega
  have shu3:(u-4*(z/8))≤4*((u-4*(z/8))/4)+2∨-1≤y:=by clear * - y3 zd;omega
  have sminus:-w≤k+i:=by clear * - ki zero ii;omega
  have sold:79*i-18*b-57*v+26*k+22*r-19*e-14*w-16*g+10*(2*D)+5*(g-g%16)+16*y≥0:=by clear * - prev0;omega
  have sr2:2*v≤r:=by clear * - ii iv z3 rn;omega
  have sv1:(u-4*(z/8))≤4*((u-4*(z/8))/4)+3:=by clear * - ii;omega
  have swv:w≤r+i-2*v:=by clear * - wi ii iv z3;omega
  have szd0:z=8*(z/8):=by clear * - zd;omega
  rcases shu0 with t0|t0
  ·rcases lt_or_ge (((u-4*(z/8))/4)) (0) with t1|t1
   ·rcases shu3 with t2|t2
    ·linarith only[bi,iv,en,ki,szd0,ord,sdp,scn,sbad,sold,t1,t2,hl,sminus,g0]
    ·linarith only[ii,bi,vn,so,szd0,ord,sdp,scn,sbad,sold,t1,t2,sv1,sminus,g0]
   ·linarith only[bi,en,szd0,ord,sdp,swv,scn,sbad,sold,t0,wi,t1,hl,sr2,g0]
  ·rcases zl with t1|t1
   ·linarith only[ii,bi,vn,so,scn,sbad,sold,t0,wi,t1,sr2,g0]
   ·linarith only[bi,en,ki,so,scn,sbad,sold,t0,t1,sr2,sminus,g0]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·rw[if_pos (by clear * - ge;omega:0<g)] at prev0 ⊢
  by_contra! hbad
  have sbad:207564*i-47796*b-149436*v+68250*k+57750*r-49276*e-36750*w-42000*g+26250*(2*D)+13125*(g-g%16)+42000*y+72712*e≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have scn:0≤(g-g%16):=by clear * - gd ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sold:79*i-18*b-57*v+26*k+22*r-19*e-14*w-16*g+10*(2*D)+5*(g-g%16)+16*y+28*e≥0:=by clear * - prev0;omega
  have srg:g+e≤r:=by clear * - gr gd er en eu;omega
  rcases lt_or_ge (i) (1) with t0|t0
  ·rcases lt_or_ge (e) (1) with t1|t1
   ·linarith only[bi,vn,sbad,sold,t0,t1]
   ·linarith only[ii,bi,iv,so,sdp,sbg,scn,sbad,wc,t1,hl,srg]
  ·linarith only[bi,iv,en,so,sdp,sbg,scn,sbad,t0,wc,hl,srg]
 ·rw[if_pos (by clear * - ge;omega:0<g)] at prev0 ⊢
  have ny0a:=hnu un np
  by_contra! hbad
  have sbad:207564*i-47796*b-149436*v+68250*k+57750*r-49276*e-36750*w-42000*g+26250*(2*D)+13125*(g-g%16)+42000*y+72712*e≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have sc2:g-8≤(g-g%16):=by clear * - gd;omega
  have scn:0≤(g-g%16):=by clear * - gd ge;omega
  have sdpos:0≤D:=by clear * - lo un;omega
  have shn:n-2≤y:=by clear * - ny0a;omega
  have shn4:n≤3∨3≤y:=by clear * - ny0a;omega
  have skv:e+2*v-i≤k:=by clear * - ii iv bn so kn er rn en eu vr ve;omega
  have smc:g=8∨2*g≤3*(g-g%16):=by clear * - ge gd;omega
  have snv:a+2*g-w-r≤2*n∨2*g-r-i≤4*n:=by clear * - nv0;omega
  have sold:79*i-18*b-57*v+26*k+22*r-19*e-14*w-16*g+10*(2*D)+5*(g-g%16)+16*y+28*e≥0:=by clear * - prev0;omega
  rcases snv with t0|t0
  ·linarith only[ii,bi,vn,so,an,zn,ord,sbg,scn,lg,sbad,sold,shn,sdpos,un,t0]
  ·rcases shn4 with t1|t1
   ·linarith only[bi,vn,iv,so,zn,ord,sbg,scn,lg,sbad,sold,shn,un,t0,t1]
   ·rcases smc with t2|t2
    ·linarith only[bi,vn,en,so,zn,ord,lg,sbad,sold,un,sc2,t1,t2,skv]
    ·linarith only[ii,bi,vn,rn,so,zn,ord,lg,sbad,sold,shn,un,t0,t1,t2]
 ·rw[if_pos (by clear * - ge;omega:0<g)] at prev0 ⊢
  by_contra! hbad
  have sbad:207564*i-47796*b-149436*v+68250*k+57750*r-49276*e-36750*w-42000*g+26250*(2*D)+13125*(g-g%16)+42000*y+72712*e≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have sc0:(g-g%16)=16*(g/16):=by clear * - ii;omega
  have sc1:(g-g%16)≤g:=by clear * - ii;omega
  have sc2:g-8≤(g-g%16):=by clear * - gd;omega
  have scn:0≤(g-g%16):=by clear * - gd ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*(u/2)-u≤D:=by clear * - lo;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sg2:g≤16∨24≤g:=by clear * - gd;omega
  have sgg0:g=8∨16≤g:=by clear * - ge gd;omega
  have shs:16≤g∨u≤0∨u≤4*(u/4)∨4*(u/4)+2≤u∨0≤y:=by clear * - hs ge gd;omega
  have shu1:4*(u/4)+1≤u∨-1≤y:=by clear * - hu1;omega
  have smc:g=8∨2*g≤3*(g-g%16):=by clear * - ge gd;omega
  have sold:79*i-18*b-57*v+26*k+22*r-19*e-14*w-16*g+10*(2*D)+5*(g-g%16)+16*y+28*e≥0:=by clear * - prev0;omega
  have suhi:u-2*(u/2)≤1:=by clear * - ii;omega
  have sulo:0≤u-2*(u/2):=by clear * - ii;omega
  have sv0:4*(u/4)≤u:=by clear * - ii;omega
  have sv1:u≤4*(u/4)+3:=by clear * - ii;omega
  have sva:v≤0∨a=1:=by clear * - va ii iv;omega
  rcases lt_or_ge (y) (1) with t0|t0
  ·rcases lt_or_ge ((u/4)) (1) with t1|t1
   ·rcases lt_or_ge (k) (4) with t2|t2
    ·linarith only[vn,iv,en,so,an,sdp,sbg,wm,scn,sbad,sold,t2,hl]
    ·rcases lt_or_ge (i) (1) with t3|t3
     ·rcases lt_or_ge (((r-e)/2)) (4) with t4|t4
      ·linarith only[bn,vn,eu,sern,so,an,zn,ord,sbg,wm,t3,t4,t1,sv1]
      ·rcases lt_or_ge (e) (1) with t5|t5
       ·linarith only[bi,vn,sbad,sold,t3,t5]
       ·linarith only[ii,bi,vn,sern,so,an,zn,ord,sdp,wm,sbad,t4,sc2,t1,t5,sv1,hl]
     ·linarith only[bi,iv,en,so,an,zn,ord,sdp,wm,scn,sbad,t3,t1,t2,sv1,hl]
   ·rcases lt_or_ge (D) (0) with t2|t2
    ·rcases lt_or_ge ((g/16)) (1) with t3|t3
     ·rcases lt_or_ge ((u/2)) (3) with t4|t4
      ·rcases lt_or_ge (((r-e)/2)) (3) with t5|t5
       ·linarith only[vn,iv,eu,sern,an,zn,ord,suhi,sbg,wm,sbad,sold,t3,t4,t0,t2,t5,sc0]
       ·rcases lt_or_ge (r) (7) with t6|t6
        ·rcases lt_or_ge ((u/2)) (2) with t7|t7
         ·linarith only[vn,iv,sern,an,zn,ord,suhi,sbg,wm,sbad,sold,t3,t0,t2,t6,t7,t5,sc0]
         ·rcases lt_or_ge (2*r-w) (2) with t8|t8
          ·rcases lt_or_ge (y) (-1) with t9|t9
           ·rcases lt_or_ge (b) (1) with t10|t10
            ·linarith only[ii,vn,sern,sbad,sold,t6,t10,t5]
            ·linarith only[vn,iv,en,sern,zn,ord,suhi,sbg,sold,t9,t3,t4,t2,t10,t5,t8,sc0]
           ·rcases lt_or_ge (2*r-w) (1) with t10|t10
            ·linarith only[bn,vn,iv,en,sern,so,zn,ord,suhi,t4,t10,t5]
            ·rcases lt_or_ge (i) (1) with t11|t11
             ·linarith only[bn,vn,en,sern,so,zn,ord,suhi,t4,t11,t5,t8]
             ·linarith only[bi,iv,en,ord,sdu,zz,sbad,t9,t3,sc2,t2,t11,t6,t7,t10,sc0]
          ·rcases lt_or_ge (i) (1) with t9|t9
           ·linarith only[bi,vn,sern,sbad,sold,t9,t6,t5]
           ·linarith only[bi,iv,en,ord,sdu,zz,sbad,t9,t3,sc2,t2,t6,t7,t8,hl,sc0]
        ·rcases lt_or_ge ((u/4)) (2) with t7|t7
         ·rcases lt_or_ge (i) (1) with t8|t8
          ·rcases lt_or_ge ((u/2)) (2) with t9|t9
           ·linarith only[suhi,t9,t1,sv0]
           ·rcases shs with t10|t10|t10|t10|t10
            ·linarith only[t3,sc2,t10,sc0]
            ·linarith only[sulo,t9,t10]
            ·linarith only[sdu,t9,t2,t7,t10]
            ·linarith only[suhi,t4,t1,t10]
            ·rcases lt_or_ge (e) (1) with t11|t11
             ·linarith only[bi,vn,sbad,sold,t11,t8]
             ·linarith only[ii,bi,iv,so,zn,ord,sdp,suhi,sbad,t3,t4,sc2,t11,t6,t10,sc0]
          ·rcases lt_or_ge (((r-e)/2)) (4) with t9|t9
           ·linarith only[bi,iv,sern,so,zn,ord,sdp,suhi,sbad,t9,t3,t4,sc2,t6,t8,hl,sc0]
           ·linarith only[bi,iv,en,sern,so,zn,ord,sdp,suhi,sbad,t9,t3,t4,sc2,t8,hl,sc0]
         ·linarith only[suhi,t4,t7,sv0]
      ·linarith only[ii,bi,en,ord,sdu,zz,wv,wp,sbad,sold,t3,t4,sc2,t2,hl,sc0]
     ·rcases lt_or_ge (i) (1) with t4|t4
      ·rcases lt_or_ge (r) (11) with t5|t5
       ·linarith only[vn,an,wm,wv,t3,t4,t5,sc1,sc0]
       ·rcases lt_or_ge ((g/16)) (2) with t6|t6
        ·rcases lt_or_ge ((u/4)) (2) with t7|t7
         ·linarith only[ii,bi,vn,so,an,zn,ord,sdp,wm,sbad,sold,t3,t7,sv1,sc1,hl,sc0]
         ·rcases lt_or_ge ((u/2)) (5) with t8|t8
          ·linarith only[ii,bi,vn,so,an,zn,ord,sdp,suhi,wm,sbad,sold,t3,t8,sc1,hl,sc0]
          ·rcases sg2 with t9|t9
           ·rcases lt_or_ge (e) (1) with t10|t10
            ·linarith only[bi,vn,sbad,sold,t4,t10]
            ·linarith only[ii,bi,iv,ord,sdu,zz,wv,wp,sbad,t9,t3,t2,t10,t8,hl,sc0]
           ·rcases lt_or_ge (r) (18) with t10|t10
            ·rcases lt_or_ge ((u/4)) (3) with t11|t11
             ·linarith only[bn,vn,so,an,zn,ord,wm,t9,t4,t11,t10,sv1]
             ·rcases lt_or_ge (k-r) (-1) with t12|t12
              ·linarith only[bn,vn,so,an,wm,t9,t4,t12,t10]
              ·rcases lt_or_ge ((u/2)) (8) with t13|t13
               ·rcases sva with t14|t14
                ·linarith only[ii,bi,an,zn,ord,sdp,suhi,wm,sbad,sold,t9,t14,t3,t12,t13,hl,sc0]
                ·linarith only[ii,bi,iv,zn,ord,sdp,suhi,wm,sbad,sold,t9,t14,t3,t12,t13,hl,sc0]
               ·linarith only[bi,vn,ord,sdu,zz,wv,wp,sbad,sold,t4,sc2,t2,t6,t13,hl,sc0]
            ·linarith only[ii,bi,vn,so,sdp,wp,sbad,sold,sc2,t6,t10,hl,sc0]
        ·linarith only[ii,bi,vn,so,an,sdp,wm,wv,sbad,sold,sc2,t6,hl,sc0]
      ·rcases lt_or_ge (e) (1) with t5|t5
       ·rcases sg2 with t6|t6
        ·linarith only[bi,vn,en,so,an,sdp,wm,wv,sbad,t3,t4,t6,hl,sc0]
        ·rcases lt_or_ge (r) (16) with t7|t7
         ·linarith only[vn,iv,an,wm,wv,t6,t7]
         ·rcases shu1 with t8|t8
          ·rcases lt_or_ge ((u/4)) (4) with t9|t9
           ·linarith only[bi,vn,en,so,an,zn,ord,sdp,wm,sbad,t9,t3,t4,t6,sv1,hl,sc0]
           ·rcases lt_or_ge ((g/16)) (2) with t10|t10
            ·linarith only[bi,vn,en,so,ord,sdp,zz,wv,sbad,t9,t4,sc2,t10,t8,hl,sc0]
            ·linarith only[bi,vn,en,so,an,sdp,wm,wv,sbad,t4,sc2,t10,hl,sc0]
          ·linarith only[bi,vn,en,so,an,sdp,wm,wv,sbad,t4,sc2,t7,t8]
       ·linarith only[bi,vn,so,an,sdp,wm,wv,sbad,t3,t4,sc2,t5,hl,sc0]
    ·rcases lt_or_ge (y) (0) with t3|t3
     ·rcases lt_or_ge (k) (5) with t4|t4
      ·rcases shu1 with t5|t5
       ·linarith only[vn,iv,eu,so,an,ord,zz,sbg,wm,sbad,sold,t4,t1,t5]
       ·linarith only[vn,iv,en,so,an,sbg,wm,scn,sbad,sold,t4,t2,t5]
      ·rcases lt_or_ge ((u/2)) (3) with t5|t5
       ·rcases lt_or_ge (i) (1) with t6|t6
        ·rcases lt_or_ge (((r-e)/2)) (3) with t7|t7
         ·linarith only[eu,sern,an,zn,ord,suhi,sbg,wm,t4,t7,t5]
         ·rcases lt_or_ge ((u/2)) (2) with t8|t8
          ·linarith only[suhi,t1,t8,sv0]
          ·rcases lt_or_ge (w) (10) with t9|t9
           ·rcases shu1 with t10|t10
            ·linarith only[ii,bi,iv,an,ord,zz,sbg,wm,scn,sbad,sold,t9,t1,t2,t10,hl]
            ·linarith only[ii,bi,vn,so,an,sbg,wm,scn,sbad,sold,t9,t2,t10]
           ·rcases shu1 with t10|t10
            ·rcases shs with t11|t11|t11|t11|t11
             ·linarith only[ii,bi,vn,so,an,zn,ord,suhi,wm,sbad,sold,sc2,t2,t11,t5,hl]
             ·linarith only[sulo,t11,t8]
             ·linarith only[t11,t10]
             ·linarith only[suhi,t1,t11,t5]
             ·linarith only[t3,t11]
            ·rcases sgg0 with t11|t11
             ·rcases lt_or_ge (e) (1) with t12|t12
              ·linarith only[bi,vn,sbad,sold,t12,t6]
              ·linarith only[ii,bi,sern,so,zn,ord,suhi,scn,sbad,sold,t2,t11,t12,t7,t10,t5]
             ·linarith only[ii,bi,vn,en,so,an,zn,ord,suhi,wm,sbad,sc2,t2,t11,t10,t5]
        ·linarith only[bi,iv,en,so,an,zn,ord,suhi,wm,sbad,t4,sc2,t2,t6,t5,hl]
       ·rcases lt_or_ge (r) (6) with t6|t6
        ·linarith only[bi,vn,en,an,ord,sulo,zz,sbg,wm,wv,sbad,sc2,t2,t6,t5,hl]
        ·rcases lt_or_ge (((r-e)/2)) (3) with t7|t7
         ·linarith only[eu,sern,t6,t7]
         ·rcases lt_or_ge (k) (6) with t8|t8
          ·linarith only[vn,iv,sern,so,ord,sulo,zz,sbad,sold,t6,t7,t5,t8]
          ·rcases lt_or_ge ((g/16)) (1) with t9|t9
           ·rcases lt_or_ge (i) (1) with t10|t10
            ·rcases sva with t11|t11
             ·rcases lt_or_ge (e) (1) with t12|t12
              ·linarith only[bi,vn,sbad,sold,t12,t10]
              ·linarith only[ii,bi,sern,ord,sulo,zz,wp,sbad,t9,sc2,t2,t11,t12,t7,t5,hl,sc0]
             ·linarith only[bi,vn,sern,ord,sulo,zz,wm,sbad,sold,t9,sc2,t2,t11,t7,t10,t5,hl,sc0]
            ·linarith only[bi,iv,en,so,wv,sbad,t9,sc2,t2,t10,t8,hl,sc0]
           ·rcases lt_or_ge (i) (1) with t10|t10
            ·rcases sg2 with t11|t11
             ·linarith only[ii,bi,vn,so,an,wm,wv,sbad,sold,t9,t2,t11,hl,sc0]
             ·rcases lt_or_ge ((u/4)) (4) with t12|t12
              ·linarith only[ii,bi,vn,so,an,zn,ord,wm,sbad,sold,t9,t2,t11,t12,sv1,hl,sc0]
              ·rcases shu1 with t13|t13
               ·rcases lt_or_ge ((g/16)) (2) with t14|t14
                ·linarith only[ii,bi,vn,en,so,ord,zz,wv,sbad,sc2,t2,t12,t13,hl,sc0,t14]
                ·linarith only[ii,bi,vn,en,so,an,wm,wv,sbad,sc2,t2,hl,sc0,t14]
               ·linarith only[ii,bi,vn,en,so,an,wm,wv,sbad,sc2,t2,t11,t13]
            ·linarith only[bi,vn,en,so,an,wm,wv,sbad,t9,sc2,t2,t10,hl,sc0]
     ·rcases lt_or_ge (i) (1) with t4|t4
      ·rcases lt_or_ge (r) (6) with t5|t5
       ·linarith only[vn,an,sbg,wm,wv,t4,t5]
       ·rcases smc with t6|t6
        ·rcases lt_or_ge (e) (1) with t7|t7
         ·linarith only[bi,vn,sbad,sold,t4,t7]
         ·linarith only[ii,bi,iv,so,wv,sbad,t3,sc2,t2,t6,t7,t5]
        ·linarith only[ii,bi,vn,en,so,an,wm,wv,sbad,t3,t2,t6,t5]
      ·linarith only[bi,vn,en,so,an,wm,wv,scn,sbad,t3,t4,sc2,t2]
  ·rcases lt_or_ge (i) (1) with t1|t1
   ·rcases lt_or_ge ((u/4)) (1) with t2|t2
    ·linarith only[ii,bi,vn,so,an,zn,ord,sdp,sbg,wm,scn,sbad,sold,t0,t2,sv1]
    ·rcases lt_or_ge (k-r) (-1) with t3|t3
     ·linarith only[ii,bn,vn,en,so,an,ord,sdp,zz,wm,sbad,t3,t0,sc2,t2,sv0]
     ·rcases lt_or_ge (((r-e)/2)) (3) with t4|t4
      ·linarith only[vn,eu,sern,an,sbg,wm,wv,t4,t1]
      ·rcases smc with t5|t5
       ·rcases lt_or_ge (r) (7) with t6|t6
        ·linarith only[bi,vn,sern,sbad,sold,t4,t1,t6]
        ·linarith only[ii,bi,vn,so,sdp,wp,sbad,sold,t0,sc2,t6,t5]
       ·linarith only[ii,bi,vn,sern,so,an,sdp,wm,wv,sbad,sold,t4,t0,t5]
   ·linarith only[bi,vn,en,so,an,sdp,sbg,wm,wv,sbad,t0,sc2,t1]

private theorem fru3hi70Cost72 {i b v k r e w g a z u n D y:ℤ} (pol:g=0 → w≤0 ∨ 1 ≤ i ∨ 2≤ a) (src:g=0 → e=1 → i+v=0) (mid:Middle69 i v k r e w g a)
 (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y)
 (adj:g=0 → u%4=3 → -1≤y) :
  0≤14372*k+9628*r-14592*e-4764*w-8442*g+38672*i-8240*b-28464*v+4884*(2*D)+5*(g-g%16)+9488*y:=by
 have prev0:=fru3hi70 mid ft hp adj
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 obtain ⟨hl,h0z,hu1,hs,hnu⟩:=hp
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have az0:¬(r=1 ∧ w=1):=fun p=>mz g0 p.1 p.2
  have sx0:=src g0
  have px0:=pol g0
  have y0:=h0z g0
  have y3:=adj g0
  by_contra! hbad
  have sbad:38672*i-8240*b-28464*v+14372*k+9628*r-14592*e-4764*w-8442*g+4884*(2*D)+5*(g-g%16)+9488*y≤ -1:=by clear * - hbad;omega
  have scn:0≤(g-g%16):=by clear * - gd g0;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*((u-4*(z/8))/2)-(u-4*(z/8))≤D:=by clear * - lo zd;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sev:e+i+v≤1:=by clear * - sx0 ii vn eu iv;omega
  have shu0:4*((u-4*(z/8))/4)+1≤(u-4*(z/8))∨0≤y:=by clear * - y0 zd;omega
  have shu3:(u-4*(z/8))≤4*((u-4*(z/8))/4)+2∨-1≤y:=by clear * - y3 zd;omega
  have sminus:-w≤k+i:=by clear * - ki zero ii;omega
  have smz:r≤0∨2≤r∨w≤0∨2≤w:=by clear * - az0;omega
  have sold:33*i-8*b-24*v+12*k+8*r-12*e-4*w-7*g+4*(2*D)+8*y≥0:=by clear * - prev0;omega
  have spl:w≤0∨1≤ i∨2≤a:=by clear * - px0;omega
  have sre:e≤r:=by clear * - er rn eu en;omega
  have ss1:1≤k-r+w∨k-r+w≤ -1∨0≤y:=by clear * - y0 ord zd zd;omega
  have ssc:e≤0∨i+v=0:=by clear * - sx0 eu;omega
  have suhi:(u-4*(z/8))-2*((u-4*(z/8))/2)≤1:=by clear * - ii;omega
  have sulo:0≤(u-4*(z/8))-2*((u-4*(z/8))/2):=by clear * - ii;omega
  have szd0:z=8*(z/8):=by clear * - zd;omega
  rcases lt_or_ge (((u-4*(z/8))/2)) (0) with t0|t0
  ·rcases lt_or_ge (i) (1) with t1|t1
   ·rcases lt_or_ge (((r-e)/2)) (1) with t2|t2
    ·linarith only[vn,sern,szd0,ord,suhi,sev,t0,t2,sminus]
    ·rcases lt_or_ge (y) (0) with t3|t3
     ·rcases lt_or_ge (((u-4*(z/8))/2)) (-1) with t4|t4
      ·linarith only[bn,eu,ki,szd0,ord,sdp,suhi,scn,sbad,sold,t4,t1,sminus,g0]
      ·rcases shu0 with t5|t5
       ·rcases lt_or_ge (((u-4*(z/8))/4)) (0) with t6|t6
        ·rcases lt_or_ge (k) (1) with t7|t7
         ·rcases lt_or_ge (D) (0) with t8|t8
          ·linarith only[bn,vn,sern,so,szd0,ord,sdu,scn,sbad,sold,t4,t1,t2,t7,t8,g0]
          ·linarith only[bn,vn,eu,sern,so,szd0,ord,sdu,scn,sbad,sold,t4,t1,t2,t8,g0]
         ·rcases shu3 with t8|t8
          ·linarith only[ii,bi,iv,sern,szd0,ord,sdu,scn,sbad,sev,t4,t2,t6,t7,t8,hl,g0]
          ·linarith only[ii,bn,sern,szd0,ord,sdp,suhi,scn,sbad,sold,sev,t0,t2,t7,t8,g0]
        ·linarith only[suhi,t0,t6,t5]
       ·linarith only[t3,t5]
     ·linarith only[ii,bi,iv,sern,ki,so,sdp,scn,sbad,sev,t3,t2,g0]
   ·linarith only[iv,ki,szd0,ord,sdp,suhi,scn,sbad,sold,sev,t0,t1,hl,sminus,g0]
  ·rcases lt_or_ge (k) (0) with t1|t1
   ·linarith only[bn,vn,rn,ki,so,szd0,ord,sdu,scn,sbad,sev,t0,t1,hl,g0]
   ·rcases lt_or_ge (i) (1) with t2|t2
    ·rcases lt_or_ge (k) (1) with t3|t3
     ·linarith only[bn,vn,so,szd0,ord,sulo,sdu,scn,sbad,sold,sre,t3,t0,t2,g0]
     ·rcases lt_or_ge (u-4*(z/8)) (1) with t4|t4
      ·rcases ss1 with t5|t5|t5
       ·linarith only[szd0,ord,t4,t5]
       ·linarith only[szd0,ord,sulo,t0,t5]
       ·linarith only[ii,bn,szd0,ord,sdu,scn,sbad,sold,sre,sev,t3,t4,t0,t5,g0]
      ·rcases spl with t5|t5|t5
       ·rcases ssc with t6|t6
        ·linarith only[bn,szd0,ord,sdp,scn,sbad,sold,sre,t4,t2,t6,t5,g0]
        ·linarith only[ii,bn,szd0,ord,sdp,scn,sbad,sold,sre,t4,t6,t5,hl,g0]
       ·linarith only[t2,t5]
       ·rcases smz with t6|t6|t6|t6
        ·linarith only[bn,szd0,ord,sdp,scn,sbad,sold,sre,t4,wi,t2,t6,g0]
        ·rcases lt_or_ge (((r-e)/2)) (1) with t7|t7
         ·linarith only[eu,sern,t6,t7]
         ·linarith only[bn,sern,szd0,ord,sdp,scn,sbad,sold,sev,t4,wi,t2,t7,hl,g0]
        ·rcases ssc with t7|t7
         ·linarith only[bn,szd0,ord,sdp,scn,sbad,sold,sre,t4,t2,t6,t7,g0]
         ·linarith only[ii,bn,szd0,ord,sdp,scn,sbad,sold,sre,t4,t6,t7,hl,g0]
        ·rcases lt_or_ge (((r-e)/2)) (1) with t7|t7
         ·linarith only[eu,sern,wi,t2,t6,t7]
         ·linarith only[bn,eu,sern,szd0,ord,sdu,scn,sbad,sold,t0,wi,t2,t7,g0]
    ·linarith only[iv,szd0,ord,sdu,scn,sbad,sold,sre,sev,t0,wi,t1,t2,hl,g0]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·by_contra! hbad
  have sbad:38672*i-8240*b-28464*v+14372*k+9628*r-14592*e-4764*w-8442*g+4884*(2*D)+5*(g-g%16)+9488*y≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have sc2:g-8≤(g-g%16):=by clear * - gd;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*(u/2)-u≤D:=by clear * - lo;omega
  have shs:16≤g∨u≤0∨u≤4*(u/4)∨4*(u/4)+2≤u∨0≤y:=by clear * - hs ge gd;omega
  have shu1:4*(u/4)+1≤u∨-1≤y:=by clear * - hu1;omega
  have sold:33*i-8*b-24*v+12*k+8*r-12*e-4*w-7*g+4*(2*D)+8*y≥0:=by clear * - prev0;omega
  have srg:g+e≤r:=by clear * - gr gd er en eu;omega
  have suhi:u-2*(u/2)≤1:=by clear * - ii;omega
  have sv1:u≤4*(u/4)+3:=by clear * - ii;omega
  rcases far with t0|t0
  ·rcases lt_or_ge (i) (1) with t1|t1
   ·rcases lt_or_ge (y) (-1) with t2|t2
    ·rcases shu1 with t3|t3
     ·rcases shs with t4|t4|t4|t4|t4
      ·linarith only[ii,bi,vn,eu,so,sdp,sbad,t4,t0,sc2,hl,srg]
      ·rcases lt_or_ge ((u/2)) (0) with t5|t5
       ·linarith only[ii,bn,vn,eu,so,zn,ord,sdp,suhi,sbg,sbad,t0,sc2,t5,hl]
       ·linarith only[ii,bn,vn,eu,so,zn,ord,sdu,sbg,sbad,t4,t0,sc2,t5,hl]
      ·linarith only[t3,t4]
      ·rcases lt_or_ge ((u/4)) (0) with t5|t5
       ·linarith only[ii,bn,vn,eu,so,zn,ord,sdp,sbg,sbad,t0,sc2,t5,sv1,hl]
       ·rcases lt_or_ge (k) (5) with t6|t6
        ·linarith only[bn,vn,ord,sdp,zz,sbg,sbad,sold,t4,sc2,t1,t2,t6,t5]
        ·linarith only[bn,vn,eu,sdp,sbad,sold,sc2,t1,t2,t6,srg]
      ·linarith only[t4,t2]
     ·linarith only[t3,t2]
    ·linarith only[ii,bi,vn,eu,so,sdp,sbg,sbad,t0,sc2,t2,srg]
   ·linarith only[bi,vn,eu,so,sdp,sbg,sbad,t0,sc2,t1,hl,srg]
  ·linarith only[bn,iv,eu,ki,so,sdp,sbg,sbad,sold,t0,sc2,hl]
 ·have ny0a:=hnu un np
  by_contra! hbad
  have sbad:38672*i-8240*b-28464*v+14372*k+9628*r-14592*e-4764*w-8442*g+4884*(2*D)+5*(g-g%16)+9488*y≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have sc0:(g-g%16)=16*(g/16):=by clear * - ii;omega
  have sc1:(g-g%16)≤g:=by clear * - ii;omega
  have sc2:g-8≤(g-g%16):=by clear * - gd;omega
  have scn:0≤(g-g%16):=by clear * - gd ge;omega
  have sdpos:0≤D:=by clear * - lo un;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have shn:n-2≤y:=by clear * - ny0a;omega
  have shn4:n≤3∨3≤y:=by clear * - ny0a;omega
  have skv:e+2*v-i≤k:=by clear * - ii iv bn so kn er rn en eu vr ve;omega
  have snv:a+2*g-w-r≤2*n∨2*g-r-i≤4*n:=by clear * - nv0;omega
  have sold:33*i-8*b-24*v+12*k+8*r-12*e-4*w-7*g+4*(2*D)+8*y≥0:=by clear * - prev0;omega
  rcases snv with t0|t0
  ·linarith only[ii,bi,vn,eu,so,an,zn,ord,sbg,scn,lg,sbad,shn,sdpos,un,t0]
  ·rcases lt_or_ge (i) (1) with t1|t1
   ·rcases shn4 with t2|t2
    ·rcases lt_or_ge (k) (2) with t3|t3
     ·linarith only[bn,vn,so,ord,zz,sbg,un,t3,t0,t1,t2]
     ·rcases lt_or_ge (((r-e)/2)) (3) with t4|t4
      ·rcases lt_or_ge (v) (1) with t5|t5
       ·linarith only[ii,bi,eu,sern,zn,ord,sbg,scn,lg,sbad,shn,un,t3,t4,t0,t5]
       ·linarith only[bn,eu,so,scn,lg,sbad,sold,t1,t5,skv]
      ·linarith only[ii,bn,eu,sern,so,ord,zz,sbg,scn,lg,sbad,sold,shn,un,t4,t0]
    ·rcases lt_or_ge ((g/16)) (1) with t3|t3
     ·linarith only[ii,bn,vn,so,zn,ord,lg,sbad,sold,un,t3,sc2,t2,skv,sc0]
     ·rcases lt_or_ge (n) (8) with t4|t4
      ·rcases lt_or_ge (v) (1) with t5|t5
       ·linarith only[ii,bi,eu,so,ord,zz,lg,sbad,shn,un,t3,t4,t0,t5,sc1,sc0]
       ·linarith only[bn,eu,so,ord,zz,lg,sbad,sold,un,t3,t4,t0,t1,t5,sc1,sc0]
      ·rcases lt_or_ge (D) (8) with t5|t5
       ·linarith only[ii,bi,vn,eu,so,zn,ord,lg,sbad,shn,un,t3,t4,t5,skv,sc0]
       ·linarith only[ii,bi,vn,en,so,zn,ord,lg,sbad,shn,un,t3,t0,t5,skv,sc0]
   ·rcases lt_or_ge (b) (1) with t2|t2
    ·linarith only[vn,eu,so,zn,ord,sbg,scn,lg,sbad,shn,un,t0,t1,t2,skv]
    ·linarith only[vn,iv,eu,so,scn,lg,sbad,sold,t2,skv]
 ·by_contra! hbad
  have sbad:38672*i-8240*b-28464*v+14372*k+9628*r-14592*e-4764*w-8442*g+4884*(2*D)+5*(g-g%16)+9488*y≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have sc0:(g-g%16)=16*(g/16):=by clear * - ii;omega
  have sc1:(g-g%16)≤g:=by clear * - ii;omega
  have sc2:g-8≤(g-g%16):=by clear * - gd;omega
  have scn:0≤(g-g%16):=by clear * - gd ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*(u/2)-u≤D:=by clear * - lo;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sg2:g≤16∨24≤g:=by clear * - gd;omega
  have sgg0:g=8∨16≤g:=by clear * - ge gd;omega
  have shs:16≤g∨u≤0∨u≤4*(u/4)∨4*(u/4)+2≤u∨0≤y:=by clear * - hs ge gd;omega
  have shu1:4*(u/4)+1≤u∨-1≤y:=by clear * - hu1;omega
  have sold:33*i-8*b-24*v+12*k+8*r-12*e-4*w-7*g+4*(2*D)+8*y≥0:=by clear * - prev0;omega
  have suhi:u-2*(u/2)≤1:=by clear * - ii;omega
  have sulo:0≤u-2*(u/2):=by clear * - ii;omega
  have sv0:4*(u/4)≤u:=by clear * - ii;omega
  have sv1:u≤4*(u/4)+3:=by clear * - ii;omega
  rcases lt_or_ge ((u/4)) (1) with t0|t0
  ·rcases lt_or_ge (r) (7) with t1|t1
   ·linarith only[bn,vn,iv,so,an,zn,ord,sbg,wm,t0,t1,sv1]
   ·rcases sgg0 with t2|t2
    ·rcases lt_or_ge ((u/4)) (0) with t3|t3
     ·linarith only[ii,bn,vn,eu,so,an,zn,ord,sdp,sbg,wm,scn,sbad,t3,sv1,hl]
     ·rcases lt_or_ge ((u/2)) (1) with t4|t4
      ·rcases lt_or_ge (i) (1) with t5|t5
       ·rcases lt_or_ge (y) (-1) with t6|t6
        ·rcases shs with t7|t7|t7|t7|t7
         ·linarith only[t2,t7]
         ·rcases shu1 with t8|t8
          ·linarith only[t3,t7,t8]
          ·linarith only[t6,t8]
         ·rcases shu1 with t8|t8
          ·linarith only[t7,t8]
          ·linarith only[t6,t8]
         ·linarith only[suhi,t3,t4,t7]
         ·linarith only[t6,t7]
        ·linarith only[ii,bn,vn,eu,so,an,zn,ord,sdp,suhi,sbg,wm,scn,sbad,t4,t6]
       ·linarith only[bn,vn,eu,so,an,zn,ord,sdp,suhi,sbg,wm,scn,sbad,t4,t5,hl]
      ·rcases lt_or_ge (k) (4) with t5|t5
       ·linarith only[bn,vn,eu,so,an,ord,sdu,zz,wm,scn,sbad,t4,t1,t2,t5,hl]
       ·rcases lt_or_ge (i) (1) with t6|t6
        ·rcases lt_or_ge (((r-e)/2)) (4) with t7|t7
         ·linarith only[bn,vn,eu,sern,so,an,zn,ord,sbg,wm,t0,t6,t7,sv1]
         ·linarith only[bn,vn,eu,sern,so,ord,sdp,sdu,zz,scn,sbad,sold,t4,t2,t6,t7]
        ·linarith only[bi,iv,eu,zn,ord,sdp,scn,sbad,t0,t1,t2,t6,t5,sv1,hl]
    ·linarith only[ii,bn,vn,eu,so,an,zn,ord,sdp,wm,sbad,t0,sc2,t2,sv1,hl]
  ·rcases lt_or_ge (y) (0) with t1|t1
   ·rcases lt_or_ge (k-r) (0) with t2|t2
    ·rcases lt_or_ge ((u/2)) (2) with t3|t3
     ·linarith only[suhi,t3,t0,sv0]
     ·rcases lt_or_ge (((r-e)/2)) (3) with t4|t4
      ·rcases lt_or_ge (D) (0) with t5|t5
       ·linarith only[bn,vn,iv,eu,sern,an,sbg,wm,sold,t4,t1,t2,t5]
       ·rcases lt_or_ge (y) (-1) with t6|t6
        ·rcases lt_or_ge (D) (1) with t7|t7
         ·linarith only[bn,vn,iv,eu,sern,an,sbg,wm,sold,t4,t2,t6,t7]
         ·linarith only[bn,vn,eu,sern,so,an,sbg,wm,sbad,t4,sc2,t2,t7,hl]
        ·linarith only[bn,vn,eu,sern,so,an,sbg,wm,sbad,t4,sc2,t2,t6,t5]
      ·rcases lt_or_ge (k) (5) with t5|t5
       ·linarith only[bn,vn,iv,sern,so,an,ord,sulo,sdu,zz,wm,sbad,t3,t4,sc2,t5,hl]
       ·rcases lt_or_ge ((g/16)) (1) with t6|t6
        ·rcases lt_or_ge (i) (1) with t7|t7
         ·rcases shs with t8|t8|t8|t8|t8
          ·linarith only[sc2,t6,t8,sc0]
          ·linarith only[bn,vn,eu,sern,ord,sdu,zz,sbad,sold,t3,t4,sc2,t1,t6,t7,t8,sc0]
          ·rcases lt_or_ge ((u/4)) (2) with t9|t9
           ·linarith only[bn,vn,eu,sern,ord,sdu,zz,sbad,sold,t9,t3,t4,sc2,t1,t6,t7,t8,sc0]
           ·linarith only[bn,vn,eu,ord,sdp,zz,wv,sbad,sold,t9,sc2,t6,t7,t5,sv0,sc0]
          ·linarith only[bn,eu,ord,sdp,zz,wp,sbad,sold,t0,sc2,t2,t6,t7,t8,sc0]
          ·linarith only[t1,t8]
         ·linarith only[bi,iv,eu,sern,so,sdp,sbad,t4,sc2,t6,t7,t5,hl,sc0]
        ·rcases lt_or_ge (r) (11) with t7|t7
         ·linarith only[vn,iv,an,wm,wv,t6,t7,sc1,sc0]
         ·rcases sg2 with t8|t8
          ·rcases lt_or_ge ((u/4)) (2) with t9|t9
           ·rcases lt_or_ge (i) (1) with t10|t10
            ·linarith only[bn,vn,eu,so,an,zn,ord,sdp,wm,sbad,sold,t9,t6,t10,sv1,sc1,sc0]
            ·linarith only[bn,vn,eu,so,an,zn,ord,sdp,wm,sbad,t9,t6,t10,sv1,sc1,hl,sc0]
           ·rcases lt_or_ge ((u/4)) (3) with t10|t10
            ·rcases lt_or_ge ((u/2)) (5) with t11|t11
             ·rcases lt_or_ge (((r-e)/2)) (6) with t12|t12
              ·linarith only[bn,vn,iv,eu,sern,so,an,zn,ord,suhi,wm,t11,t12,t6,sc1,sc0]
              ·rcases lt_or_ge (i) (1) with t13|t13
               ·rcases shu1 with t14|t14
                ·linarith only[bn,vn,eu,sern,so,ord,sdp,zz,sbad,sold,t9,t12,t6,t13,t8,t14,sc0]
                ·linarith only[ii,bi,eu,sern,so,an,ord,sdp,zz,wm,sbad,t9,t12,t6,t8,sv0,t14,sc0]
               ·linarith only[bi,iv,eu,sern,so,ord,sdp,zz,sbad,t9,t12,t6,t13,t8,sv0,hl,sc0]
             ·rcases lt_or_ge (i) (1) with t12|t12
              ·linarith only[bn,vn,eu,so,ord,sdp,sdu,zz,sbad,sold,t2,t11,t12,t6,t8,sc0]
              ·linarith only[vn,eu,so,ord,sdu,zz,wp,sbad,t2,t11,t12,t6,t7,t8,hl,sc0]
            ·linarith only[ii,bi,iv,eu,ord,sdp,zz,wp,sbad,t2,t6,t10,t8,sv0,hl,sc0]
          ·rcases lt_or_ge (i) (1) with t9|t9
           ·rcases lt_or_ge (r) (17) with t10|t10
            ·linarith only[bn,vn,so,an,wm,t9,t2,t10,t8]
            ·rcases lt_or_ge (g) (25) with t11|t11
             ·linarith only[bn,vn,eu,so,an,sdp,wm,sbad,sold,t9,sc2,t11,t10]
             ·linarith only[bn,vn,eu,so,an,sdp,wm,sbad,sold,t9,sc2,t2,t11]
           ·linarith only[bn,vn,eu,so,an,sdp,wm,sbad,t9,sc2,t2,t8,hl]
    ·rcases lt_or_ge ((u/2)) (3) with t3|t3
     ·rcases lt_or_ge (((r-e)/2)) (3) with t4|t4
      ·linarith only[eu,sern,an,zn,ord,suhi,sbg,wm,t3,t4,t2]
      ·rcases lt_or_ge (v) (1) with t5|t5
       ·linarith only[ii,bn,sern,an,zn,ord,sdp,suhi,wm,sbad,sold,t3,t4,sc2,t2,t5,hl]
       ·linarith only[bn,iv,eu,sern,an,sdp,wm,sbad,sold,t4,sc2,t1,t5]
     ·rcases lt_or_ge (((r-e)/2)) (3) with t4|t4
      ·linarith only[ii,vn,eu,sern,an,ord,sulo,sdu,zz,wm,wv,sbad,sold,t3,t4,sc2,hl]
      ·rcases lt_or_ge ((g/16)) (1) with t5|t5
       ·linarith only[bn,eu,sern,so,ord,sdu,zz,wv,wp,sbad,sold,t3,t4,sc2,t5,hl,sc0]
       ·rcases lt_or_ge (i) (1) with t6|t6
        ·rcases lt_or_ge (r) (11) with t7|t7
         ·linarith only[vn,an,wm,wv,t6,t7,t5,sc1,sc0]
         ·rcases lt_or_ge (k) (12) with t8|t8
          ·rcases lt_or_ge (e) (1) with t9|t9
           ·linarith only[bn,vn,so,an,sdp,wm,sbad,sold,t9,t6,t7,t5,t8,sc0]
           ·linarith only[bn,vn,an,wm,sbad,sold,t9,t1,t2,t6,t5,t8,sc1,sc0]
          ·rcases sg2 with t9|t9
           ·rcases lt_or_ge (y) (-1) with t10|t10
            ·linarith only[bn,vn,eu,an,sdp,wm,sbad,sold,t9,t6,t7,t10,t5,sc0]
            ·linarith only[ii,bn,eu,an,sdp,wm,wv,sbad,sold,t9,t10,t5,t8,sc0]
           ·rcases lt_or_ge (2*k-w) (1) with t10|t10
            ·linarith only[bn,vn,eu,sdp,sbad,sold,t1,t2,t6,t10,t5,sc0]
            ·rcases lt_or_ge (y) (-1) with t11|t11
             ·linarith only[bn,vn,eu,an,sdp,wm,wv,sbad,sold,t9,t11,t6,t5,sc0]
             ·linarith only[bn,eu,an,sdp,wm,wv,sbad,sold,t9,t11,t6,t10,t5,sc0]
        ·rcases lt_or_ge (b) (1) with t7|t7
         ·linarith only[vn,eu,an,sdp,wm,wv,sbad,t2,t6,t7,t5,sc1,hl,sc0]
         ·linarith only[vn,iv,eu,an,sdp,wm,wv,sbad,sold,t2,t7,t5,sc1,sc0]
   ·rcases lt_or_ge (2*k-w) (-2) with t2|t2
    ·linarith only[bn,vn,eu,so,an,sdp,sbg,wm,wv,scn,sbad,t1,t2]
    ·rcases lt_or_ge (i) (1) with t3|t3
     ·rcases lt_or_ge (((r-e)/2)) (3) with t4|t4
      ·linarith only[vn,eu,sern,an,sbg,wm,wv,t3,t4]
      ·rcases lt_or_ge (y) (2) with t5|t5
       ·rcases lt_or_ge ((g/16)) (1) with t6|t6
        ·rcases lt_or_ge ((u/2)) (2) with t7|t7
         ·linarith only[suhi,t0,t7,sv0]
         ·linarith only[ii,bi,iv,eu,sern,so,ord,sdp,sdu,zz,sbad,t4,sc2,t1,t6,t7,sc0]
        ·rcases lt_or_ge (y) (1) with t7|t7
         ·rcases lt_or_ge (r) (11) with t8|t8
          ·linarith only[vn,an,wm,wv,t3,t6,t8,sc1,sc0]
          ·rcases sg2 with t9|t9
           ·rcases lt_or_ge ((u/2)) (5) with t10|t10
            ·linarith only[ii,bn,vn,eu,so,an,zn,ord,sdp,suhi,wm,sbad,t1,t6,t10,sc1,sc0]
            ·linarith only[ii,bi,eu,so,ord,sdu,zz,wv,wp,sbad,t9,t1,t6,t10,t8,sc0]
           ·linarith only[ii,bi,vn,eu,so,an,sdp,wm,wv,sbad,t9,t1,t6,sc0]
         ·linarith only[ii,bi,vn,eu,so,an,sdp,wm,wv,sbad,t6,t7,sc1,sc0]
       ·linarith only[ii,bi,vn,eu,sern,so,an,sdp,wm,wv,scn,sbad,t4,t5]
     ·rcases lt_or_ge (b) (1) with t4|t4
      ·linarith only[iv,eu,an,sdp,sbg,wm,wv,sbad,t3,t4,sc2,t1,t2]
      ·linarith only[vn,iv,eu,an,sdp,sbg,wm,wv,sbad,sold,t4,sc2,t2]

set_option maxHeartbeats 13000000 in
private theorem fre80Off72 {i b v k r e w g a z u n D y M Zoff:ℤ}
  (lead:v=1 → a=1) (node:0<g → i≤e) (thick:g=8 → 8≤r → w≤r+4+i)
  (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤y) (mp:0≤M) (spot:Once71 b k r w g a M)
  (Yo:0≤Zoff) (site0:g=8 → r=6 → k=7 → a=1 → 1≤Zoff) :
  0≤93005335*i-13136960*b-87513280*v+48446248*k+24985272*r-6436855*e-31789400*w-11612664*g+11612664*(4*D)+6568480*(a-a%2)+7566276*(g-g%16)+104023*y:=by
 have prev0:=frthin369 lead node thick ft yn ex mp spot
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 have once:=spot.get
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·by_contra! hbad
  have saa1:a≤2*(a/2)+1:=by clear * - ii;omega
  have sbad:93005335*i-13136960*b-87513280*v+48446248*k+24985272*r-6436855*e-31789400*w-11612664*g+11612664*(4*D)+6568480*(2*(a/2))+7566276*(g-g%16)+104023*y≤ -1:=by clear * - hbad;omega
  have scn:0≤(g-g%16):=by clear * - gd g0;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*((u-2*(z/8))/2)-(u-2*(z/8))≤D:=by clear * - lo zd;omega
  have sminus:-w≤k+i:=by clear * - ki zero ii;omega
  have sr2:2*v≤r:=by clear * - ii iv z3 rn;omega
  have sre:e≤r:=by clear * - er rn eu en;omega
  have suhi:(u-2*(z/8))-2*((u-2*(z/8))/2)≤1:=by clear * - ii;omega
  have swv:w≤r+i-2*v:=by clear * - wi ii iv z3;omega
  have szd0:z=8*(z/8):=by clear * - zd;omega
  rcases lt_or_ge (((u-2*(z/8))/2)) (0) with t0|t0
  ·linarith only[bn,vn,iv,eu,so,an,szd0,ord,sdp,suhi,sminus,scn,yn,sbad,saa1,t0,g0]
  ·rcases lt_or_ge ((a/2)) (0) with t1|t1
   ·linarith only[an,saa1,t1]
   ·linarith only[ii,bn,so,szd0,ord,sdu,swv,scn,yn,sbad,sre,t0,g0,wi,sr2,t1]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have ex0:=ex (by clear * - ge;omega)
  by_contra! hbad
  have saa1:a≤2*(a/2)+1:=by clear * - ii;omega
  have sbad:93005335*i-13136960*b-87513280*v+48446248*k+24985272*r-6436855*e-31789400*w-11612664*g+11612664*(4*D)+6568480*(2*(a/2))+7566276*(g-g%16)+104023*y≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have sc2:g-8≤(g-g%16):=by clear * - gd;omega
  have scn:0≤(g-g%16):=by clear * - gd ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*(u/2)-u≤D:=by clear * - lo;omega
  have sev:v≤e:=by clear * - ve ii iv en;omega
  have srg:g+e≤r:=by clear * - gr gd er en eu;omega
  have suhi:u-2*(u/2)≤1:=by clear * - ii;omega
  rcases wf with t0|t0
  ·rcases lt_or_ge ((a/2)) (0) with t1|t1
   ·linarith only[an,saa1,t1]
   ·linarith only[ii,bn,vn,so,sdp,sbg,scn,yn,sbad,t0,t1,gr,srg]
  ·rcases lt_or_ge ((u/2)) (2) with t1|t1
   ·rcases lt_or_ge (w) (14) with t2|t2
    ·rcases lt_or_ge (u) (3) with t3|t3
     ·rcases lt_or_ge ((u/2)) (1) with t4|t4
      ·rcases lt_or_ge ((a/2)) (0) with t5|t5
       ·linarith only[an,saa1,t5]
       ·linarith only[ii,bn,vn,so,zn,ord,sdp,suhi,sbg,scn,yn,sbad,gr,srg,t5,t4]
      ·linarith only[ii,bn,vn,so,zn,ord,sdu,sbg,scn,yn,sbad,saa1,t0,gr,srg,t3,t4]
     ·linarith only[ii,bi,so,ord,sdp,zz,sbg,scn,yn,sbad,sev,saa1,t0,t2,srg,t3]
    ·linarith only[bn,vn,iv,en,so,zn,ord,sdp,suhi,sc2,yn,sbad,saa1,t0,t2,t1,srg]
   ·linarith only[ii,bn,iv,en,so,ord,sdp,sdu,zz,sc2,yn,sbad,saa1,t0,t1,wc,srg]
 ·have ex0:=ex (by clear * - ge;omega)
  have lg:n-n%2≤D:=by clear * - lg;omega
  by_contra! hbad
  have saa1:a≤2*(a/2)+1:=by clear * - ii;omega
  have sbad:93005335*i-13136960*b-87513280*v+48446248*k+24985272*r-6436855*e-31789400*w-11612664*g+11612664*(4*D)+6568480*(2*(a/2))+7566276*(g-g%16)+104023*y≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have sc2:g-8≤(g-g%16):=by clear * - gd;omega
  have scn:0≤(g-g%16):=by clear * - gd ge;omega
  have sd2:n≤D+1:=by clear * - lg;omega
  have sd4:n≤1∨2≤D:=by clear * - lg;omega
  have sgg0:g=8∨16≤g:=by clear * - ge gd;omega
  have snv:a+2*g-w-r≤4*n∨2*g-r-i≤8*n:=by clear * - nv0;omega
  have sre:e≤r:=by clear * - er rn eu en;omega
  rcases snv with t0|t0
  ·linarith only[ii,bn,vn,eu,rn,so,an,zn,ord,sbg,scn,yn,sbad,saa1,t0,sd2,un]
  ·rcases sd4 with t1|t1
   ·linarith only[bn,vn,iv,eu,so,an,zn,ord,sbg,scn,yn,sbad,saa1,t0,t1,sd2,un]
   ·rcases sgg0 with t2|t2
    ·rcases lt_or_ge ((a/2)) (0) with t3|t3
     ·linarith only[an,saa1,t3]
     ·linarith only[ii,bn,vn,en,so,zn,ord,sc2,yn,sbad,sre,t3,t1,t2,un]
    ·linarith only[ii,bn,vn,en,so,an,zn,ord,sc2,yn,sbad,sre,saa1,t0,t2,sd2,un]
 ·have ex0:=ex (by clear * - ge;omega)
  by_contra! hbad
  have saa:2*(a/2)≤a:=by clear * - ii;omega
  have saa1:a≤2*(a/2)+1:=by clear * - ii;omega
  have sbad:93005335*i-13136960*b-87513280*v+48446248*k+24985272*r-6436855*e-31789400*w-11612664*g+11612664*(4*D)+6568480*(2*(a/2))+7566276*(g-g%16)+104023*y≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have sc0:(g-g%16)=16*(g/16):=by clear * - ii;omega
  have sc1:(g-g%16)≤g:=by clear * - ii;omega
  have sc2:g-8≤(g-g%16):=by clear * - gd;omega
  have sc3:g=8∨2*g≤3*(g-g%16):=by clear * - gd ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*(u/2)-u≤D:=by clear * - lo;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sev:v≤e:=by clear * - ve ii iv en;omega
  have sey:e≤0∨a≤0∨1≤ i∨1≤v∨1≤y:=by clear * - ex0 ii vn eu;omega
  have sg2:g≤16∨24≤g:=by clear * - gd;omega
  have sgd0:g=8*(g/8):=by clear * - gd;omega
  have sth2:i≤e:=by clear * - node ge;omega
  have suhi:u-2*(u/2)≤1:=by clear * - ii;omega
  have sulo:0≤u-2*(u/2):=by clear * - ii;omega
  rcases lt_or_ge ((a/2)) (0) with t0|t0
  ·linarith only[an,saa1,t0]
  ·rcases lt_or_ge ((u/2)) (1) with t1|t1
   ·rcases lt_or_ge (((r-e)/2)) (4) with t2|t2
    ·linarith only[bn,vn,iv,eu,sern,so,an,zn,ord,suhi,sbg,wm,t1,t2]
    ·linarith only[ii,bn,vn,en,sern,so,an,zn,ord,sdp,suhi,wm,sc2,t1,yn,sbad,t0,t2]
   ·rcases sc3 with t2|t2
    ·rcases lt_or_ge (D) (0) with t3|t3
     ·rcases lt_or_ge (((r-e)/2)) (4) with t4|t4
      ·rcases lt_or_ge (v) (1) with t5|t5
       ·rcases lt_or_ge (r) (6) with t6|t6
        ·linarith only[bi,vn,iv,eu,ord,sdu,zz,wv,sc2,t1,yn,sbad,t3,t0,t2,t6]
        ·rcases lt_or_ge ((a/2)) (1) with t7|t7
         ·rcases lt_or_ge (((r-e)/2)) (3) with t8|t8
          ·linarith only[eu,sern,t6,t8]
          ·linarith only[ii,bi,sern,ord,sdu,zz,wm,sc2,t1,yn,sbad,t3,saa1,t2,t6,t7,t5,t8]
         ·rcases lt_or_ge (e) (1) with t8|t8
          ·linarith only[sern,sbg,wm,wp,saa,sth2,t7,t4,t8]
          ·rcases lt_or_ge (((r-e)/2)) (3) with t9|t9
           ·linarith only[eu,sern,t6,t9]
           ·rcases sey with t10|t10|t10|t10|t10
            ·linarith only[t10,t8]
            ·linarith only[ii,bi,sern,ord,sdu,zz,wm,sc2,t1,yn,sbad,t3,t2,t7,t5,t10,t9,t8]
            ·linarith only[bi,sern,ord,sdu,zz,wm,wp,sc2,t1,yn,sbad,t3,saa1,t2,t5,t10,t9,t8]
            ·linarith only[t5,t10]
            ·linarith only[ii,bi,sern,ord,sdu,zz,wm,wp,sc2,t1,sbad,t3,saa1,t2,t5,t10,t9,t8]
       ·linarith only[ii,bi,eu,sern,ord,sdu,zz,wm,wv,sc2,t1,yn,sbad,t3,saa1,t2,t5,t4]
      ·rcases lt_or_ge (a) (6) with t5|t5
       ·linarith only[ii,bi,en,sern,ord,sdu,zz,wm,sc2,t1,yn,sbad,t3,sev,saa1,t2,t4,t5]
       ·linarith only[ii,bn,en,so,ord,sdp,sdu,zz,wm,wp,sc2,t1,yn,sbad,saa1,t2,t5]
     ·rcases lt_or_ge (u-2*(u/2)) (1) with t4|t4
      ·rcases lt_or_ge ((u/2)) (2) with t5|t5
       ·rcases lt_or_ge (((r-e)/2)) (3) with t6|t6
        ·linarith only[bn,vn,iv,eu,sern,so,an,zn,ord,sbg,wm,t6,t4,t5]
        ·rcases lt_or_ge (r) (7) with t7|t7
         ·linarith only[bn,vn,sern,so,an,zn,ord,sbg,wm,t7,sth2,t6,t4,t5]
         ·rcases sey with t8|t8|t8|t8|t8
          ·linarith only[ii,bn,vn,so,zn,ord,t7,sc2,yn,sbad,t3,t0,t2,t8,t4,t5]
          ·linarith only[ii,bn,eu,so,ord,sulo,zz,wm,t7,sc2,t1,yn,sbad,t3,t0,t2,t8]
          ·linarith only[bn,vn,eu,so,zn,ord,t7,sc2,yn,sbad,t3,t0,t2,t8,t4,t5]
          ·linarith only[ii,bn,eu,so,zn,ord,t7,sc2,yn,sbad,t3,t0,t2,t8,t4,t5]
          ·linarith only[ii,bn,vn,eu,so,zn,ord,t7,sc2,sbad,t3,t0,t2,t8,t4,t5]
       ·linarith only[ii,bn,vn,so,ord,sulo,zz,wv,wp,sc2,yn,sbad,t3,t0,t2,t5]
      ·rcases lt_or_ge (k) (7) with t5|t5
       ·linarith only[ii,bi,ord,zz,wm,wv,wp,sc2,t1,yn,sbad,t3,saa1,sth2,t2,t4,t5]
       ·linarith only[ii,bi,eu,so,wm,wv,wp,sc2,yn,sbad,t3,saa1,t2,t5]
    ·rcases lt_or_ge ((g/16)) (1) with t3|t3
     ·linarith only[sbg,sc0,t2,t3]
     ·rcases lt_or_ge ((u/2)) (4) with t4|t4
      ·rcases sg2 with t5|t5
       ·rcases lt_or_ge ((u/2)) (3) with t6|t6
        ·linarith only[ii,bn,vn,eu,so,an,zn,ord,sdp,suhi,wm,sc0,sc1,yn,sbad,t0,t6,t3]
        ·linarith only[ii,bn,vn,eu,so,ord,sdp,sulo,zz,wv,sc0,yn,sbad,t0,t6,t5,t3]
       ·rcases lt_or_ge (r) (18) with t6|t6
        ·linarith only[bn,vn,eu,so,an,zn,ord,sdp,suhi,wm,t4,sc0,yn,sbad,t0,t5,t6,t3]
        ·linarith only[ii,bn,vn,eu,so,an,zn,ord,sdp,suhi,wm,t4,sc0,yn,sbad,t0,t6,t3]
      ·rcases lt_or_ge ((g/16)) (2) with t5|t5
       ·rcases lt_or_ge (((r-e)/2)) (8) with t6|t6
        ·linarith only[bi,vn,iv,eu,sern,an,ord,sulo,sdu,zz,wm,wv,t4,sc0,yn,sbad,t6,t0,t3]
        ·rcases lt_or_ge (r) (17) with t7|t7
         ·linarith only[ii,bn,vn,sern,so,ord,sdu,zz,wv,t4,sc0,sc2,yn,sbad,t6,t0,t5,t7]
         ·linarith only[ii,bn,en,so,ord,sdu,zz,wv,t4,wp,sc0,sc2,yn,sbad,t0,t5,t7]
       ·rcases lt_or_ge ((u/2)) (7) with t6|t6
        ·rcases lt_or_ge ((g/8)) (5) with t7|t7
         ·linarith only[ii,bn,vn,eu,so,an,sgd0,sdp,wm,wv,sc0,yn,sbad,t7,t0,t5]
         ·linarith only[ii,bn,vn,eu,so,an,zn,sgd0,ord,sdp,suhi,wm,sc0,yn,sbad,t7,t0,t6,t5]
        ·linarith only[ii,bn,vn,eu,so,an,ord,sdp,sdu,zz,wm,wv,sc2,yn,sbad,t0,t6]

set_option maxHeartbeats 13000000 in
private theorem fre83Off72 {i b v k r e w g a z u n D y M Zoff:ℤ}
  (lead:v=1 → a=1) (node:0<g → i≤e) (thick:g=8 → 8≤r → w≤r+4+i)
  (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤y) (mp:0≤M) (spot:Once71 b k r w g a M)
  (Yo:0≤Zoff) (site0:g=8 → r=6 → k=7 → a=1 → 1≤Zoff) :
  0≤29981687423*i-3739819120*b-27763994436*v+15703776282*k+7420509304*r-1891225879*e-11165555692*w-2737894502*g+2737894502*(4*D)+937568414*(a-a%2)+3313667551*(g-g%16)+3739819120*M+1226356838*Zoff+4987492277*y:=by
 have prev0:=frthin369 lead node thick ft yn ex mp spot
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 have once:=spot.get
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·by_contra! hbad
  have sYp:0≤Zoff:=by clear * - Yo;omega
  have saa1:a≤2*(a/2)+1:=by clear * - ii;omega
  have sbad:29981687423*i-3739819120*b-27763994436*v+15703776282*k+7420509304*r-1891225879*e-11165555692*w-2737894502*g+2737894502*(4*D)+937568414*(2*(a/2))+3313667551*(g-g%16)+3739819120*M+1226356838*Zoff+4987492277*y≤ -1:=by clear * - hbad;omega
  have scn:0≤(g-g%16):=by clear * - gd g0;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*((u-2*(z/8))/2)-(u-2*(z/8))≤D:=by clear * - lo zd;omega
  have smn:0≤M:=by clear * - mp;omega
  have sold:276*i-24*b-394*v+137*k+60*r-15*e-97*w-21*g+21*(4*D)+3*(2*(a/2))+29*(g-g%16)+30*M+48*y≥0:=by clear * - prev0;omega
  have sre:e≤r:=by clear * - er rn eu en;omega
  have suhi:(u-2*(z/8))-2*((u-2*(z/8))/2)≤1:=by clear * - ii;omega
  have szd0:z=8*(z/8):=by clear * - zd;omega
  rcases lt_or_ge (((u-2*(z/8))/2)) (0) with t0|t0
  ·linarith only[ii,bn,iv,eu,ki,so,an,szd0,ord,sdp,suhi,scn,yn,sbad,saa1,smn,sYp,t0,g0]
  ·rcases lt_or_ge ((a/2)) (0) with t1|t1
   ·linarith only[an,saa1,t1]
   ·linarith only[bn,vn,rn,so,szd0,ord,sdu,scn,yn,sbad,sold,sre,smn,sYp,t0,g0,wi,t1]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have ex0:=ex (by clear * - ge;omega)
  by_contra! hbad
  have sYp:0≤Zoff:=by clear * - Yo;omega
  have saa1:a≤2*(a/2)+1:=by clear * - ii;omega
  have sbad:29981687423*i-3739819120*b-27763994436*v+15703776282*k+7420509304*r-1891225879*e-11165555692*w-2737894502*g+2737894502*(4*D)+937568414*(2*(a/2))+3313667551*(g-g%16)+3739819120*M+1226356838*Zoff+4987492277*y≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have scn:0≤(g-g%16):=by clear * - gd ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have smn:0≤M:=by clear * - mp;omega
  have sold:276*i-24*b-394*v+137*k+60*r-15*e-97*w-21*g+21*(4*D)+3*(2*(a/2))+29*(g-g%16)+30*M+48*y≥0:=by clear * - prev0;omega
  have srg:g+e≤r:=by clear * - gr gd er en eu;omega
  have sth2:i≤e:=by clear * - node ge;omega
  rcases wf with t0|t0
  ·rcases lt_or_ge ((a/2)) (0) with t1|t1
   ·linarith only[an,saa1,t1]
   ·linarith only[bn,vn,so,sdp,sbg,scn,yn,sbad,sold,smn,sYp,t0,t1,gr,srg]
  ·rcases lt_or_ge ((a/2)) (0) with t1|t1
   ·linarith only[an,saa1,t1]
   ·rcases lt_or_ge (u) (2) with t2|t2
    ·linarith only[bn,vn,so,zn,ord,sdp,sbg,scn,yn,sbad,sold,smn,sYp,sth2,t1,t2,srg]
    ·linarith only[ii,bi,vn,so,ord,sdp,zz,sbg,scn,sbad,sold,saa1,smn,sYp,sth2,t0,t2,srg]
 ·have ex0:=ex (by clear * - ge;omega)
  have lg:n-n%2≤D:=by clear * - lg;omega
  by_contra! hbad
  have sYp:0≤Zoff:=by clear * - Yo;omega
  have saa1:a≤2*(a/2)+1:=by clear * - ii;omega
  have sbad:29981687423*i-3739819120*b-27763994436*v+15703776282*k+7420509304*r-1891225879*e-11165555692*w-2737894502*g+2737894502*(4*D)+937568414*(2*(a/2))+3313667551*(g-g%16)+3739819120*M+1226356838*Zoff+4987492277*y≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have sc2:g-8≤(g-g%16):=by clear * - gd;omega
  have scn:0≤(g-g%16):=by clear * - gd ge;omega
  have sd2:n≤D+1:=by clear * - lg;omega
  have sd4:n≤1∨2≤D:=by clear * - lg;omega
  have smn:0≤M:=by clear * - mp;omega
  have snv:a+2*g-w-r≤4*n∨2*g-r-i≤8*n:=by clear * - nv0;omega
  have sre:e≤r:=by clear * - er rn eu en;omega
  rcases snv with t0|t0
  ·linarith only[ii,bn,vn,eu,rn,so,an,zn,ord,sbg,scn,yn,sbad,saa1,smn,sYp,t0,sd2,un]
  ·rcases sd4 with t1|t1
   ·linarith only[bn,vn,iv,eu,so,an,zn,ord,sbg,scn,yn,sbad,saa1,smn,sYp,t0,t1,sd2,un]
   ·rcases lt_or_ge ((a/2)) (0) with t2|t2
    ·linarith only[an,saa1,t2]
    ·linarith only[ii,bn,vn,rn,so,zn,ord,scn,sc2,yn,sbad,sre,smn,sYp,t1,t2,un]
 ·have ex0:=ex (by clear * - ge;omega)
  by_contra! hbad
  have sYp:0≤Zoff:=by clear * - Yo;omega
  have saa:2*(a/2)≤a:=by clear * - ii;omega
  have saa1:a≤2*(a/2)+1:=by clear * - ii;omega
  have sbad:29981687423*i-3739819120*b-27763994436*v+15703776282*k+7420509304*r-1891225879*e-11165555692*w-2737894502*g+2737894502*(4*D)+937568414*(2*(a/2))+3313667551*(g-g%16)+3739819120*M+1226356838*Zoff+4987492277*y≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have sc0:(g-g%16)=16*(g/16):=by clear * - ii;omega
  have sc2:g-8≤(g-g%16):=by clear * - gd;omega
  have sc3:g=8∨2*g≤3*(g-g%16):=by clear * - gd ge;omega
  have scn:0≤(g-g%16):=by clear * - gd ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*(u/2)-u≤D:=by clear * - lo;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sey:e≤0∨a≤0∨1≤ i∨1≤v∨1≤y:=by clear * - ex0 ii vn eu;omega
  have sg2:g≤16∨24≤g:=by clear * - gd;omega
  have smark:b≤0∨g≥16∨r≤6∨8≤r∨w≤12∨14≤w∨k≤5∨7≤k∨1≤M:=by clear * - once wm gd ge bi ii iv vn;omega
  have smn:0≤M:=by clear * - mp;omega
  have sold:276*i-24*b-394*v+137*k+60*r-15*e-97*w-21*g+21*(4*D)+3*(2*(a/2))+29*(g-g%16)+30*M+48*y≥0:=by clear * - prev0;omega
  have ssite:g≥16∨r≤5∨7≤r∨w≤10∨12≤w∨k≤6∨8≤k∨1≤Zoff:=by clear * - site0 wm gd ge;omega
  have sth1:v≤0∨a=1:=by clear * - lead ii iv;omega
  have sth2:i≤e:=by clear * - node ge;omega
  have suhi:u-2*(u/2)≤1:=by clear * - ii;omega
  have sulo:0≤u-2*(u/2):=by clear * - ii;omega
  rcases lt_or_ge ((a/2)) (0) with t0|t0
  ·linarith only[an,saa1,t0]
  ·rcases lt_or_ge ((u/2)) (1) with t1|t1
   ·rcases lt_or_ge (((r-e)/2)) (4) with t2|t2
    ·linarith only[bn,vn,iv,eu,sern,so,an,zn,ord,suhi,sbg,wm,t1,t2]
    ·linarith only[ii,bn,vn,en,sern,so,zn,ord,sdp,suhi,sbg,sc2,yn,sbad,smn,sYp,t0,t1,t2]
   ·rcases sc3 with t2|t2
    ·rcases lt_or_ge (((r-e)/2)) (3) with t3|t3
     ·rcases lt_or_ge (D) (0) with t4|t4
      ·linarith only[bi,vn,iv,eu,sern,ord,sdu,zz,sbg,wv,sc2,yn,sbad,smn,sYp,t0,t1,t3,t4]
      ·rcases lt_or_ge (u-2*(u/2)) (1) with t5|t5
       ·rcases lt_or_ge ((u/2)) (2) with t6|t6
        ·linarith only[bn,vn,iv,eu,sern,so,an,zn,ord,sbg,wm,t6,t5,t3]
        ·linarith only[bi,vn,iv,eu,sern,ord,sulo,zz,sbg,wv,sc2,yn,sbad,smn,sYp,t0,t6,t3,t4]
       ·linarith only[bi,vn,iv,eu,sern,ord,zz,sbg,wv,sc2,yn,sbad,smn,sYp,t0,t1,t3,t4,t5]
     ·rcases lt_or_ge (2*r-w) (1) with t4|t4
      ·linarith only[ii,sern,wp,sth2,t2,t3,t4]
      ·rcases lt_or_ge (D) (0) with t5|t5
       ·rcases lt_or_ge ((a/2)) (2) with t6|t6
        ·rcases lt_or_ge (k) (7) with t7|t7
         ·linarith only[ord,sdu,zz,wm,saa1,t6,t1,t2,t7,t4,t5]
         ·rcases ssite with t8|t8|t8|t8|t8|t8|t8|t8
          ·linarith only[t2,t8]
          ·linarith only[ii,sern,sth2,t3,t8]
          ·rcases sey with t9|t9|t9|t9|t9
           ·linarith only[ii,bi,vn,sdp,wm,sc2,sbad,sold,saa1,smn,sYp,t6,t2,t7,t8,t9]
           ·linarith only[ii,bi,iv,eu,ord,sdu,zz,wm,sc2,yn,sbad,smn,sYp,t0,t1,t2,t8,t5,t9]
           ·linarith only[bi,iv,en,so,sdp,wp,sc2,yn,sbad,smn,sYp,t0,t2,t7,t9]
           ·linarith only[bi,iv,eu,so,sdp,wv,sc2,sbad,sold,smn,sYp,t0,t2,t7,t9]
           ·rcases sth1 with t10|t10
            ·linarith only[ii,bi,eu,sdp,wm,sc2,sbad,saa1,smn,sYp,t6,t2,t7,t8,t10,t9]
            ·linarith only[ii,bi,iv,eu,ord,sdu,zz,wm,sc2,sbad,smn,sYp,t0,t1,t2,t8,t10,t5,t9]
          ·linarith only[ii,bi,vn,sern,ord,sdu,zz,sbg,wv,sc2,yn,sbad,smn,sYp,t0,t1,t3,t8,t5]
          ·rcases lt_or_ge (r) (7) with t9|t9
           ·linarith only[sern,wp,sth2,t2,t9,t3,t8]
           ·rcases sey with t10|t10|t10|t10|t10
            ·linarith only[ii,bi,vn,sdp,wm,sc2,sbad,sold,saa1,smn,sYp,t6,t2,t7,t9,t10]
            ·linarith only[ii,bi,vn,eu,sdp,wm,sc2,sbad,sold,saa1,smn,sYp,t2,t7,t9,t10]
            ·linarith only[bi,iv,en,so,sdp,wp,sc2,yn,sbad,smn,sYp,t0,t2,t7,t10]
            ·linarith only[bi,iv,eu,so,sdp,wv,sc2,sbad,sold,smn,sYp,t0,t2,t8,t10]
            ·rcases sth1 with t11|t11
             ·linarith only[ii,bi,sdp,wm,wp,sc2,sbad,saa1,smn,sYp,t6,t2,t7,t9,t11,t10]
             ·linarith only[wm,t2,t9,t8,t11]
          ·linarith only[t7,t8]
          ·linarith only[ii,bi,vn,en,sdp,wp,sc2,yn,sbad,sold,smn,sYp,t0,t2,t8]
          ·linarith only[ii,bi,vn,en,sern,sdp,wm,sc2,sbad,sold,saa1,smn,t2,t7,t3,t8,t4]
        ·rcases lt_or_ge (y) (1) with t7|t7
         ·rcases lt_or_ge ((g/16)) (1) with t8|t8
          ·rcases lt_or_ge (k) (7) with t9|t9
           ·rcases smark with t10|t10|t10|t10|t10|t10|t10|t10|t10
            ·linarith only[iv,ord,sdu,zz,wm,wp,sc2,yn,sbad,saa,smn,sYp,sth2,t6,t1,t2,t5,t9,t10]
            ·linarith only[t2,t10]
            ·linarith only[bi,iv,ord,sdu,zz,sbg,wm,wp,sc2,yn,sbad,saa,smn,sYp,sth2,t6,t1,t5,t10]
            ·linarith only[vn,iv,ord,sdu,zz,wp,sth2,t1,t2,t5,t9,t10]
            ·linarith only[sern,ord,sdu,zz,wp,sth2,t1,t2,t3,t5,t9,t10]
            ·linarith only[bi,vn,iv,en,sdp,wm,wp,sc0,sbad,sold,saa1,sYp,t2,t8,t9,t10,t7]
            ·linarith only[vn,iv,en,sern,ord,sdu,zz,wp,t1,t2,t3,t5,t10]
            ·linarith only[t9,t10]
            ·linarith only[bi,iv,ord,sdu,zz,wm,wp,scn,yn,sbad,saa,sYp,sth2,t6,t1,t2,t5,t9,t10]
           ·linarith only[bi,vn,en,sdp,wm,wp,scn,yn,sbad,sold,saa,smn,sYp,t6,t2,t9]
          ·linarith only[bn,vn,en,so,sdp,wm,wp,sc0,yn,sbad,sold,saa,smn,sYp,t6,t2,t8]
         ·rcases lt_or_ge (i) (1) with t8|t8
          ·linarith only[bi,vn,ord,sdu,zz,wm,wp,scn,sbad,sold,saa,smn,sYp,sth2,t6,t1,t2,t8,t5]
          ·linarith only[bi,iv,ord,sdu,zz,wm,wp,scn,sbad,saa,smn,sYp,sth2,t6,t1,t2,t8,t5,t7]
       ·rcases lt_or_ge (u-2*(u/2)) (1) with t6|t6
        ·rcases lt_or_ge ((u/2)) (2) with t7|t7
         ·rcases lt_or_ge (k) (5) with t8|t8
          ·rcases lt_or_ge ((a/2)) (1) with t9|t9
           ·linarith only[bn,vn,sern,so,ord,sulo,zz,wm,saa1,sth2,t1,t2,t3,t9,t8]
           ·linarith only[vn,iv,sern,so,zn,ord,sbg,wm,scn,yn,sbad,sold,saa,smn,sYp,t6,t3,t7,t9,t5]
          ·linarith only[ii,bi,vn,eu,sern,zn,ord,scn,sbad,sold,smn,sYp,t0,t6,t2,t3,t7,t5,t8]
         ·linarith only[ii,bi,iv,en,sern,ord,sulo,zz,wp,scn,yn,sbad,smn,sYp,t0,t2,t3,t7,t5]
        ·linarith only[bi,vn,iv,eu,ord,zz,wm,wp,scn,sbad,sold,saa1,smn,sYp,t6,t1,t2,t4,t5]
    ·rcases lt_or_ge ((u/2)) (4) with t3|t3
     ·rcases lt_or_ge ((g/16)) (1) with t4|t4
      ·linarith only[sbg,sc0,t4,t2]
      ·rcases sg2 with t5|t5
       ·linarith only[ii,bn,vn,eu,so,an,sdp,wm,wv,sc0,yn,sbad,smn,sYp,t0,t4,t5]
       ·linarith only[bn,vn,iv,eu,so,an,zn,ord,sdp,suhi,wm,sc0,yn,sbad,smn,sYp,t0,t3,t4,t5]
     ·rcases lt_or_ge ((g/16)) (2) with t4|t4
      ·rcases lt_or_ge (i) (1) with t5|t5
       ·rcases lt_or_ge (((r-e)/2)) (8) with t6|t6
        ·linarith only[bi,vn,eu,sern,ord,sulo,sdu,zz,wv,wp,sc2,yn,sbad,smn,sYp,t0,t6,t3,t5]
        ·rcases lt_or_ge (r) (17) with t7|t7
         ·linarith only[ii,bn,vn,sern,so,ord,sdu,zz,wv,sc2,yn,sbad,smn,sYp,t0,t6,t3,t2,t7]
         ·linarith only[ii,bn,en,so,ord,sdu,zz,wv,wp,sc0,sc2,yn,sbad,smn,sYp,t0,t3,t4,t7]
       ·linarith only[bn,vn,eu,so,ord,sdu,zz,wv,wp,sc0,sc2,yn,sbad,smn,sYp,t0,t3,t4,t5]
      ·linarith only[ii,bn,vn,eu,so,an,sdp,wm,wv,sc0,sc2,yn,sbad,smn,sYp,t0,t4]

set_option maxHeartbeats 13000000 in
private theorem frz3thin72Cost72 {i b v k r e w g a z u n D y:ℤ} (pol:g=0 → w≤0 ∨ 1 ≤ i ∨ 2≤ a) (src:g=0 → e=1 → i+v=0) (mid:Middle69 i v k r e w g a) (ft:Frame 3 1 i b v k r e w g a z u n D) (hf:HFlat g z u n (2*D))
  (rise:g=8→z=0→u%4=0→2≤D) (yn:0≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤ y)
  (flat:g=8 → z=0 → 0<u → u%4≤1) (lead:v=1 → a=1)
  (node:0<g → i≤e) (thick:g=8 → 8≤r → w≤r+4+i) :
  0≤2898628728*k+624439944*r-1307979208*e-1248879888*w-724657182*g+7092410376*i-2943538560*b-4101235584*v+483104788*(2*D)+22454916*(a-a%2)+362328591*(g-g%16)+1363200*y:=by
 have prev0:=frz3high70 pol src mid ft hf rise yn ex
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 unfold HFlat at hf
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have sx0:=src g0
  have px0:=pol g0
  by_contra! hbad
  have saa1:a≤2*(a/2)+1:=by clear * - ii;omega
  have sbad:7092410376*i-2943538560*b-4101235584*v+2898628728*k+624439944*r-1307979208*e-1248879888*w-724657182*g+483104788*(2*D)+22454916*(2*(a/2))+362328591*(g-g%16)+1363200*y≤ -1:=by clear * - hbad;omega
  have scn:0≤(g-g%16):=by clear * - gd g0;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*((u-4*(z/8))/2)-(u-4*(z/8))≤D:=by clear * - lo zd;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sev:e+i+v≤1:=by clear * - sx0 ii vn eu iv;omega
  have sminus:-w≤k+i:=by clear * - ki zero ii;omega
  have sold:160*i-60*b-92*v+64*k+15*r-49*e-30*w-12*g+8*(2*D)+7*(g-g%16)+9*y≥0:=by clear * - prev0;omega
  have sre:e≤r:=by clear * - er rn eu en;omega
  have suhi:(u-4*(z/8))-2*((u-4*(z/8))/2)≤1:=by clear * - ii;omega
  have sulo:0≤(u-4*(z/8))-2*((u-4*(z/8))/2):=by clear * - ii;omega
  have swv:w≤r+i-2*v:=by clear * - wi ii iv z3;omega
  have szd0:z=8*(z/8):=by clear * - zd;omega
  rcases lt_or_ge ((a/2)) (0) with t0|t0
  ·linarith only[an,saa1,t0]
  ·rcases lt_or_ge (((u-4*(z/8))/2)) (0) with t1|t1
   ·rcases lt_or_ge (((r-e)/2)) (1) with t2|t2
    ·linarith only[vn,sern,szd0,ord,suhi,sev,sminus,t1,t2]
    ·rcases lt_or_ge (((u-4*(z/8))/2)) (-1) with t3|t3
     ·linarith only[ii,bi,eu,sern,ki,so,szd0,ord,sdp,suhi,scn,yn,sbad,t3,t0,g0,t2]
     ·rcases lt_or_ge (k) (1) with t4|t4
      ·linarith only[ii,bi,vn,eu,sern,so,szd0,ord,sdu,scn,yn,sbad,t3,t0,g0,t2,t4]
      ·linarith only[ii,bi,eu,sern,so,szd0,ord,sdp,suhi,scn,yn,sbad,t0,t1,g0,t2,t4]
   ·rcases lt_or_ge (k) (1) with t2|t2
    ·linarith only[ii,bi,vn,so,szd0,ord,sulo,sdu,scn,sbad,sold,sre,t0,t2,t1,g0]
    ·rcases lt_or_ge (D) (0) with t3|t3
     ·linarith only[ii,bi,eu,so,szd0,ord,sdu,swv,scn,sbad,sold,t3,t0,t1,wi,g0]
     ·linarith only[ii,bi,eu,so,szd0,ord,sdu,swv,scn,sbad,sold,t3,t0,t2,t1,g0]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have ex0:=ex (by clear * - ge;omega)
  by_contra! hbad
  have saa1:a≤2*(a/2)+1:=by clear * - ii;omega
  have sbad:7092410376*i-2943538560*b-4101235584*v+2898628728*k+624439944*r-1307979208*e-1248879888*w-724657182*g+483104788*(2*D)+22454916*(2*(a/2))+362328591*(g-g%16)+1363200*y≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have sc2:g-8≤(g-g%16):=by clear * - gd;omega
  have scn:0≤(g-g%16):=by clear * - gd ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*(u/2)-u≤D:=by clear * - lo;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sflat:16≤g∨u≤0∨u≤4*(u/4)+1:=by clear * - flat gd ge zz;omega
  have smc:g=8∨2*g≤3*(g-g%16):=by clear * - ge gd;omega
  have sold:160*i-60*b-92*v+64*k+15*r-49*e-30*w-12*g+8*(2*D)+7*(g-g%16)+9*y≥0:=by clear * - prev0;omega
  have srg:g+e≤r:=by clear * - gr gd er en eu;omega
  have srise:16≤g∨4*(u/4)+1≤u∨2≤D:=by clear * - rise zz ge gd;omega
  have suhi:u-2*(u/2)≤1:=by clear * - ii;omega
  rcases far with t0|t0
  ·rcases lt_or_ge ((a/2)) (0) with t1|t1
   ·linarith only[an,saa1,t1]
   ·rcases srise with t2|t2|t2
    ·linarith only[ii,bi,vn,eu,so,sdp,sc2,yn,sbad,t0,t2,t1,gr]
    ·rcases lt_or_ge ((u/2)) (0) with t3|t3
     ·rcases lt_or_ge (k) (3) with t4|t4
      ·linarith only[ii,bi,vn,eu,so,sdp,sbg,scn,yn,sbad,t0,t4,t1]
      ·rcases lt_or_ge (v) (1) with t5|t5
       ·rcases smc with t6|t6
        ·linarith only[ii,bi,eu,so,zn,ord,sdp,suhi,sc2,yn,sbad,t3,t4,t1,t5,t6]
        ·linarith only[ii,bi,vn,eu,so,zn,ord,sdp,suhi,yn,sbad,t3,t4,t1,gr,t6]
       ·linarith only[ii,bi,eu,so,zn,ord,sdp,suhi,sbg,scn,yn,sbad,t3,t0,t1,t5]
     ·rcases lt_or_ge (k) (4) with t4|t4
      ·linarith only[bi,vn,eu,so,ord,sdu,zz,sbg,scn,yn,sbad,t3,t0,t1,srg,t4]
      ·rcases lt_or_ge ((u/4)) (1) with t5|t5
       ·rcases sflat with t6|t6|t6
        ·linarith only[ii,bi,vn,eu,so,sdp,sc2,yn,sbad,t1,t6,srg,t4]
        ·linarith only[ii,bi,eu,so,zn,ord,sdu,sbg,sc2,yn,sbad,t3,t1,t6,srg,t4]
        ·rcases lt_or_ge (v) (1) with t7|t7
         ·rcases lt_or_ge (((r-e)/2)) (5) with t8|t8
          ·linarith only[ii,bi,eu,sern,zn,ord,sdp,sc2,yn,sbad,t7,t1,gr,t6,t5,t4,t8]
          ·rcases smc with t9|t9
           ·linarith only[ii,bi,vn,eu,sern,so,sdp,sc2,yn,sbad,t1,t4,t8,t9]
           ·linarith only[ii,bi,vn,eu,sern,so,zn,ord,sdp,yn,sbad,t0,t1,t6,t5,t8,t9]
         ·linarith only[ii,bi,eu,so,zn,ord,sdp,scn,yn,sbad,t0,t7,t1,t6,t5,t4]
       ·linarith only[ii,bi,vn,eu,so,ord,sdp,zz,sbg,scn,sbad,sold,t2,t1,t5,srg]
    ·linarith only[ii,bi,vn,eu,ki,so,scn,sc2,sbad,sold,t2,t1,srg]
  ·linarith only[ii,bi,vn,eu,ki,so,an,sdp,sbg,scn,yn,sbad,saa1,t0]
 ·have ex0:=ex (by clear * - ge;omega)
  by_contra! hbad
  have saa1:a≤2*(a/2)+1:=by clear * - ii;omega
  have sbad:7092410376*i-2943538560*b-4101235584*v+2898628728*k+624439944*r-1307979208*e-1248879888*w-724657182*g+483104788*(2*D)+22454916*(2*(a/2))+362328591*(g-g%16)+1363200*y≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have sc0:(g-g%16)=16*(g/16):=by clear * - ii;omega
  have sc1:(g-g%16)≤g:=by clear * - ii;omega
  have sc2:g-8≤(g-g%16):=by clear * - gd;omega
  have scn:0≤(g-g%16):=by clear * - gd ge;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sgd0:g=8*(g/8):=by clear * - gd;omega
  have shf:16≤g∨2≤D:=by clear * - hf zz un np ge gd;omega
  have shf2:16≤g∨n≤3∨6≤D:=by clear * - hf zz un np ge gd;omega
  have skv:e+2*v-i≤k:=by clear * - ii iv bn so kn er rn en eu vr ve;omega
  have smc:g=8∨2*g≤3*(g-g%16):=by clear * - ge gd;omega
  have snv:a+2*g-w-r≤2*n∨2*g-r-i≤4*n:=by clear * - nv0;omega
  have sold:160*i-60*b-92*v+64*k+15*r-49*e-30*w-12*g+8*(2*D)+7*(g-g%16)+9*y≥0:=by clear * - prev0;omega
  have sre:e≤r:=by clear * - er rn eu en;omega
  have sth2:i≤e:=by clear * - node ge;omega
  rcases lt_or_ge ((a/2)) (0) with t0|t0
  ·linarith only[an,saa1,t0]
  ·rcases lt_or_ge (D) (3) with t1|t1
   ·rcases lt_or_ge (((r-e)/2)) (2) with t2|t2
    ·rcases lt_or_ge (k) (1) with t3|t3
     ·linarith only[vn,iv,eu,so,ord,zz,sbg,scn,yn,sbad,t3,t0,un,t1,lg]
     ·linarith only[bi,iv,eu,sern,zn,ord,sbg,scn,yn,sbad,t3,t0,t2,un,t1,lg]
    ·rcases shf with t3|t3
     ·linarith only[ii,bi,vn,eu,so,ord,zz,sc2,yn,sbad,t3,t0,un,t1,lg]
     ·rcases smc with t4|t4
      ·rcases lt_or_ge (k) (2) with t5|t5
       ·linarith only[bi,vn,sern,so,ord,zz,sc2,yn,sbad,sth2,t3,t0,t2,un,t4,t5]
       ·rcases lt_or_ge (v) (1) with t6|t6
        ·rcases lt_or_ge (((r-e)/2)) (3) with t7|t7
         ·linarith only[ii,bi,eu,sern,zn,ord,sc2,yn,sbad,t3,t0,un,t7,t6,t4,t5]
         ·linarith only[ii,bi,vn,eu,sern,so,ord,zz,sc2,yn,sbad,t3,t0,un,t7,t4]
        ·linarith only[ii,bi,eu,sern,so,ord,zz,sc2,yn,sbad,t3,t0,t2,un,t6,t4]
      ·linarith only[ii,bi,vn,eu,sern,so,ord,zz,yn,sbad,t0,t2,un,lg,t4]
   ·rcases smc with t2|t2
    ·rcases lt_or_ge (k) (1) with t3|t3
     ·rcases lt_or_ge (y) (4) with t4|t4
      ·rcases lt_or_ge ((g/16)) (1) with t5|t5
       ·rcases lt_or_ge (i) (1) with t6|t6
        ·rcases lt_or_ge (D) (5) with t7|t7
         ·linarith only[bn,vn,en,ord,zz,sbg,sc0,sold,sre,t3,un,t5,t6,t4,t7]
         ·rcases lt_or_ge (y) (2) with t8|t8
          ·rcases lt_or_ge (D) (6) with t9|t9
           ·linarith only[bn,vn,en,rn,ord,zz,sbg,sc0,sold,t3,un,t5,t6,t8,t9]
           ·linarith only[ii,bi,vn,so,ord,zz,scn,sbad,sold,sre,t3,t0,t2,un,t9]
          ·rcases snv with t9|t9
           ·rcases shf2 with t10|t10|t10
            ·linarith only[t2,t10]
            ·linarith only[bn,vn,so,an,ord,zz,sbg,t3,un,t10,t9,t6]
            ·linarith only[ii,bi,vn,so,ord,zz,scn,sbad,sre,t3,t0,t2,un,t10,t8]
           ·rcases shf2 with t10|t10|t10
            ·linarith only[t2,t10]
            ·linarith only[bn,vn,so,ord,zz,sbg,t3,un,t9,t6,t10]
            ·linarith only[ii,bi,vn,so,ord,zz,scn,sbad,sre,t3,t0,t2,un,t10,t8]
        ·rcases lt_or_ge (((r-e)/2)) (1) with t7|t7
         ·rcases lt_or_ge (y) (2) with t8|t8
          ·rcases lt_or_ge (b) (1) with t9|t9
           ·linarith only[vn,en,sern,zn,skv,ord,scn,sbad,sold,t0,t2,un,t1,t9,t6,t7]
           ·rcases lt_or_ge (D) (4) with t10|t10
            ·linarith only[vn,iv,sern,ord,zz,sbg,sc0,sold,t3,un,t9,lg,t5,t8,t7,t10]
            ·linarith only[bi,vn,sern,zn,skv,ord,scn,sbad,sold,sth2,t0,t2,un,t6,t7,t10]
          ·rcases snv with t9|t9
           ·rcases shf2 with t10|t10|t10
            ·linarith only[t2,t10]
            ·linarith only[vn,iv,eu,sern,an,zn,skv,ord,sbg,un,t10,t7,t9]
            ·linarith only[bi,vn,en,sern,zn,skv,ord,scn,sbad,t0,t2,un,t6,t8,t10,t7]
           ·rcases shf2 with t10|t10|t10
            ·linarith only[t2,t10]
            ·linarith only[bi,vn,iv,sern,zn,skv,ord,sbg,scn,sbad,t0,un,lg,t10,t8,t9,t7]
            ·linarith only[bi,vn,en,sern,zn,skv,ord,scn,sbad,t0,t2,un,t6,t10,t8,t7]
         ·linarith only[bi,vn,sern,so,ord,zz,scn,yn,sbad,t3,t0,t2,un,t1,t6,t7]
       ·linarith only[ii,bi,vn,eu,rn,so,ord,zz,sc0,yn,sbad,t0,t2,un,t1,t5]
      ·rcases snv with t5|t5
       ·rcases shf2 with t6|t6|t6
        ·linarith only[t2,t6]
        ·linarith only[bn,vn,iv,so,an,ord,zz,sbg,t3,un,t6,t5]
        ·linarith only[ii,bi,vn,so,ord,zz,scn,sbad,sre,t3,t0,t2,un,t6,t4]
       ·rcases shf2 with t6|t6|t6
        ·linarith only[t2,t6]
        ·linarith only[vn,iv,eu,so,ord,zz,sbg,scn,sbad,t3,t0,un,t1,t6,t4,t5]
        ·linarith only[ii,bi,vn,so,ord,zz,scn,sbad,sre,t3,t0,t2,un,t6,t4]
     ·rcases lt_or_ge (y) (6) with t4|t4
      ·rcases lt_or_ge (v) (1) with t5|t5
       ·rcases lt_or_ge (((r-e)/2)) (2) with t6|t6
        ·rcases lt_or_ge (e) (1) with t7|t7
         ·linarith only[ii,bi,sern,zn,ord,scn,yn,sbad,t3,t0,t2,un,t1,t7,t5,t6]
         ·rcases lt_or_ge (i) (1) with t8|t8
          ·rcases lt_or_ge (((r-e)/2)) (1) with t9|t9
           ·rcases lt_or_ge (D) (4) with t10|t10
            ·linarith only[eu,sern,sbg,lg,t10,t9,t8]
            ·linarith only[ii,bi,eu,sern,zn,ord,scn,yn,sbad,t3,t0,t2,un,t10,t5,t9]
           ·rcases lt_or_ge (k) (2) with t10|t10
            ·rcases lt_or_ge ((g/16)) (1) with t11|t11
             ·rcases lt_or_ge (D) (4) with t12|t12
              ·linarith only[bn,vn,sern,ord,zz,sbg,sc0,sold,t12,un,t4,t11,t7,t10,t9,t8]
              ·rcases lt_or_ge (y) (4) with t13|t13
               ·rcases lt_or_ge (D) (5) with t14|t14
                ·linarith only[bn,vn,sern,ord,zz,sbg,t13,sc0,sold,un,t14,t11,t7,t10,t9,t8]
                ·linarith only[ii,bi,eu,sern,zn,ord,scn,yn,sbad,t3,t0,t2,un,t14,t5,t6]
               ·rcases snv with t14|t14
                ·rcases shf2 with t15|t15|t15
                 ·linarith only[t2,t15]
                 ·linarith only[eu,sern,an,zn,ord,sbg,t3,un,t14,t15,t6]
                 ·linarith only[ii,bi,eu,sern,zn,ord,t13,scn,sbad,t3,t0,t2,un,t15,t5,t6]
                ·rcases shf2 with t15|t15|t15
                 ·linarith only[t2,t15]
                 ·linarith only[eu,sern,sbg,t15,t14,t6,t8]
                 ·linarith only[ii,bi,eu,sern,zn,ord,t13,scn,sbad,t3,t0,t2,un,t15,t5,t6]
             ·linarith only[sc0,sc1,t2,t11]
            ·linarith only[ii,bi,eu,sern,zn,ord,scn,yn,sbad,t0,t2,un,t1,t5,t10,t6]
          ·linarith only[bi,eu,sern,zn,ord,scn,yn,sbad,t3,t0,t2,un,t1,t5,t6,t8]
        ·rcases lt_or_ge (k) (2) with t7|t7
         ·linarith only[ii,bi,vn,sern,so,ord,zz,scn,sbad,sold,t0,t2,un,t1,t6,t7]
         ·linarith only[ii,bi,eu,so,zn,ord,scn,yn,sbad,t0,t2,un,t1,t5,t7]
       ·linarith only[ii,bi,so,zn,skv,ord,scn,yn,sbad,t0,t2,un,t1,lg,t5]
      ·rcases snv with t5|t5
       ·rcases shf2 with t6|t6|t6
        ·linarith only[t2,t6]
        ·linarith only[ii,bi,vn,eu,so,an,zn,ord,sbg,scn,sbad,t0,un,t1,t4,t5,t6]
        ·linarith only[ii,bi,eu,so,zn,ord,scn,sbad,sre,t3,t0,t2,un,t4,t6]
       ·rcases shf2 with t6|t6|t6
        ·linarith only[t2,t6]
        ·rcases lt_or_ge (((r-e)/2)) (2) with t7|t7
         ·linarith only[bi,iv,eu,sern,zn,ord,sbg,scn,sbad,t3,t0,un,t1,t5,t4,t6,t7]
         ·rcases lt_or_ge (k) (2) with t8|t8
          ·linarith only[ii,bi,vn,sern,so,ord,zz,scn,sbad,t0,t2,t8,un,t1,t4,t7]
          ·rcases lt_or_ge (v) (1) with t9|t9
           ·linarith only[ii,bi,eu,so,zn,ord,scn,sbad,t0,t2,t8,un,t1,t4,t9]
           ·linarith only[ii,bi,eu,sern,so,ord,zz,scn,sbad,t0,t2,un,t1,t4,t7,t9]
        ·linarith only[ii,bi,eu,so,zn,ord,scn,sbad,sre,t3,t0,t2,un,t4,t6]
    ·rcases lt_or_ge (y) (1) with t3|t3
     ·rcases lt_or_ge (e) (1) with t4|t4
      ·linarith only[ii,bi,vn,rn,so,ord,zz,yn,sbad,t0,t2,un,t4,lg]
      ·rcases lt_or_ge (i) (1) with t5|t5
       ·rcases lt_or_ge (k) (2) with t6|t6
        ·rcases lt_or_ge ((g/8)) (4) with t7|t7
         ·rcases lt_or_ge (D) (11) with t8|t8
          ·rcases lt_or_ge ((g/8)) (3) with t9|t9
           ·linarith only[bi,vn,sgd0,t3,ord,zz,t6,sbad,sold,t0,t2,un,t4,lg,t9,t5]
           ·linarith only[bn,vn,so,sgd0,ord,zz,t6,un,t8,lg,t9,t5]
          ·linarith only[ii,bi,vn,so,zn,sgd0,skv,ord,yn,sbad,t0,t2,t7,un,t4,t8]
         ·linarith only[ii,bi,vn,eu,so,zn,sgd0,skv,ord,sc2,yn,sbad,t0,t7,un,lg]
        ·linarith only[ii,bi,vn,eu,so,zn,ord,t6,yn,sbad,t0,t2,un,lg]
       ·linarith only[bi,vn,eu,so,zn,skv,ord,yn,sbad,t0,t2,un,lg,t5]
     ·rcases lt_or_ge ((g/16)) (1) with t4|t4
      ·linarith only[ii,bi,vn,en,so,zn,skv,t3,ord,sc0,sbad,t0,t2,un,t1,t4]
      ·rcases lt_or_ge (D) (11) with t5|t5
       ·rcases lt_or_ge ((g/8)) (3) with t6|t6
        ·linarith only[ii,bi,vn,eu,so,zn,sgd0,skv,t3,ord,sc0,t6,sbad,t0,un,lg,t4]
        ·rcases lt_or_ge (k) (2) with t7|t7
         ·linarith only[bi,vn,eu,so,sgd0,t3,ord,zz,sc0,t6,sbad,t0,t7,un,t5,lg,t4]
         ·linarith only[ii,bi,vn,eu,so,zn,t3,ord,sc0,sc2,sbad,t0,t7,un,lg,t4]
       ·rcases lt_or_ge ((g/8)) (4) with t6|t6
        ·rcases lt_or_ge (k) (1) with t7|t7
         ·linarith only[ii,bi,vn,so,zn,skv,t3,ord,sc0,sc2,sbad,t0,t7,un,lg,t4]
         ·linarith only[ii,bi,vn,so,zn,sgd0,skv,t3,ord,t6,sc0,sbad,t0,t7,un,t5,t4]
        ·linarith only[ii,bi,vn,eu,so,zn,sgd0,skv,t3,ord,t6,sc2,sbad,t0,un,lg]
 ·have ex0:=ex (by clear * - ge;omega)
  by_contra! hbad
  have saa1:a≤2*(a/2)+1:=by clear * - ii;omega
  have sbad:7092410376*i-2943538560*b-4101235584*v+2898628728*k+624439944*r-1307979208*e-1248879888*w-724657182*g+483104788*(2*D)+22454916*(2*(a/2))+362328591*(g-g%16)+1363200*y≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have sc0:(g-g%16)=16*(g/16):=by clear * - ii;omega
  have sc2:g-8≤(g-g%16):=by clear * - gd;omega
  have scn:0≤(g-g%16):=by clear * - gd ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*(u/2)-u≤D:=by clear * - lo;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sflat:16≤g∨u≤0∨u≤4*(u/4)+1:=by clear * - flat gd ge zz;omega
  have smc:g=8∨2*g≤3*(g-g%16):=by clear * - ge gd;omega
  have sold:160*i-60*b-92*v+64*k+15*r-49*e-30*w-12*g+8*(2*D)+7*(g-g%16)+9*y≥0:=by clear * - prev0;omega
  have srise:16≤g∨4*(u/4)+1≤u∨2≤D:=by clear * - rise zz ge gd;omega
  have sth2:i≤e:=by clear * - node ge;omega
  have suhi:u-2*(u/2)≤1:=by clear * - ii;omega
  have sulo:0≤u-2*(u/2):=by clear * - ii;omega
  have sv0:4*(u/4)≤u:=by clear * - ii;omega
  have sv1:u≤4*(u/4)+3:=by clear * - ii;omega
  rcases lt_or_ge ((a/2)) (0) with t0|t0
  ·linarith only[an,saa1,t0]
  ·rcases lt_or_ge (((r-e)/2)) (3) with t1|t1
   ·rcases lt_or_ge ((u/2)) (3) with t2|t2
    ·linarith only[vn,iv,eu,sern,so,t1,t2,an,zn,ord,sdp,suhi,sbg,wm,scn,sbad,sold,t0]
    ·linarith only[bi,vn,iv,eu,sern,t1,t2,an,ord,sdp,sulo,zz,wm,wv,scn,yn,sbad,t0]
   ·rcases lt_or_ge (k) (5) with t2|t2
    ·rcases lt_or_ge (((r-e)/2)) (4) with t3|t3
     ·rcases lt_or_ge (i) (1) with t4|t4
      ·linarith only[bn,vn,eu,sern,so,an,sbg,wm,t4,t2,t3]
      ·rcases lt_or_ge (k-r) (-3) with t5|t5
       ·linarith only[vn,iv,eu,sern,so,an,sdp,sbg,wm,sc2,yn,sbad,t0,t3,t5]
       ·rcases lt_or_ge ((u/4)) (1) with t6|t6
        ·linarith only[bi,iv,sern,t1,an,zn,ord,sdp,sbg,wm,sc2,sv1,yn,sbad,t4,t0,t5,t6]
        ·linarith only[bi,vn,eu,sern,so,t1,an,ord,sdp,zz,wm,sc2,sv0,yn,sbad,t0,t2,t6]
     ·rcases srise with t4|t4|t4
      ·linarith only[ii,bi,vn,eu,so,an,sdp,wm,sc2,yn,sbad,t0,t2,t4]
      ·rcases lt_or_ge ((u/4)) (0) with t5|t5
       ·rcases lt_or_ge (r) (11) with t6|t6
        ·linarith only[bi,vn,eu,so,an,zn,ord,sdp,sbg,wm,scn,sv1,yn,sbad,t0,t5,t6]
        ·rcases lt_or_ge ((u/2)) (-1) with t7|t7
         ·linarith only[ii,bi,vn,eu,so,an,zn,ord,sdp,suhi,sbg,wm,scn,yn,sbad,t7,t0]
         ·rcases smc with t8|t8
          ·linarith only[ii,bi,vn,eu,so,ord,sdp,sdu,zz,sc2,yn,sbad,t7,t0,t6,t8]
          ·linarith only[ii,bi,vn,eu,so,an,sdp,wm,yn,sbad,t0,t2,t6,t8]
       ·rcases smc with t6|t6
        ·rcases lt_or_ge (k) (4) with t7|t7
         ·linarith only[bi,vn,sern,so,an,ord,sdp,zz,wm,scn,yn,sbad,saa1,t5,t3,t4,t6,t7]
         ·rcases lt_or_ge ((u/2)) (1) with t8|t8
          ·rcases lt_or_ge (v) (1) with t9|t9
           ·rcases lt_or_ge (((r-e)/2)) (5) with t10|t10
            ·linarith only[ii,bi,eu,sern,zn,ord,sdp,suhi,wm,scn,yn,sbad,saa1,t8,t6,t7,t10,t9]
            ·linarith only[ii,bi,vn,eu,sern,so,sdp,wm,scn,yn,sbad,saa1,t6,t7,t10]
           ·linarith only[ii,bi,eu,so,an,sdp,sbg,wm,scn,yn,sbad,saa1,t2,t9]
          ·linarith only[ii,bi,vn,sern,so,ord,sulo,sdu,zz,wm,scn,yn,sbad,saa1,t2,t3,t8,t6]
        ·linarith only[ii,bi,vn,eu,sern,so,an,sdp,wm,yn,sbad,saa1,t2,t3,t6]
      ·linarith only[ii,bi,vn,eu,sern,so,an,wm,scn,yn,sbad,saa1,t2,t3,t4]
    ·rcases lt_or_ge ((g/16)) (1) with t3|t3
     ·rcases sflat with t4|t4|t4
      ·linarith only[sc0,sc2,t3,t4]
      ·linarith only[ii,bi,iv,eu,so,zn,ord,sdp,wm,sc0,sc2,yn,sbad,saa1,t3,t2,t4]
      ·rcases lt_or_ge ((u/4)) (1) with t5|t5
       ·linarith only[ii,bi,eu,so,an,zn,ord,sdp,wm,scn,sc2,yn,sbad,t0,t2,t5,t4]
       ·rcases lt_or_ge ((u/2)) (2) with t6|t6
        ·linarith only[suhi,sv0,t6,t5]
        ·rcases lt_or_ge (k-r) (-1) with t7|t7
         ·rcases srise with t8|t8|t8
          ·linarith only[sc0,sc2,t3,t8]
          ·rcases lt_or_ge (((r-e)/2)) (4) with t9|t9
           ·linarith only[bi,vn,eu,sern,so,ord,sdu,zz,wm,sc0,sc2,yn,sbad,saa1,t3,t9,t7,t6,t5,t8]
           ·linarith only[ii,bi,vn,eu,sern,so,ord,sdp,sdu,zz,sc0,sc2,yn,sbad,t3,t0,t9,t6]
          ·linarith only[ii,bi,vn,eu,sern,so,t1,ord,sdu,zz,sc0,sc2,yn,sbad,t3,t0,t6,t8]
         ·rcases lt_or_ge ((u/4)) (2) with t8|t8
          ·rcases lt_or_ge (k) (6) with t9|t9
           ·rcases lt_or_ge (u-4*(u/4)) (1) with t10|t10
            ·linarith only[an,zn,ord,sbg,wm,t7,t9,t8,t10]
            ·linarith only[vn,sern,so,t1,ord,sdu,zz,sc0,sc2,yn,sbad,t7,sth2,t3,t0,t9,t6,t5,t10]
           ·rcases lt_or_ge (v) (1) with t10|t10
            ·rcases lt_or_ge ((a/2)) (1) with t11|t11
             ·linarith only[ii,bi,en,sern,t1,ord,sdu,zz,wm,sc0,sc2,yn,sbad,saa1,t3,t9,t6,t10,t11]
             ·rcases lt_or_ge (y) (1) with t12|t12
              ·linarith only[ii,bi,zn,ord,sdp,sc0,sc2,sbad,sold,t7,t3,t9,t8,t10,t4,t12,t11]
              ·linarith only[ii,bi,eu,zn,ord,sdp,sc0,sc2,sbad,t7,t3,t9,t8,t10,t4,t12,t11]
            ·linarith only[ii,bi,eu,sern,so,t1,ord,sdp,sdu,zz,sc0,sc2,yn,sbad,t3,t0,t6,t10]
          ·linarith only[ii,bi,iv,en,sern,t1,ord,sdp,zz,wp,sc0,sc2,sv0,yn,sbad,t3,t0,t8]
     ·linarith only[ii,bi,vn,eu,so,an,sdp,wm,wp,sc0,sc2,yn,sbad,t3,t0]

set_option maxHeartbeats 13000000 in
private theorem frz3head72Cost72 {i b v k r e w g a z u n D y:ℤ} (pol:g=0 → w≤0 ∨ 1 ≤ i ∨ 2≤ a) (src:g=0 → e=1 → i+v=0) (mid:Middle69 i v k r e w g a) (ft:Frame 3 1 i b v k r e w g a z u n D) (hf:HFlat g z u n (2*D))
  (rise:g=8→z=0→u%4=0→2≤D) (yn:0≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤ y)
  (flat:g=8 → z=0 → 0<u → u%4≤1) (lead:v=1 → a=1)
  (node:0<g → i≤e) (thick:g=8 → 8≤r → w≤r+4+i) :
  0≤1531459998*k+742037672*r-1626729330*e-675399142*w-585034050*g+4680409340*i-2340273140*b-2073445140*v+390022700*(2*D)+29927540*(a-a%2)+292517025*(g-g%16)+73558920*y:=by
 have prev0:=frz3high70 pol src mid ft hf rise yn ex
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 unfold HFlat at hf
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have az0:¬(r=1 ∧ w=1):=fun p=>mz g0 p.1 p.2
  have sx0:=src g0
  have px0:=pol g0
  by_contra! hbad
  have saa1:a≤2*(a/2)+1:=by clear * - ii;omega
  have sbad:4680409340*i-2340273140*b-2073445140*v+1531459998*k+742037672*r-1626729330*e-675399142*w-585034050*g+390022700*(2*D)+29927540*(2*(a/2))+292517025*(g-g%16)+73558920*y≤ -1:=by clear * - hbad;omega
  have scn:0≤(g-g%16):=by clear * - gd g0;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*((u-4*(z/8))/2)-(u-4*(z/8))≤D:=by clear * - lo zd;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sev:e+i+v≤1:=by clear * - sx0 ii vn eu iv;omega
  have sminus:-w≤k+i:=by clear * - ki zero ii;omega
  have smz:r≤0∨2≤r∨w≤0∨2≤w:=by clear * - az0;omega
  have sold:160*i-60*b-92*v+64*k+15*r-49*e-30*w-12*g+8*(2*D)+7*(g-g%16)+9*y≥0:=by clear * - prev0;omega
  have sre:e≤r:=by clear * - er rn eu en;omega
  have ssc:e≤0∨i+v=0:=by clear * - sx0 eu;omega
  have suhi:(u-4*(z/8))-2*((u-4*(z/8))/2)≤1:=by clear * - ii;omega
  have sulo:0≤(u-4*(z/8))-2*((u-4*(z/8))/2):=by clear * - ii;omega
  have swv:w≤r+i-2*v:=by clear * - wi ii iv z3;omega
  have szd0:z=8*(z/8):=by clear * - zd;omega
  rcases lt_or_ge ((a/2)) (0) with t0|t0
  ·linarith only[an,saa1,t0]
  ·rcases lt_or_ge (((u-4*(z/8))/2)) (0) with t1|t1
   ·rcases lt_or_ge (((r-e)/2)) (1) with t2|t2
    ·linarith only[vn,sern,szd0,ord,suhi,sev,t1,sminus,t2]
    ·rcases lt_or_ge (y) (3) with t3|t3
     ·linarith only[ii,bi,iv,eu,sern,ki,t3,sdp,scn,sbad,sold,g0,t0,t2]
     ·linarith only[ii,bi,vn,eu,sern,ki,so,t3,sdp,scn,sbad,g0,t0,t2]
   ·rcases lt_or_ge (D) (0) with t2|t2
    ·linarith only[ii,bi,eu,szd0,ord,sdu,scn,yn,sbad,sre,g0,t0,wi,t1,swv,t2]
    ·rcases smz with t3|t3|t3|t3
     ·linarith only[ii,bi,vn,so,szd0,t3,ord,sdu,scn,yn,sbad,sre,g0,t0,t1,t2]
     ·linarith only[ii,bi,vn,eu,so,szd0,t3,ord,sdu,scn,sbad,sold,g0,t0,t1,t2]
     ·rcases ssc with t4|t4
      ·linarith only[ii,bi,so,szd0,t3,ord,sulo,sdu,scn,sbad,sold,sre,g0,t0,t1,t4]
      ·linarith only[ii,bi,so,szd0,t3,ord,sulo,sdu,scn,sbad,sold,sre,g0,t0,t1,t4]
     ·linarith only[ii,bi,vn,eu,so,t3,scn,yn,sbad,g0,t0,wi,t2]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have ex0:=ex (by clear * - ge;omega)
  by_contra! hbad
  have saa1:a≤2*(a/2)+1:=by clear * - ii;omega
  have sbad:4680409340*i-2340273140*b-2073445140*v+1531459998*k+742037672*r-1626729330*e-675399142*w-585034050*g+390022700*(2*D)+29927540*(2*(a/2))+292517025*(g-g%16)+73558920*y≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have scn:0≤(g-g%16):=by clear * - gd ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sold:160*i-60*b-92*v+64*k+15*r-49*e-30*w-12*g+8*(2*D)+7*(g-g%16)+9*y≥0:=by clear * - prev0;omega
  have srg:g+e≤r:=by clear * - gr gd er en eu;omega
  rcases fd with t0|t0
  ·linarith only[ii,bi,vn,eu,ki,so,an,sdp,sbg,scn,sbad,sold,saa1,t0]
  ·linarith only[ii,bi,vn,eu,so,an,sdp,sbg,scn,sbad,sold,saa1,t0,srg]
 ·have ex0:=ex (by clear * - ge;omega)
  by_contra! hbad
  have saa1:a≤2*(a/2)+1:=by clear * - ii;omega
  have sbad:4680409340*i-2340273140*b-2073445140*v+1531459998*k+742037672*r-1626729330*e-675399142*w-585034050*g+390022700*(2*D)+29927540*(2*(a/2))+292517025*(g-g%16)+73558920*y≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have sc0:(g-g%16)=16*(g/16):=by clear * - ii;omega
  have sc1:(g-g%16)≤g:=by clear * - ii;omega
  have sc2:g-8≤(g-g%16):=by clear * - gd;omega
  have scn:0≤(g-g%16):=by clear * - gd ge;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sev:v≤e:=by clear * - ve ii iv en;omega
  have sgd0:g=8*(g/8):=by clear * - gd;omega
  have shf:16≤g∨2≤D:=by clear * - hf zz un np ge gd;omega
  have shf2:16≤g∨n≤3∨6≤D:=by clear * - hf zz un np ge gd;omega
  have skv:e+2*v-i≤k:=by clear * - ii iv bn so kn er rn en eu vr ve;omega
  have smc:g=8∨2*g≤3*(g-g%16):=by clear * - ge gd;omega
  have snv:a+2*g-w-r≤2*n∨2*g-r-i≤4*n:=by clear * - nv0;omega
  have sold:160*i-60*b-92*v+64*k+15*r-49*e-30*w-12*g+8*(2*D)+7*(g-g%16)+9*y≥0:=by clear * - prev0;omega
  have sr2:e+2*v≤r:=by clear * - ii iv ve vr er rn en eu;omega
  have sre:e≤r:=by clear * - er rn eu en;omega
  have sth2:i≤e:=by clear * - node ge;omega
  rcases lt_or_ge ((a/2)) (0) with t0|t0
  ·linarith only[an,saa1,t0]
  ·rcases lt_or_ge (D) (3) with t1|t1
   ·rcases lt_or_ge (k) (1) with t2|t2
    ·linarith only[vn,iv,eu,so,ord,zz,sbg,scn,sbad,sold,t0,un,lg,t2,t1]
    ·rcases lt_or_ge (((r-e)/2)) (2) with t3|t3
     ·linarith only[bi,iv,eu,sern,zn,t3,ord,sbg,scn,yn,sbad,t0,un,lg,t2,t1]
     ·rcases shf with t4|t4
      ·linarith only[ii,bi,vn,eu,so,ord,zz,sc2,yn,sbad,t0,t4,un,lg,t1]
      ·rcases smc with t5|t5
       ·rcases lt_or_ge (k) (2) with t6|t6
        ·linarith only[bi,vn,iv,sern,so,t3,ord,t6,zz,sc2,yn,sbad,t0,t4,un,t5]
        ·rcases lt_or_ge (v) (1) with t7|t7
         ·linarith only[ii,bi,eu,sern,zn,t3,ord,t6,sc2,sbad,sold,t0,t4,un,t7,t5]
         ·linarith only[ii,bi,eu,sern,so,t3,ord,zz,sc2,yn,sbad,t0,t4,un,t7,t5]
       ·linarith only[ii,bi,vn,eu,sern,so,t3,ord,zz,sbad,sold,t0,un,lg,t1,t5]
   ·rcases smc with t2|t2
    ·rcases lt_or_ge (((r-e)/2)) (1) with t3|t3
     ·rcases lt_or_ge (y) (2) with t4|t4
      ·rcases lt_or_ge (k) (1) with t5|t5
       ·rcases lt_or_ge (b) (1) with t6|t6
        ·rcases lt_or_ge (i) (1) with t7|t7
         ·rcases lt_or_ge ((g/16)) (1) with t8|t8
          ·rcases lt_or_ge (D) (6) with t9|t9
           ·linarith only[bn,vn,en,rn,ord,zz,sbg,sc0,sold,un,t5,t7,t8,t9,t4]
           ·linarith only[ii,vn,so,ord,t6,zz,scn,yn,sbad,sre,t0,un,t5,t2,t9]
          ·linarith only[ii,vn,so,ord,t6,zz,sc0,yn,sbad,sre,t0,un,t5,t2,t1,t8]
         ·linarith only[vn,en,zn,skv,ord,t6,scn,yn,sbad,sre,t0,un,t2,t1,t7]
        ·rcases lt_or_ge ((g/16)) (1) with t7|t7
         ·rcases lt_or_ge (D) (4) with t8|t8
          ·linarith only[vn,iv,sern,t3,ord,t6,zz,sbg,sc0,sold,t7,un,t5,lg,t8,t4]
          ·rcases snv with t9|t9
           ·rcases shf2 with t10|t10|t10
            ·linarith only[t2,t10]
            ·linarith only[vn,iv,eu,sern,ki,an,zn,t3,ord,sbg,un,t9,t10]
            ·linarith only[bi,vn,eu,so,ord,t6,zz,scn,yn,sbad,sre,t0,un,t2,t10]
           ·rcases shf2 with t10|t10|t10
            ·linarith only[t2,t10]
            ·linarith only[vn,iv,eu,sern,t3,sbg,t9,t10]
            ·linarith only[bi,vn,en,rn,zn,skv,ord,t6,scn,yn,sbad,t0,un,t2,t10]
         ·linarith only[bi,vn,eu,rn,so,ord,t6,zz,sc0,yn,sbad,t0,t7,un,t2,t1]
       ·rcases lt_or_ge (D) (4) with t6|t6
        ·linarith only[bi,eu,sern,zn,t3,ord,t6,sbg,scn,yn,sbad,t0,sr2,un,t5,lg]
        ·rcases lt_or_ge (y) (1) with t7|t7
         ·rcases lt_or_ge (i) (1) with t8|t8
          ·rcases lt_or_ge (w) (0) with t9|t9
           ·linarith only[ii,bi,vn,en,ord,t6,zz,scn,yn,sbad,t0,sr2,un,t2,t9]
           ·rcases lt_or_ge ((g/16)) (1) with t10|t10
            ·rcases lt_or_ge (D) (5) with t11|t11
             ·linarith only[bn,vn,eu,sern,zn,t3,ord,sbg,sc0,sold,un,t7,t8,t9,t10,t11]
             ·rcases snv with t12|t12
              ·rcases shf2 with t13|t13|t13
               ·linarith only[t13,t2]
               ·linarith only[eu,sern,an,zn,t3,ord,sbg,un,t5,t13,t12]
               ·linarith only[ii,bi,eu,rn,zn,skv,ord,scn,yn,sbad,t0,un,t5,t13,t2]
              ·rcases shf2 with t13|t13|t13
               ·linarith only[t2,t13]
               ·linarith only[eu,sern,t3,sbg,t8,t13,t12]
               ·linarith only[ii,bi,eu,rn,zn,skv,ord,scn,yn,sbad,t0,un,t5,t2,t13]
            ·linarith only[ii,bi,eu,zn,skv,ord,t6,sc0,yn,sbad,t0,un,t5,t2,t9,t10]
          ·linarith only[bi,iv,eu,rn,zn,ord,t6,scn,yn,sbad,t0,un,t5,t8,t2]
         ·rcases snv with t8|t8
          ·rcases shf2 with t9|t9|t9
           ·linarith only[t2,t9]
           ·linarith only[eu,sern,an,zn,t3,ord,sbg,un,t5,t8,t9]
           ·linarith only[ii,bi,vn,en,rn,zn,skv,ord,scn,sbad,t0,un,t7,t2,t9]
          ·rcases shf2 with t9|t9|t9
           ·linarith only[t2,t9]
           ·linarith only[vn,iv,eu,sern,t3,sbg,t9,t8]
           ·linarith only[ii,bi,vn,en,zn,skv,ord,scn,sbad,sre,t0,un,t7,t2,t9]
      ·rcases lt_or_ge (i) (1) with t5|t5
       ·rcases lt_or_ge (y) (4) with t6|t6
        ·rcases lt_or_ge (D) (4) with t7|t7
         ·linarith only[eu,sern,t3,sbg,t7,lg,t5]
         ·rcases lt_or_ge (k) (1) with t8|t8
          ·rcases lt_or_ge ((g/16)) (1) with t9|t9
           ·rcases lt_or_ge (D) (5) with t10|t10
            ·linarith only[bn,vn,en,rn,ord,t6,zz,sbg,sc0,sold,un,t8,t10,t9,t5]
            ·rcases snv with t11|t11
             ·rcases shf2 with t12|t12|t12
              ·linarith only[t2,t12]
              ·linarith only[eu,sern,ki,an,zn,t3,ord,sbg,un,t12,t11,t5]
              ·linarith only[bi,vn,so,ord,zz,scn,sbad,sre,t0,un,t2,t12,t8,t4,t5]
             ·rcases shf2 with t12|t12|t12
              ·linarith only[t2,t12]
              ·linarith only[bn,vn,so,ord,zz,sbg,un,t8,t11,t12,t5]
              ·linarith only[bi,vn,so,ord,zz,scn,sbad,sre,t0,un,t2,t8,t4,t12,t5]
           ·linarith only[bi,vn,so,ord,zz,sc0,sbad,sre,t7,t0,un,t2,t8,t4,t9,t5]
          ·rcases snv with t9|t9
           ·rcases shf2 with t10|t10|t10
            ·linarith only[t2,t10]
            ·linarith only[eu,sern,an,zn,t3,ord,sbg,un,t8,t10,t9]
            ·linarith only[ii,bi,eu,rn,zn,skv,ord,scn,sbad,t0,un,t2,t8,t10,t4]
           ·rcases shf2 with t10|t10|t10
            ·linarith only[t2,t10]
            ·linarith only[eu,sern,t3,sbg,t9,t10,t5]
            ·linarith only[ii,bi,eu,rn,zn,skv,ord,scn,sbad,t0,un,t2,t8,t10,t4]
        ·rcases snv with t7|t7
         ·rcases shf2 with t8|t8|t8
          ·linarith only[t2,t8]
          ·linarith only[vn,eu,sern,an,zn,skv,t3,ord,sbg,un,t7,t8,t5]
          ·linarith only[ii,bi,vn,en,rn,zn,skv,ord,t6,scn,sbad,t0,un,t2,t8]
         ·rcases shf2 with t8|t8|t8
          ·linarith only[t2,t8]
          ·linarith only[eu,sern,t3,sbg,t8,t7,t5]
          ·linarith only[ii,bi,vn,en,rn,zn,skv,ord,t6,scn,sbad,t0,un,t2,t8]
       ·rcases snv with t6|t6
        ·rcases shf2 with t7|t7|t7
         ·linarith only[t7,t2]
         ·linarith only[vn,iv,eu,sern,an,zn,skv,t3,ord,t6,sbg,un,t7]
         ·linarith only[bi,vn,en,rn,zn,skv,ord,scn,sbad,t0,un,t7,t2,t4,t5]
        ·rcases shf2 with t7|t7|t7
         ·linarith only[t2,t7]
         ·linarith only[vn,iv,eu,sern,t3,t6,sbg,t7]
         ·linarith only[bi,vn,en,rn,zn,skv,ord,scn,sbad,t0,un,t2,t4,t5,t7]
     ·rcases lt_or_ge (y) (6) with t4|t4
      ·rcases lt_or_ge (k) (1) with t5|t5
       ·linarith only[vn,iv,sern,so,t3,ord,zz,scn,yn,sbad,sth2,t0,un,t2,t1,t5]
       ·rcases lt_or_ge (i) (1) with t6|t6
        ·rcases lt_or_ge (k) (2) with t7|t7
         ·rcases lt_or_ge (e) (1) with t8|t8
          ·linarith only[ii,bi,sern,zn,t3,ord,scn,yn,sbad,sev,t0,un,t2,t1,t8,t5]
          ·rcases lt_or_ge ((g/16)) (1) with t9|t9
           ·rcases lt_or_ge (D) (4) with t10|t10
            ·linarith only[bn,vn,sern,t3,ord,t6,zz,sbg,sc0,sold,un,t9,t8,t4,t7,t10]
            ·rcases lt_or_ge (y) (4) with t11|t11
             ·rcases lt_or_ge (D) (5) with t12|t12
              ·linarith only[bn,vn,sern,t3,ord,t6,zz,sbg,sc0,sold,un,t9,t8,t12,t11,t7]
              ·linarith only[ii,bi,eu,sern,so,zn,t3,ord,scn,yn,sbad,t0,un,t2,t5,t12]
             ·rcases snv with t12|t12
              ·rcases shf2 with t13|t13|t13
               ·linarith only[t2,t13]
               ·linarith only[bn,vn,so,an,ord,t6,zz,sbg,un,t13,t7,t12]
               ·linarith only[ii,bi,eu,sern,so,zn,t3,ord,scn,sbad,t0,un,t2,t5,t13,t11]
              ·rcases shf2 with t13|t13|t13
               ·linarith only[t13,t2]
               ·linarith only[bn,vn,so,ord,t6,zz,sbg,un,t13,t12,t7]
               ·linarith only[ii,bi,eu,sern,so,zn,t3,ord,scn,sbad,t0,un,t13,t2,t5,t11]
           ·linarith only[sc0,sc1,t2,t9]
         ·rcases lt_or_ge (v) (1) with t8|t8
          ·linarith only[ii,bi,eu,sern,zn,t3,ord,scn,yn,sbad,t0,un,t2,t1,t8,t7]
          ·linarith only[ii,bi,en,sern,zn,skv,t3,ord,scn,yn,sbad,t0,un,t2,t1,t8]
        ·linarith only[bi,iv,eu,sern,zn,t3,ord,t6,scn,yn,sbad,t0,un,t2,t1,t5]
      ·rcases snv with t5|t5
       ·rcases shf2 with t6|t6|t6
        ·linarith only[t6,t2]
        ·linarith only[ii,bi,vn,eu,so,an,zn,ord,t6,sbg,scn,sbad,t0,un,t1,t5,t4]
        ·linarith only[ii,bi,vn,eu,sern,so,t3,ord,t6,zz,scn,sbad,t0,un,t2,t4]
       ·rcases shf2 with t6|t6|t6
        ·linarith only[t6,t2]
        ·rcases lt_or_ge (w) (3) with t7|t7
         ·linarith only[ii,bi,eu,so,ord,t6,zz,sbg,scn,sbad,t0,un,t1,t4,t7,t5]
         ·linarith only[ii,bi,vn,eu,so,zn,ord,scn,sbad,t0,un,t2,t1,t4,t7]
        ·linarith only[ii,bi,vn,eu,sern,so,t3,ord,t6,zz,scn,sbad,t0,un,t2,t4]
    ·rcases lt_or_ge (((r-e)/2)) (1) with t3|t3
     ·linarith only[bi,vn,sern,zn,skv,t3,ord,yn,sbad,sth2,t0,un,lg,t2]
     ·rcases lt_or_ge (D) (11) with t4|t4
      ·rcases lt_or_ge ((g/16)) (1) with t5|t5
       ·linarith only[sbg,sc0,t5,t2]
       ·rcases lt_or_ge ((g/8)) (3) with t6|t6
        ·linarith only[ii,bi,vn,eu,sern,so,sgd0,t3,ord,t6,zz,sc0,yn,sbad,t0,un,t5,lg]
        ·linarith only[ii,bi,vn,eu,so,sgd0,ord,t6,zz,sc0,yn,sbad,t0,un,t5,lg,t4]
      ·rcases lt_or_ge ((g/8)) (4) with t5|t5
       ·linarith only[ii,bi,vn,eu,sern,so,sgd0,t3,ord,zz,sc2,sbad,sold,t0,t5,un,t4]
       ·linarith only[ii,bi,vn,eu,sern,so,sgd0,t3,ord,zz,sc2,sbad,sold,t0,t5,un,lg]
 ·have ex0:=ex (by clear * - ge;omega)
  by_contra! hbad
  have saa1:a≤2*(a/2)+1:=by clear * - ii;omega
  have sbad:4680409340*i-2340273140*b-2073445140*v+1531459998*k+742037672*r-1626729330*e-675399142*w-585034050*g+390022700*(2*D)+29927540*(2*(a/2))+292517025*(g-g%16)+73558920*y≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have sc2:g-8≤(g-g%16):=by clear * - gd;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*(u/2)-u≤D:=by clear * - lo;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sey:e≤0∨a≤0∨1≤ i∨1≤v∨1≤y:=by clear * - ex0 ii vn eu;omega
  have sflat:16≤g∨u≤0∨u≤4*(u/4)+1:=by clear * - flat gd ge zz;omega
  have smc:g=8∨2*g≤3*(g-g%16):=by clear * - ge gd;omega
  have sold:160*i-60*b-92*v+64*k+15*r-49*e-30*w-12*g+8*(2*D)+7*(g-g%16)+9*y≥0:=by clear * - prev0;omega
  have srise:16≤g∨4*(u/4)+1≤u∨2≤D:=by clear * - rise zz ge gd;omega
  have sth2:i≤e:=by clear * - node ge;omega
  have suhi:u-2*(u/2)≤1:=by clear * - ii;omega
  have sv0:4*(u/4)≤u:=by clear * - ii;omega
  rcases lt_or_ge ((a/2)) (0) with t0|t0
  ·linarith only[an,saa1,t0]
  ·rcases sflat with t1|t1|t1
   ·linarith only[ii,bi,vn,eu,so,an,sdp,sc2,yn,sbad,t0,t1,wm,wv]
   ·linarith only[ii,bi,vn,eu,so,an,zn,ord,sdp,sbg,sc2,yn,sbad,t0,t1,wm]
   ·rcases lt_or_ge ((u/4)) (2) with t2|t2
    ·rcases lt_or_ge (((r-e)/2)) (3) with t3|t3
     ·linarith only[vn,iv,eu,sern,so,an,zn,t3,ord,sdp,sbg,sc2,yn,sbad,t0,t1,wm,t2]
     ·rcases smc with t4|t4
      ·rcases lt_or_ge ((u/4)) (1) with t5|t5
       ·linarith only[ii,bi,vn,eu,so,an,zn,ord,sdp,sbg,sc2,yn,sbad,t0,t1,wm,t5]
       ·rcases lt_or_ge ((u/2)) (2) with t6|t6
        ·linarith only[suhi,t6,sv0,t5]
        ·rcases lt_or_ge (w) (12) with t7|t7
         ·rcases srise with t8|t8|t8
          ·linarith only[t4,t8]
          ·rcases lt_or_ge (v) (1) with t9|t9
           ·rcases lt_or_ge (k) (6) with t10|t10
            ·linarith only[bn,vn,sern,so,t3,ord,zz,t8,t7,sth2,t5,t10]
            ·rcases sey with t11|t11|t11|t11|t11
             ·linarith only[ii,bi,sern,zn,t3,ord,sdu,t6,t4,sc2,yn,sbad,saa1,t1,wm,t11,t9,t10,t2]
             ·linarith only[ii,bi,sern,t3,ord,sdu,t6,zz,t4,sc2,yn,sbad,saa1,t1,wm,t11,t9,t10,t2]
             ·linarith only[bi,eu,sern,zn,t3,ord,sdu,t6,t4,sc2,yn,sbad,saa1,t1,wm,t11,t9,t10,t2]
             ·linarith only[t11,t9]
             ·rcases lt_or_ge ((a/2)) (1) with t12|t12
              ·linarith only[ii,bi,sern,t3,ord,sdu,t6,zz,t4,sc2,sbad,saa1,t1,wm,t11,t9,t10,t2,t12]
              ·linarith only[ii,bi,eu,sern,zn,t3,ord,sdu,t6,t4,sc2,sbad,t1,t11,t9,t10,t2,t12]
           ·linarith only[ii,bi,eu,sern,so,t3,ord,sdu,t6,zz,t4,sc2,yn,sbad,t0,t1,t9,t2]
          ·linarith only[ii,bi,vn,eu,sern,ki,so,t3,t4,sc2,yn,sbad,t0,t8]
         ·linarith only[ii,bi,vn,eu,so,zn,ord,sdp,t4,sc2,yn,sbad,t7,saa1,t1,wm,t2]
      ·linarith only[ii,bi,vn,eu,sern,so,an,t3,sdp,t4,sbad,sold,saa1,wm,wv]
    ·rcases smc with t3|t3
     ·linarith only[ii,bi,vn,eu,so,t3,ord,sdp,zz,sc2,sv0,yn,sbad,t0,wv,t2]
     ·linarith only[ii,bi,vn,eu,so,an,t3,ord,sdp,zz,sv0,sbad,sold,t0,wm,wv,t2]

set_option maxHeartbeats 13000000 in
private theorem frz3wide72Cost72 {i b v k r e w g a z u n D y:ℤ} (pol:g=0 → w≤0 ∨ 1 ≤ i ∨ 2≤ a) (src:g=0 → e=1 → i+v=0) (mid:Middle69 i v k r e w g a) (ft:Frame 3 1 i b v k r e w g a z u n D) (hf:HFlat g z u n (2*D))
  (rise:g=8→z=0→u%4=0→2≤D) (yn:0≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤ y)
  (flat:g=8 → z=0 → 0<u → u%4≤1) (lead:v=1 → a=1)
  (node:0<g → i≤e) (thick:g=8 → 8≤r → w≤r+4+i) :
  0≤129576*k+30424*r-100480*e-60184*w-24420*g+320000*i-130240*b-189760*v+16280*(2*D)+14245*(g-g%16):=by
 have prev0:=frz3high70 pol src mid ft hf rise yn ex
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 unfold HFlat at hf
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have sx0:=src g0
  have px0:=pol g0
  by_contra! hbad
  have sbad:320000*i-130240*b-189760*v+129576*k+30424*r-100480*e-60184*w-24420*g+16280*(2*D)+14245*(g-g%16)≤ -1:=by clear * - hbad;omega
  have scn:0≤(g-g%16):=by clear * - gd g0;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*((u-4*(z/8))/2)-(u-4*(z/8))≤D:=by clear * - lo zd;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sev:e+i+v≤1:=by clear * - sx0 ii vn eu iv;omega
  have sminus:-w≤k+i:=by clear * - ki zero ii;omega
  have sre:e≤r:=by clear * - er rn eu en;omega
  have ssc:e≤0∨i+v=0:=by clear * - sx0 eu;omega
  have suhi:(u-4*(z/8))-2*((u-4*(z/8))/2)≤1:=by clear * - ii;omega
  have sulo:0≤(u-4*(z/8))-2*((u-4*(z/8))/2):=by clear * - ii;omega
  have szd0:z=8*(z/8):=by clear * - zd;omega
  rcases lt_or_ge (((u-4*(z/8))/2)) (0) with t0|t0
  ·rcases lt_or_ge (((r-e)/2)) (1) with t1|t1
   ·linarith only[vn,sern,szd0,ord,suhi,sev,t0,sminus,t1]
   ·rcases lt_or_ge (((u-4*(z/8))/2)) (-1) with t2|t2
    ·linarith only[ii,bi,eu,ki,so,szd0,ord,sdp,suhi,scn,sbad,g0,sminus,t2]
    ·rcases lt_or_ge (k) (1) with t3|t3
     ·rcases lt_or_ge (u-4*(z/8)) (-1) with t4|t4
      ·linarith only[ii,bi,eu,sern,ki,so,szd0,ord,sdu,scn,sbad,g0,t2,t1,t4]
      ·linarith only[bi,vn,sern,so,szd0,t3,ord,sdu,scn,sbad,g0,sev,t2,t1,t4]
     ·linarith only[ii,bi,vn,so,szd0,t3,ord,sdp,suhi,scn,sbad,g0,sev,t0]
  ·rcases lt_or_ge (D) (0) with t1|t1
   ·linarith only[ii,bi,vn,so,szd0,ord,sdu,scn,sbad,g0,sev,t0,wi,t1]
   ·rcases lt_or_ge (k) (1) with t2|t2
    ·rcases ssc with t3|t3
     ·linarith only[bi,vn,so,szd0,t3,ord,sulo,scn,sbad,sre,g0,t0,t2,t1]
     ·linarith only[vn,so,szd0,t3,ord,sulo,scn,sbad,sre,g0,t0,t2,t1]
    ·rcases lt_or_ge (u-4*(z/8)) (1) with t3|t3
     ·linarith only[ii,bi,eu,so,szd0,t3,ord,scn,sbad,g0,sev,t2,t1]
     ·linarith only[ii,bi,vn,so,szd0,t3,ord,scn,sbad,g0,sev,wi,t1]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have ex0:=ex (by clear * - ge;omega)
  by_contra! hbad
  have sbad:320000*i-130240*b-189760*v+129576*k+30424*r-100480*e-60184*w-24420*g+16280*(2*D)+14245*(g-g%16)≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have sc2:g-8≤(g-g%16):=by clear * - gd;omega
  have scn:0≤(g-g%16):=by clear * - gd ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sflat:16≤g∨u≤0∨u≤4*(u/4)+1:=by clear * - flat gd ge zz;omega
  have srg:g+e≤r:=by clear * - gr gd er en eu;omega
  have srise:16≤g∨4*(u/4)+1≤u∨2≤D:=by clear * - rise zz ge gd;omega
  rcases far with t0|t0
  ·rcases lt_or_ge (k) (4) with t1|t1
   ·linarith only[ii,bi,vn,eu,so,sdp,sbg,scn,sbad,t0,t1]
   ·rcases srise with t2|t2|t2
    ·linarith only[ii,bi,vn,eu,so,sdp,sc2,sbad,gr,t2,t1]
    ·rcases lt_or_ge ((u/4)) (1) with t3|t3
     ·rcases sflat with t4|t4|t4
      ·linarith only[ii,bi,vn,eu,so,sdp,sc2,sbad,t4,srg,t1]
      ·linarith only[ii,bi,iv,eu,so,zn,ord,sdp,sc2,sbad,t4,srg,t1]
      ·rcases lt_or_ge (v) (1) with t5|t5
       ·linarith only[ii,bi,eu,so,zn,t3,ord,sdp,sc2,sbad,t5,t4,srg,t1]
       ·linarith only[ii,bi,eu,so,sdp,sbg,scn,sbad,t5,gr,t1]
     ·linarith only[ii,bi,vn,eu,so,t3,ord,sdp,zz,sbg,scn,sbad,srg,t2]
    ·linarith only[ii,bi,vn,eu,so,sbg,scn,sbad,srg,t2,t1]
  ·linarith only[ii,bi,vn,eu,ki,so,sdp,sbg,scn,sbad,t0]
 ·have ex0:=ex (by clear * - ge;omega)
  by_contra! hbad
  have sbad:320000*i-130240*b-189760*v+129576*k+30424*r-100480*e-60184*w-24420*g+16280*(2*D)+14245*(g-g%16)≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have sc0:(g-g%16)=16*(g/16):=by clear * - ii;omega
  have sc2:g-8≤(g-g%16):=by clear * - gd;omega
  have sc4:g≤8∨16≤g:=by clear * - gd ge;omega
  have scn:0≤(g-g%16):=by clear * - gd ge;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sev:v≤e:=by clear * - ve ii iv en;omega
  have sgd0:g=8*(g/8):=by clear * - gd;omega
  have shf:16≤g∨2≤D:=by clear * - hf zz un np ge gd;omega
  have shf2:16≤g∨n≤3∨6≤D:=by clear * - hf zz un np ge gd;omega
  have skv:e+2*v-i≤k:=by clear * - ii iv bn so kn er rn en eu vr ve;omega
  have snv:a+2*g-w-r≤2*n∨2*g-r-i≤4*n:=by clear * - nv0;omega
  have sold:160*i-60*b-92*v+64*k+15*r-49*e-30*w-12*g+8*(2*D)+7*(g-g%16)+9*y≥0:=by clear * - prev0;omega
  have sre:e≤r:=by clear * - er rn eu en;omega
  have sth2:i≤e:=by clear * - node ge;omega
  rcases lt_or_ge (D) (3) with t0|t0
  ·rcases lt_or_ge (((r-e)/2)) (2) with t1|t1
   ·rcases lt_or_ge (k) (1) with t2|t2
    ·linarith only[vn,iv,eu,so,ord,zz,sbg,scn,sbad,t0,un,lg,t2]
    ·linarith only[bi,iv,eu,sern,zn,ord,sbg,scn,sbad,t0,un,lg,t2,t1]
   ·rcases shf with t2|t2
    ·linarith only[ii,bi,vn,eu,so,ord,zz,sc2,sbad,t0,un,lg,t2]
    ·rcases sc4 with t3|t3
     ·rcases lt_or_ge (k) (2) with t4|t4
      ·linarith only[vn,iv,sern,so,t3,ord,zz,sc2,sbad,un,t2,t1,t4]
      ·rcases lt_or_ge (v) (1) with t5|t5
       ·rcases lt_or_ge (((r-e)/2)) (3) with t6|t6
        ·linarith only[ii,bi,eu,sern,zn,t3,ord,t6,sc2,sbad,t5,un,t2,t4]
        ·linarith only[ii,bi,vn,eu,sern,so,t3,ord,t6,zz,sc2,sbad,un,t2]
       ·linarith only[ii,bi,eu,sern,so,t3,ord,zz,sc2,sbad,t5,un,t2,t1]
     ·linarith only[ii,bi,vn,eu,so,t3,ord,zz,sc2,sbad,t0,un,lg]
  ·rcases lt_or_ge ((g/16)) (1) with t1|t1
   ·rcases lt_or_ge (e) (1) with t2|t2
    ·rcases lt_or_ge (y) (4) with t3|t3
     ·rcases lt_or_ge (k) (1) with t4|t4
      ·rcases lt_or_ge (D) (5) with t5|t5
       ·linarith only[bn,vn,rn,t3,ord,zz,sbg,sc0,sold,sth2,t5,un,t2,t1,t4]
       ·rcases lt_or_ge (y) (2) with t6|t6
        ·rcases lt_or_ge (D) (6) with t7|t7
         ·linarith only[bn,vn,rn,ord,t6,zz,sbg,sc0,sold,sth2,un,t2,t1,t4,t7]
         ·linarith only[ii,bi,rn,ki,so,zn,ord,sc0,sc2,sbad,un,t2,t1,t7]
        ·rcases snv with t7|t7
         ·rcases shf2 with t8|t8|t8
          ·linarith only[sc0,sc2,t1,t8]
          ·linarith only[bn,vn,iv,so,an,ord,zz,sbg,un,t8,t4,t7]
          ·linarith only[ii,bi,rn,ki,so,zn,ord,sc0,sc2,sbad,un,t2,t1,t8]
         ·rcases shf2 with t8|t8|t8
          ·linarith only[sc0,sc2,t1,t8]
          ·linarith only[bi,vn,so,ord,zz,sbg,scn,sbad,t5,un,t2,t7,t4,t8]
          ·linarith only[ii,bi,vn,rn,so,ord,zz,sc0,sc2,sbad,un,t2,t1,t8]
      ·linarith only[ii,bi,so,zn,ord,sc0,sc2,sbad,sev,t0,un,t2,t1,t4]
     ·rcases snv with t4|t4
      ·rcases shf2 with t5|t5|t5
       ·linarith only[sc0,sc2,t5,t1]
       ·linarith only[ii,bi,vn,so,an,zn,ord,sbg,scn,sbad,t0,t5,un,t2,t4]
       ·linarith only[ii,bi,vn,rn,so,ord,zz,sc0,sc2,sbad,t5,un,t2,t1]
      ·rcases shf2 with t5|t5|t5
       ·linarith only[sc0,sc2,t5,t1]
       ·linarith only[ii,bi,vn,so,ord,zz,sbg,scn,sbad,t0,t5,un,t2,t4]
       ·linarith only[ii,bi,vn,rn,so,ord,zz,sc0,sc2,sbad,t5,un,t2,t1]
    ·rcases lt_or_ge (y) (6) with t3|t3
     ·rcases lt_or_ge (((r-e)/2)) (1) with t4|t4
      ·rcases lt_or_ge (y) (2) with t5|t5
       ·rcases lt_or_ge (k) (1) with t6|t6
        ·rcases lt_or_ge (D) (4) with t7|t7
         ·rcases lt_or_ge (b) (1) with t8|t8
          ·linarith only[vn,sern,zn,skv,ord,t6,scn,sbad,un,lg,t2,t7,t8,t4]
          ·linarith only[vn,iv,ord,t6,zz,sbg,sc0,sold,t5,un,lg,t2,t7,t1,t8]
         ·rcases snv with t8|t8
          ·rcases shf2 with t9|t9|t9
           ·linarith only[sc0,sc2,t1,t9]
           ·linarith only[vn,iv,eu,sern,an,zn,skv,ord,sbg,un,t8,t9,t4]
           ·linarith only[bi,vn,sern,zn,skv,ord,sc0,sc2,sbad,un,t2,t1,t9,t4]
          ·rcases shf2 with t9|t9|t9
           ·linarith only[sc0,sc2,t1,t9]
           ·linarith only[vn,iv,eu,sern,sbg,t8,t4,t9]
           ·linarith only[bi,vn,sern,zn,skv,ord,sc0,sc2,sbad,un,t2,t1,t4,t9]
        ·rcases lt_or_ge (D) (4) with t7|t7
         ·linarith only[bi,iv,eu,sern,zn,ord,t6,sbg,scn,sbad,un,lg,t7,t4]
         ·rcases lt_or_ge (y) (1) with t8|t8
          ·rcases lt_or_ge (i) (1) with t9|t9
           ·rcases lt_or_ge (k) (2) with t10|t10
            ·rcases lt_or_ge (D) (5) with t11|t11
             ·linarith only[bn,vn,ord,zz,sbg,sc0,sold,sre,un,t2,t1,t8,t11,t10,t9]
             ·linarith only[ii,bi,eu,sern,zn,skv,ord,t6,sc0,sc2,sbad,un,t1,t11,t4]
            ·linarith only[ii,bi,eu,sern,zn,skv,ord,sc0,sc2,sbad,un,t7,t1,t10,t4]
           ·linarith only[bi,iv,eu,sern,zn,ord,t6,sc0,sc2,sbad,un,t7,t1,t9,t4]
          ·rcases snv with t9|t9
           ·rcases shf2 with t10|t10|t10
            ·linarith only[sc0,sc2,t1,t10]
            ·linarith only[eu,sern,an,zn,ord,t6,sbg,un,t10,t9,t4]
            ·linarith only[ii,bi,eu,sern,zn,skv,ord,t6,sc2,sbad,un,lg,t10,t4]
           ·rcases shf2 with t10|t10|t10
            ·linarith only[sc0,sc2,t1,t10]
            ·linarith only[vn,iv,eu,sern,sbg,t9,t10,t4]
            ·linarith only[ii,bi,eu,sern,zn,skv,ord,t6,sc2,sbad,un,lg,t10,t4]
       ·rcases snv with t6|t6
        ·rcases shf2 with t7|t7|t7
         ·linarith only[sc0,sc2,t1,t7]
         ·linarith only[vn,iv,eu,sern,an,zn,skv,ord,t6,sbg,un,t7,t4]
         ·linarith only[bi,vn,sern,zn,skv,ord,sc0,sc2,sbad,un,t2,t1,t7,t4]
        ·rcases shf2 with t7|t7|t7
         ·linarith only[sc0,sc2,t1,t7]
         ·linarith only[vn,iv,eu,sern,t6,sbg,t7,t4]
         ·linarith only[bi,vn,sern,zn,skv,ord,sc0,sc2,sbad,un,t2,t1,t7,t4]
      ·rcases lt_or_ge (k) (1) with t5|t5
       ·linarith only[vn,iv,sern,so,ord,zz,sc0,sc2,sbad,t0,t5,un,t1,t4]
       ·rcases lt_or_ge (i) (1) with t6|t6
        ·rcases lt_or_ge (v) (1) with t7|t7
         ·rcases lt_or_ge (k) (2) with t8|t8
          ·rcases lt_or_ge (D) (4) with t9|t9
           ·linarith only[bn,vn,sern,t3,ord,t6,zz,sbg,sc0,sold,un,t2,t1,t8,t9,t4]
           ·rcases lt_or_ge (y) (4) with t10|t10
            ·rcases lt_or_ge (D) (5) with t11|t11
             ·linarith only[bn,vn,sern,ord,t6,zz,sbg,sc0,sold,un,t2,t1,t8,t11,t10,t4]
             ·rcases lt_or_ge (y) (2) with t12|t12
              ·rcases lt_or_ge (D) (6) with t13|t13
               ·linarith only[bn,vn,sern,ord,t6,zz,sbg,sc0,sold,t12,un,t2,t1,t8,t13,t4]
               ·linarith only[ii,bi,eu,so,zn,ord,sc0,sc2,sbad,t5,un,t1,t7,t13]
              ·rcases snv with t13|t13
               ·rcases shf2 with t14|t14|t14
                ·linarith only[t14,sc0,sc2,t1]
                ·linarith only[bn,vn,so,an,ord,t6,zz,sbg,t14,un,t8,t13]
                ·linarith only[ii,bi,eu,so,zn,ord,t14,sc0,sc2,sbad,t5,un,t1,t7]
               ·rcases shf2 with t14|t14|t14
                ·linarith only[sc0,sc2,t1,t14]
                ·linarith only[bn,vn,so,ord,t6,zz,sbg,un,t8,t14,t13]
                ·linarith only[ii,bi,eu,so,zn,ord,sc0,sc2,sbad,t5,un,t1,t7,t14]
            ·rcases snv with t11|t11
             ·rcases shf2 with t12|t12|t12
              ·linarith only[sc0,sc2,t1,t12]
              ·linarith only[bn,vn,so,an,ord,t6,zz,sbg,un,t8,t11,t12]
              ·linarith only[ii,bi,eu,so,zn,ord,sc0,sc2,sbad,t5,un,t1,t7,t12]
             ·rcases shf2 with t12|t12|t12
              ·linarith only[sc0,sc2,t1,t12]
              ·linarith only[bn,vn,so,ord,t6,zz,sbg,un,t11,t8,t12]
              ·linarith only[ii,bi,eu,so,zn,ord,sc0,sc2,sbad,t5,un,t1,t7,t12]
          ·linarith only[ii,bi,eu,so,zn,ord,sc0,sc2,sbad,t0,un,t1,t7,t8]
         ·linarith only[ii,bi,so,zn,skv,ord,sc0,sc2,sbad,t0,un,t1,t7]
        ·linarith only[bi,iv,eu,so,zn,ord,t6,sc0,sc2,sbad,t0,t5,un,t1]
     ·rcases snv with t4|t4
      ·rcases shf2 with t5|t5|t5
       ·linarith only[sc0,sc2,t5,t1]
       ·linarith only[ii,bi,vn,eu,so,an,zn,ord,sbg,scn,sbad,t0,t4,un,t5]
       ·linarith only[ii,bi,vn,so,zn,skv,ord,sc0,sc2,sbad,un,t5,t1]
      ·rcases shf2 with t5|t5|t5
       ·linarith only[sc0,sc2,t1,t5]
       ·rcases lt_or_ge (((r-e)/2)) (2) with t6|t6
        ·rcases lt_or_ge (k) (1) with t7|t7
         ·linarith only[vn,iv,eu,so,ord,zz,sbg,scn,sbad,t0,un,t7,t5,t4]
         ·linarith only[bi,iv,eu,sern,zn,ord,t6,sbg,scn,sbad,t0,un,t7,t5,t4]
        ·rcases lt_or_ge (k) (2) with t7|t7
         ·linarith only[bi,vn,eu,sern,so,ord,t6,zz,sc0,sc2,sbad,t0,un,t1,t7]
         ·rcases lt_or_ge (v) (1) with t8|t8
          ·linarith only[ii,bi,eu,so,zn,ord,sc0,sc2,sbad,t0,un,t1,t7,t8]
          ·linarith only[ii,bi,eu,sern,so,ord,t6,zz,sc0,sc2,sbad,t0,un,t1,t8]
       ·linarith only[ii,bi,vn,so,zn,skv,ord,sc0,sc2,sbad,un,t1,t5]
   ·rcases lt_or_ge (D) (11) with t2|t2
    ·rcases lt_or_ge ((g/8)) (3) with t3|t3
     ·linarith only[ii,bi,vn,eu,so,sgd0,t3,ord,zz,sc0,sbad,sre,un,lg,t1]
     ·linarith only[ii,bi,vn,eu,so,sgd0,t3,ord,zz,sc0,sbad,t2,un,lg,t1]
    ·rcases lt_or_ge ((g/8)) (4) with t3|t3
     ·linarith only[ii,bi,vn,so,zn,sgd0,skv,t3,ord,sc2,sbad,t2,un]
     ·linarith only[ii,bi,vn,eu,so,zn,sgd0,skv,t3,ord,sc2,sbad,un,lg]
 ·have ex0:=ex (by clear * - ge;omega)
  by_contra! hbad
  have sbad:320000*i-130240*b-189760*v+129576*k+30424*r-100480*e-60184*w-24420*g+16280*(2*D)+14245*(g-g%16)≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have sc2:g-8≤(g-g%16):=by clear * - gd;omega
  have sc4:g≤8∨16≤g:=by clear * - gd ge;omega
  have scn:0≤(g-g%16):=by clear * - gd ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*(u/2)-u≤D:=by clear * - lo;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sflat:16≤g∨u≤0∨u≤4*(u/4)+1:=by clear * - flat gd ge zz;omega
  have srise:16≤g∨4*(u/4)+1≤u∨2≤D:=by clear * - rise zz ge gd;omega
  have suhi:u-2*(u/2)≤1:=by clear * - ii;omega
  have sv0:4*(u/4)≤u:=by clear * - ii;omega
  have sva:v≤0∨a=1:=by clear * - va ii iv;omega
  rcases sflat with t0|t0|t0
  ·linarith only[ii,bi,vn,eu,so,an,sdp,sc2,sbad,t0,wm,wv]
  ·rcases lt_or_ge (r) (10) with t1|t1
   ·linarith only[bi,vn,eu,so,an,zn,ord,sdp,sbg,scn,sbad,t1,t0,wm]
   ·linarith only[ii,bi,vn,eu,so,an,zn,ord,sdp,sc2,sbad,t1,t0,wm]
  ·rcases lt_or_ge (((r-e)/2)) (3) with t1|t1
   ·rcases lt_or_ge ((u/4)) (2) with t2|t2
    ·linarith only[vn,iv,eu,sern,so,an,zn,ord,sdp,sbg,scn,sbad,t0,wm,t2,t1]
    ·linarith only[bi,vn,iv,eu,sern,an,ord,sdp,zz,scn,sv0,sbad,wm,wv,t2,t1]
   ·rcases sc4 with t2|t2
    ·rcases lt_or_ge ((u/4)) (1) with t3|t3
     ·rcases lt_or_ge (k) (4) with t4|t4
      ·linarith only[ii,bi,vn,eu,so,an,sdp,sbg,sc2,sbad,wm,t4]
      ·rcases sva with t5|t5
       ·linarith only[ii,bi,eu,so,zn,t3,ord,sdp,sc2,sbad,t0,t5,t2,t4]
       ·linarith only[ii,bi,eu,so,zn,t3,ord,sdp,sbg,sc2,sbad,t0,t5,wm,t4]
     ·rcases lt_or_ge ((u/2)) (2) with t4|t4
      ·linarith only[t3,suhi,sv0,t4]
      ·rcases lt_or_ge (k-r) (-1) with t5|t5
       ·rcases srise with t6|t6|t6
        ·linarith only[t6,t2]
        ·rcases lt_or_ge (((r-e)/2)) (4) with t7|t7
         ·linarith only[bi,vn,eu,sern,so,t3,ord,sdu,t6,zz,sc2,sbad,t5,t7,t2,t4]
         ·linarith only[ii,bi,vn,eu,sern,so,ord,sdp,sdu,zz,sc2,sbad,t7,t2,t4]
        ·linarith only[ii,bi,vn,eu,sern,so,ord,sdu,t6,zz,sc2,sbad,t2,t1,t4]
       ·rcases lt_or_ge ((u/4)) (2) with t6|t6
        ·rcases lt_or_ge (v) (1) with t7|t7
         ·rcases lt_or_ge (r) (7) with t8|t8
          ·linarith only[ii,bi,vn,sern,so,ord,sdp,sdu,zz,t8,sc2,sbad,t2,t1,t4]
          ·linarith only[ii,bi,sern,zn,ord,sdp,t6,t8,sc2,sbad,t0,t5,t2,t7,t1]
         ·linarith only[ii,bi,eu,sern,so,ord,sdp,sdu,zz,sc2,sbad,t2,t7,t1,t4]
        ·linarith only[ii,bi,iv,eu,ord,sdp,t6,zz,sc2,sv0,sbad,wp,wv,t2]
    ·linarith only[ii,bi,vn,eu,so,an,sdp,sc2,sbad,wm,wv,t2]

private theorem frz3low67Cost72 {i b v k r e w g a z u n D:ℤ} (mid:Middle69 i v k r e w g a) (pol:g=0 → w≤0 ∨ 1≤ i ∨ 2≤ a) (src:g=0 → e=1 → i+v=0)
  (ft:Frame 3 1 i b v k r e w g a z u n D) (hf:HFlat g z u n (2*D)) :
  0≤91500*k+30500*r-34020*e-30500*w-45750*g+221308*i-99308*b-144692*v+30500*(2*D)+22875*(g-g%16)+56712*(if 0<g then e else 0):=by
 have prev0:=frz3low67 mid pol src ft hf
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 unfold HFlat at hf
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by clear * - g0;omega:¬0<g)] at prev0 ⊢
  have sx0:=src g0
  have px0:=pol g0
  by_contra! hbad
  have sbad:221308*i-99308*b-144692*v+91500*k+30500*r-34020*e-30500*w-45750*g+30500*(2*D)+22875*(g-g%16)≤ -1:=by clear * - hbad;omega
  have scn:0≤(g-g%16):=by clear * - gd g0;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*((u-4*(z/8))/2)-(u-4*(z/8))≤D:=by clear * - lo zd;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sev:e+i+v≤1:=by clear * - sx0 ii vn eu iv;omega
  have skv:2*v-i≤k:=by clear * - ii iv ki bn so z3;omega
  have sminus:-w≤k+i:=by clear * - ki zero ii;omega
  have sold:15*i-5*b-9*v+6*k+2*r-2*e-2*w-3*g+2*(2*D)+2*(g-g%16)≥0:=by clear * - prev0;omega
  have sre:e≤r:=by clear * - er rn eu en;omega
  have ssc:e≤0∨i+v=0:=by clear * - sx0 eu;omega
  have suhi:(u-4*(z/8))-2*((u-4*(z/8))/2)≤1:=by clear * - ii;omega
  have swv:w≤r+i-2*v:=by clear * - wi ii iv z3;omega
  have szd0:z=8*(z/8):=by clear * - zd;omega
  rcases zl with t0|t0
  ·rcases lt_or_ge (k) (1) with t1|t1
   ·linarith only[bi,so,swv,scn,sbad,sold,sre,t0,wi,t1,g0]
   ·linarith only[ii,bi,iv,eu,swv,scn,sbad,t0,t1,g0]
  ·rcases ssc with t1|t1
   ·linarith only[bi,vn,scn,sbad,t0,t1,skv,g0]
   ·rcases lt_or_ge (((u-4*(z/8))/2)) (0) with t2|t2
    ·rcases lt_or_ge (((r-e)/2)) (1) with t3|t3
     ·linarith only[vn,sern,szd0,ord,suhi,sev,t3,t2,sminus]
     ·rcases lt_or_ge (((u-4*(z/8))/2)) (-1) with t4|t4
      ·linarith only[bi,vn,szd0,ord,sdp,suhi,scn,sbad,sev,t4,t1,skv,g0]
      ·linarith only[ii,bi,sern,so,szd0,ord,sdp,sdu,scn,sbad,t3,t4,t1,skv,g0]
    ·linarith only[bi,vn,so,szd0,ord,sdu,scn,sbad,sold,sre,t0,t1,t2,g0]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·rw[if_pos (by clear * - ge;omega:0<g)] at prev0 ⊢
  by_contra! hbad
  have sbad:221308*i-99308*b-144692*v+91500*k+30500*r-34020*e-30500*w-45750*g+30500*(2*D)+22875*(g-g%16)+56712*e≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have sc0:(g-g%16)=16*(g/16):=by clear * - ii;omega
  have sc2:g-8≤(g-g%16):=by clear * - gd;omega
  have scn:0≤(g-g%16):=by clear * - gd ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*(u/2)-u≤D:=by clear * - lo;omega
  have sev:v≤e:=by clear * - ve ii iv en;omega
  have smc:g=8∨2*g≤3*(g-g%16):=by clear * - ge gd;omega
  have sold:15*i-5*b-9*v+6*k+2*r-2*e-2*w-3*g+2*(2*D)+2*(g-g%16)+3*e≥0:=by clear * - prev0;omega
  have suhi:u-2*(u/2)≤1:=by clear * - ii;omega
  have sv0:4*(u/4)≤u:=by clear * - ii;omega
  rcases far with t0|t0
  ·rcases lt_or_ge ((u/4)) (1) with t1|t1
   ·rcases lt_or_ge ((u/2)) (1) with t2|t2
    ·rcases lt_or_ge (r) (9) with t3|t3
     ·linarith only[bn,vn,iv,so,zn,ord,suhi,sbg,t3,t0,t2]
     ·rcases lt_or_ge (k) (3) with t4|t4
      ·linarith only[bi,vn,so,sdp,sbg,scn,sbad,sev,t4,t0]
      ·rcases smc with t5|t5
       ·rcases lt_or_ge (i) (1) with t6|t6
        ·rcases lt_or_ge ((g/16)) (1) with t7|t7
         ·linarith only[bi,sbad,sold,sev,t6,t7,sc0]
         ·linarith only[ii,bi,so,sdp,sbad,sev,t3,t4,t7,t5,sc0]
        ·linarith only[bi,so,sdp,scn,sbad,sev,t3,t4,t6,t5]
       ·linarith only[ii,bi,so,sdp,sbad,sev,t4,t5,gr]
    ·rcases lt_or_ge (i) (1) with t3|t3
     ·rcases lt_or_ge ((g/16)) (1) with t4|t4
      ·linarith only[bi,sbad,sold,sev,t3,t4,sc0]
      ·linarith only[ii,bi,vn,so,ord,sdp,sdu,zz,sbad,sev,t4,sc2,t2,gr,sc0]
     ·linarith only[bi,vn,so,ord,sdp,sdu,zz,sbg,sbad,sev,t3,sc2,t2,gr]
   ·rcases lt_or_ge (k) (6) with t2|t2
    ·linarith only[bi,vn,so,ord,sdp,zz,sbg,sbad,sev,sc2,t1,t2,sv0,gr]
    ·linarith only[ii,bi,so,sdp,sbg,sbad,sev,sc2,t2,gr]
  ·linarith only[bi,ki,so,sdp,sbg,scn,sbad,sev,t0]
 ·rw[if_pos (by clear * - ge;omega:0<g)] at prev0 ⊢
  by_contra! hbad
  have sbad:221308*i-99308*b-144692*v+91500*k+30500*r-34020*e-30500*w-45750*g+30500*(2*D)+22875*(g-g%16)+56712*e≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have sc0:(g-g%16)=16*(g/16):=by clear * - ii;omega
  have sc2:g-8≤(g-g%16):=by clear * - gd;omega
  have scn:0≤(g-g%16):=by clear * - gd ge;omega
  have sev:v≤e:=by clear * - ve ii iv en;omega
  have shf:16≤g∨2≤D:=by clear * - hf zz un np ge gd;omega
  have shf2:16≤g∨n≤3∨6≤D:=by clear * - hf zz un np ge gd;omega
  have snv:a+2*g-w-r≤2*n∨2*g-r-i≤4*n:=by clear * - nv0;omega
  have sold:15*i-5*b-9*v+6*k+2*r-2*e-2*w-3*g+2*(2*D)+2*(g-g%16)+3*e≥0:=by clear * - prev0;omega
  rcases lt_or_ge ((g/16)) (1) with t0|t0
  ·rcases snv with t1|t1
   ·rcases shf2 with t2|t2|t2
    ·linarith only[t0,sc2,t2,sc0]
    ·rcases shf with t3|t3
     ·linarith only[ii,bi,vn,en,so,an,ord,zz,lg,sbad,un,t3,sc2,t1,t2]
     ·linarith only[ii,bi,vn,en,so,an,zn,ord,sbg,sbad,un,t3,sc2,t1,t2]
    ·linarith only[ii,bi,vn,en,rn,so,ord,zz,sbad,un,t0,sc2,t2,sc0]
   ·rcases shf2 with t2|t2|t2
    ·linarith only[t0,sc2,t2,sc0]
    ·rcases lt_or_ge (k) (1) with t3|t3
     ·rcases lt_or_ge (D) (3) with t4|t4
      ·linarith only[bn,vn,iv,ord,zz,sbg,sbad,sold,un,t3,t4,t0,sc0]
      ·linarith only[vn,iv,en,so,ord,zz,sbg,scn,sbad,un,t3,t4,t1,t2]
     ·rcases shf with t4|t4
      ·linarith only[t4,t0,sc2,sc0]
      ·rcases lt_or_ge (i) (1) with t5|t5
       ·linarith only[bi,sbad,sold,sev,t0,t5,sc0]
       ·linarith only[bi,iv,en,zn,ord,sbad,un,t3,t4,t0,sc2,t5,sc0]
    ·linarith only[ii,bi,vn,en,rn,so,ord,zz,sbad,un,t0,sc2,t2,sc0]
  ·linarith only[ii,bi,vn,en,rn,so,ord,zz,lg,sbad,un,t0,sc2,sc0]
 ·rw[if_pos (by clear * - ge;omega:0<g)] at prev0 ⊢
  by_contra! hbad
  have sbad:221308*i-99308*b-144692*v+91500*k+30500*r-34020*e-30500*w-45750*g+30500*(2*D)+22875*(g-g%16)+56712*e≤ -1:=by clear * - hbad;omega
  have sbg:8≤g:=by clear * - gd ge;omega
  have sc0:(g-g%16)=16*(g/16):=by clear * - ii;omega
  have sc2:g-8≤(g-g%16):=by clear * - gd;omega
  have scn:0≤(g-g%16):=by clear * - gd ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*(u/2)-u≤D:=by clear * - lo;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sev:v≤e:=by clear * - ve ii iv en;omega
  have sold:15*i-5*b-9*v+6*k+2*r-2*e-2*w-3*g+2*(2*D)+2*(g-g%16)+3*e≥0:=by clear * - prev0;omega
  have suhi:u-2*(u/2)≤1:=by clear * - ii;omega
  have sulo:0≤u-2*(u/2):=by clear * - ii;omega
  rcases lt_or_ge ((g/16)) (1) with t0|t0
  ·rcases lt_or_ge ((u/2)) (3) with t1|t1
   ·rcases lt_or_ge (((r-e)/2)) (3) with t2|t2
    ·linarith only[vn,iv,eu,sern,so,an,zn,ord,sdp,suhi,sbg,wm,scn,sbad,t1,t2]
    ·rcases lt_or_ge ((u/2)) (1) with t3|t3
     ·rcases lt_or_ge (r) (9) with t4|t4
      ·linarith only[vn,iv,en,so,an,zn,ord,sdp,suhi,sbg,wm,scn,sbad,t3,t4]
      ·rcases lt_or_ge (i) (1) with t5|t5
       ·linarith only[bi,sbad,sold,sev,t0,t5,sc0]
       ·rcases lt_or_ge (((r-e)/2)) (5) with t6|t6
        ·linarith only[bi,vn,sern,so,an,sdp,wm,scn,sbad,t4,sc2,t6,t5]
        ·linarith only[bi,vn,en,sern,so,an,sdp,wm,scn,sbad,sc2,t6,t5]
     ·rcases lt_or_ge (k-r) (-3) with t4|t4
      ·linarith only[bi,vn,en,so,ord,sdu,zz,sbad,t3,t4,t0,sc2,sc0]
      ·rcases lt_or_ge (k) (4) with t5|t5
       ·linarith only[bn,vn,iv,so,an,sbg,wm,t4,t5]
       ·rcases lt_or_ge (u-2*(u/2)) (1) with t6|t6
        ·rcases lt_or_ge (i) (1) with t7|t7
         ·linarith only[bi,sbad,sold,sev,t0,t7,sc0]
         ·linarith only[bi,vn,sern,so,an,zn,ord,sdu,wm,scn,sbad,sev,t1,t2,t6,t7]
        ·rcases lt_or_ge (D) (0) with t7|t7
         ·rcases lt_or_ge (k-r) (-1) with t8|t8
          ·rcases lt_or_ge ((u/2)) (2) with t9|t9
           ·rcases lt_or_ge (i) (1) with t10|t10
            ·linarith only[bi,sbad,sold,sev,t0,t10,sc0]
            ·linarith only[bi,iv,en,zn,ord,sdp,suhi,sbad,t9,t0,sc2,t10,t5,sc0]
           ·linarith only[bi,vn,en,so,ord,sdp,zz,sbad,t9,t0,sc2,t6,t8,sc0]
          ·rcases lt_or_ge (i) (1) with t9|t9
           ·linarith only[bi,sbad,sold,t9,sev,t0,sc0]
           ·linarith only[bi,iv,en,sern,zn,ord,sdp,suhi,sbad,t9,t0,sc2,t1,t2,t8,sc0]
         ·rcases lt_or_ge (i) (1) with t8|t8
          ·linarith only[bi,sbad,sold,sev,t0,t8,sc0]
          ·linarith only[bi,vn,en,sern,so,an,wm,scn,sbad,sc2,t2,t7,t8]
   ·linarith only[ii,bi,en,so,ord,sulo,sdu,zz,wv,wp,sbad,t0,sc2,t1,sc0]
  ·linarith only[ii,bi,vn,en,so,an,sdp,wm,wv,sbad,t0,sc2,sc0]

private theorem frf2wide70Cost72 {i b v k r e w g a z u n D:ℤ} (ft:Frame 2 0 i b v k r e w g a z u n D) :
 0≤431070379976*k+103102245174*r-43471675210*e-252178670084*w-59630569964*g+862140759952*i-178891709892*b-647818408115*v+59630569964*D+52802374850*(a-a%2)+59630569964*(g-g%8):=by
 have prev0:=frf2wide70 ft
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·by_contra! hbad
  have sap:0≤(a/2):=by clear * - an;omega
  have sbad:862140759952*i-178891709892*b-647818408115*v+431070379976*k+103102245174*r-43471675210*e-252178670084*w-59630569964*g+59630569964*D+52802374850*(2*(a/2))+59630569964*(g-g%8)≤ -1:=by clear * - hbad;omega
  have scn:0≤(g-g%8):=by clear * - gd g0;omega
  have sold:116*i-24*b-88*v+58*k+14*r-6*e-34*w-8*g+8*D+7*(2*(a/2))+8*(g-g%8)≥0:=by clear * - prev0;omega
  rcases zl with t0|t0
  ·linarith only[ii,bi,vn,en,so,scn,sbad,sold,t0,wi,sap,g0]
  ·linarith only[ii,bi,vn,ki,so,scn,sbad,sold,t0,sap,g0]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·by_contra! hbad
  have saa1:a≤2*(a/2)+1:=by clear * - ii;omega
  have sap:0≤(a/2):=by clear * - an;omega
  have sbad:862140759952*i-178891709892*b-647818408115*v+431070379976*k+103102245174*r-43471675210*e-252178670084*w-59630569964*g+59630569964*D+52802374850*(2*(a/2))+59630569964*(g-g%8)≤ -1:=by clear * - hbad;omega
  have sc2:g-4≤(g-g%8):=by clear * - gd;omega
  have scn:0≤(g-g%8):=by clear * - gd ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*(u/2)-u≤D:=by clear * - lo;omega
  have sev:v≤e:=by clear * - ve ii iv en;omega
  have sold:116*i-24*b-88*v+58*k+14*r-6*e-34*w-8*g+8*D+7*(2*(a/2))+8*(g-g%8)≥0:=by clear * - prev0;omega
  have srg:g+e≤r:=by clear * - gr gd er en eu;omega
  have suhi:u-2*(u/2)≤1:=by clear * - ii;omega
  have sulo:0≤u-2*(u/2):=by clear * - ii;omega
  rcases lt_or_ge (k-r) (-2) with t0|t0
  ·linarith only[ii,bn,vn,eu,so,sdp,scn,sbad,t0,sc2,srg,sap]
  ·rcases lt_or_ge ((u/2)) (1) with t1|t1
   ·linarith only[ii,bi,iv,zn,ord,sdp,suhi,ge,scn,sbad,sev,t0,t1,srg,sap]
   ·rcases lt_or_ge (k) (3) with t2|t2
    ·linarith only[bn,vn,en,so,ord,sdp,sdu,ge,zz,scn,sbad,t1,t2,srg,sap]
    ·rcases lt_or_ge ((u/2)) (2) with t3|t3
     ·linarith only[ii,bi,iv,eu,so,zn,ord,sdp,suhi,sbad,t3,sc2,t2,sap]
     ·rcases wf with t4|t4
      ·linarith only[ii,bi,iv,eu,so,ord,sulo,sdu,zz,sbad,t3,t4,sc2,sap]
      ·rcases lt_or_ge ((a/2)) (1) with t5|t5
       ·linarith only[ii,bi,so,ord,sdu,zz,scn,sbad,t3,t4,sc2,t2,t5,saa1,gr,srg]
       ·linarith only[ii,vn,en,so,sdp,scn,sbad,sold,sc2,t5,gr]
 ·by_contra! hbad
  have sap:0≤(a/2):=by clear * - an;omega
  have sbad:862140759952*i-178891709892*b-647818408115*v+431070379976*k+103102245174*r-43471675210*e-252178670084*w-59630569964*g+59630569964*D+52802374850*(2*(a/2))+59630569964*(g-g%8)≤ -1:=by clear * - hbad;omega
  have scn:0≤(g-g%8):=by clear * - gd ge;omega
  have skv:e+2*v-i≤k:=by clear * - ii iv bn so kn er rn en eu vr ve;omega
  have sold:116*i-24*b-88*v+58*k+14*r-6*e-34*w-8*g+8*D+7*(2*(a/2))+8*(g-g%8)≥0:=by clear * - prev0;omega
  linarith only[ii,bn,vn,so,zn,ord,scn,sbad,sold,skv,un,sap,lg]
 ·by_contra! hbad
  have saa1:a≤2*(a/2)+1:=by clear * - ii;omega
  have sap:0≤(a/2):=by clear * - an;omega
  have sbad:862140759952*i-178891709892*b-647818408115*v+431070379976*k+103102245174*r-43471675210*e-252178670084*w-59630569964*g+59630569964*D+52802374850*(2*(a/2))+59630569964*(g-g%8)≤ -1:=by clear * - hbad;omega
  have sc0:(g-g%8)=8*(g/8):=by clear * - ii;omega
  have sc2:g-4≤(g-g%8):=by clear * - gd;omega
  have scn:0≤(g-g%8):=by clear * - gd ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*(u/2)-u≤D:=by clear * - lo;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sev:v≤e:=by clear * - ve ii iv en;omega
  have smc:g=4∨2*g≤3*(g-g%8):=by clear * - ge gd;omega
  have sold:116*i-24*b-88*v+58*k+14*r-6*e-34*w-8*g+8*D+7*(2*(a/2))+8*(g-g%8)≥0:=by clear * - prev0;omega
  have suhi:u-2*(u/2)≤1:=by clear * - ii;omega
  have sulo:0≤u-2*(u/2):=by clear * - ii;omega
  rcases lt_or_ge (k-r) (-2) with t0|t0
  ·linarith only[ii,bn,vn,eu,so,an,sdp,wm,scn,sbad,t0,sc2,sap]
  ·rcases lt_or_ge ((u/2)) (1) with t1|t1
   ·linarith only[ii,bi,eu,so,an,zn,ord,sdp,suhi,ge,wm,scn,sbad,t0,t1,sap]
   ·rcases lt_or_ge (2*r-w) (5) with t2|t2
    ·rcases smc with t3|t3
     ·rcases lt_or_ge (r) (5) with t4|t4
      ·rcases lt_or_ge (k) (3) with t5|t5
       ·rcases lt_or_ge (((r-e)/2)) (2) with t6|t6
        ·rcases lt_or_ge ((u/2)) (2) with t7|t7
         ·linarith only[vn,eu,sern,so,an,zn,ord,sdp,suhi,ge,wm,scn,sbad,sold,t6,t7,sap]
         ·rcases lt_or_ge (r) (3) with t8|t8
          ·linarith only[vn,iv,an,ge,wm,wv,t8]
          ·rcases lt_or_ge (i) (1) with t9|t9
           ·linarith only[vn,eu,sern,an,ge,wm,sbad,sold,t9,t6,t5,sap]
           ·linarith only[bi,vn,sern,so,ord,sdu,zz,wm,scn,sbad,sold,t9,t3,t6,t7,t8,saa1]
        ·linarith only[bn,vn,en,sern,so,ord,sdp,sdu,zz,scn,sbad,t3,t1,t6,t5,sap]
       ·rcases lt_or_ge (((r-e)/2)) (2) with t6|t6
        ·linarith only[ii,bi,vn,sern,an,sdp,ge,wm,scn,sbad,sold,t6,t5,sap]
        ·rcases lt_or_ge ((a/2)) (1) with t7|t7
         ·linarith only[ii,bi,sern,sdp,wm,scn,sbad,sev,t3,t4,t6,t7,t5,saa1]
         ·linarith only[ii,bi,vn,en,sdp,scn,sbad,sold,t3,t4,t7,t5]
      ·linarith only[ii,bn,vn,eu,so,an,sdp,wm,scn,sbad,t3,t4,saa1]
     ·rcases lt_or_ge ((g-g%8)) (3) with t4|t4
      ·linarith only[ge,t3,t4]
      ·rcases lt_or_ge ((g/8)) (1) with t5|t5
       ·linarith only[t4,t5,sc0]
       ·rcases lt_or_ge (((r-e)/2)) (5) with t6|t6
        ·rcases lt_or_ge (k) (8) with t7|t7
         ·linarith only[ii,bn,vn,en,so,an,sdp,wm,sbad,sold,t7,t5,sap,sc0]
         ·rcases lt_or_ge ((u/2)) (8) with t8|t8
          ·linarith only[ii,bi,vn,sern,zn,ord,sdp,suhi,sbad,sold,sc2,t6,t7,t8,sap]
          ·linarith only[bi,vn,en,sern,ord,sulo,sdu,zz,sbad,sold,sc2,t6,t8,sap]
        ·linarith only[ii,vn,en,sern,so,sdp,sbad,sold,sc2,t6,sap]
    ·linarith only[ii,bi,eu,so,ord,sdp,sdu,zz,sbad,t0,sc2,t1,t2,sap]

private theorem frf2final70Cost72 {i b v k r e w g a z u n D:ℤ} (ft:Frame 2 0 i b v k r e w g a z u n D) :
 0≤2092055648*k+732644754*r-334788406*e-1303677236*w-397856348*g+4184111296*i-596841912*b-3451585727*v+397856348*D+302299598*(a-a%2)+379438592*(g-g%8)+368355120*(if 0<g then e else 0):=by
 have prev0:=frf2final70 ft
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by clear * - g0;omega:¬0<g)] at prev0 ⊢
  by_contra! hbad
  have sap:0≤(a/2):=by clear * - an;omega
  have sbad:4184111296*i-596841912*b-3451585727*v+2092055648*k+732644754*r-334788406*e-1303677236*w-397856348*g+397856348*D+302299598*(2*(a/2))+379438592*(g-g%8)≤ -1:=by clear * - hbad;omega
  have scn:0≤(g-g%8):=by clear * - gd g0;omega
  have sold:40*i-5*b-35*v+20*k+8*r-4*e-13*w-4*g+4*D+3*(2*(a/2))+4*(g-g%8)≥0:=by clear * - prev0;omega
  rcases zl with t0|t0
  ·linarith only[ii,bi,vn,en,so,scn,sbad,sold,t0,wi,sap,g0]
  ·linarith only[ii,bi,vn,ki,so,scn,sbad,sold,t0,sap,g0]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·rw[if_pos (by clear * - ge;omega:0<g)] at prev0 ⊢
  by_contra! hbad
  have saa1:a≤2*(a/2)+1:=by clear * - ii;omega
  have sap:0≤(a/2):=by clear * - an;omega
  have sbad:4184111296*i-596841912*b-3451585727*v+2092055648*k+732644754*r-334788406*e-1303677236*w-397856348*g+397856348*D+302299598*(2*(a/2))+379438592*(g-g%8)+368355120*e≤ -1:=by clear * - hbad;omega
  have sc2:g-4≤(g-g%8):=by clear * - gd;omega
  have scn:0≤(g-g%8):=by clear * - gd ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*(u/2)-u≤D:=by clear * - lo;omega
  have sev:v≤e:=by clear * - ve ii iv en;omega
  have sold:40*i-5*b-35*v+20*k+8*r-4*e-13*w-4*g+4*D+3*(2*(a/2))+4*(g-g%8)+5*e≥0:=by clear * - prev0;omega
  have srg:g+e≤r:=by clear * - gr gd er en eu;omega
  have suhi:u-2*(u/2)≤1:=by clear * - ii;omega
  rcases lt_or_ge (k-r) (-1) with t0|t0
  ·rcases lt_or_ge ((u/2)) (1) with t1|t1
   ·linarith only[ii,bn,vn,en,so,zn,ord,sdp,suhi,ge,scn,sbad,t1,gr,sap]
   ·linarith only[bn,vn,en,so,ord,sdp,sdu,zz,scn,sbad,t0,sc2,t1,gr,sap]
  ·rcases wf with t1|t1
   ·linarith only[ii,bn,en,so,sdp,ge,scn,sbad,t0,t1,gr,sap]
   ·rcases lt_or_ge ((a/2)) (1) with t2|t2
    ·linarith only[ii,bi,sdp,ge,scn,sbad,sev,t0,t1,t2,saa1,gr,srg]
    ·rcases lt_or_ge (k) (4) with t3|t3
     ·linarith only[ii,bn,vn,en,so,sdp,scn,sbad,sold,t3,t2,srg]
     ·linarith only[ii,bi,vn,en,so,sdp,sbad,sold,t3,sc2,t1,saa1,srg]
 ·rw[if_pos (by clear * - ge;omega:0<g)] at prev0 ⊢
  by_contra! hbad
  have sap:0≤(a/2):=by clear * - an;omega
  have sbad:4184111296*i-596841912*b-3451585727*v+2092055648*k+732644754*r-334788406*e-1303677236*w-397856348*g+397856348*D+302299598*(2*(a/2))+379438592*(g-g%8)+368355120*e≤ -1:=by clear * - hbad;omega
  have scn:0≤(g-g%8):=by clear * - gd ge;omega
  linarith only[ii,bn,vn,en,rn,so,zn,ord,scn,sbad,un,sap,lg]
 ·rw[if_pos (by clear * - ge;omega:0<g)] at prev0 ⊢
  by_contra! hbad
  have saa1:a≤2*(a/2)+1:=by clear * - ii;omega
  have sap:0≤(a/2):=by clear * - an;omega
  have sbad:4184111296*i-596841912*b-3451585727*v+2092055648*k+732644754*r-334788406*e-1303677236*w-397856348*g+397856348*D+302299598*(2*(a/2))+379438592*(g-g%8)+368355120*e≤ -1:=by clear * - hbad;omega
  have sc0:(g-g%8)=8*(g/8):=by clear * - ii;omega
  have sc2:g-4≤(g-g%8):=by clear * - gd;omega
  have scn:0≤(g-g%8):=by clear * - gd ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sdu:2*(u/2)-u≤D:=by clear * - lo;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sg2:g≤8∨12≤g:=by clear * - gd;omega
  have sold:40*i-5*b-35*v+20*k+8*r-4*e-13*w-4*g+4*D+3*(2*(a/2))+4*(g-g%8)+5*e≥0:=by clear * - prev0;omega
  have suhi:u-2*(u/2)≤1:=by clear * - ii;omega
  rcases lt_or_ge ((u/2)) (1) with t0|t0
  ·linarith only[ii,bn,vn,en,so,an,zn,ord,sdp,suhi,ge,wm,scn,sbad,t0,sap]
  ·rcases lt_or_ge (2*r-w) (4) with t1|t1
   ·rcases lt_or_ge (w) (5) with t2|t2
    ·linarith only[ii,bn,iv,en,so,an,ord,sdu,ge,zz,wm,scn,sbad,t0,t2,sap]
    ·rcases lt_or_ge (k-r) (-1) with t3|t3
     ·rcases lt_or_ge (i) (1) with t4|t4
      ·linarith only[bn,vn,en,so,an,sdp,wm,sbad,t3,t4,sc2,t2,sap]
      ·linarith only[bn,vn,so,an,sdp,wm,sbad,sold,t3,t4,sc2,t2,sap]
     ·rcases lt_or_ge ((u/2)) (2) with t4|t4
      ·linarith only[zn,ord,suhi,t3,t4,t2]
      ·rcases lt_or_ge ((g/8)) (1) with t5|t5
       ·rcases lt_or_ge (((r-e)/2)) (2) with t6|t6
        ·rcases lt_or_ge (k) (3) with t7|t7
         ·rcases lt_or_ge (i) (1) with t8|t8
          ·linarith only[bn,vn,eu,sern,so,an,ge,wm,t6,t7,t8]
          ·linarith only[bi,vn,eu,so,ord,sdp,sdu,zz,sbad,sold,t4,sc2,t5,t8,sap,sc0]
         ·rcases lt_or_ge (2*r-w) (1) with t8|t8
          ·linarith only[ii,bi,vn,eu,wp,sbad,sold,sc2,t7,t5,t8,sap,sc0]
          ·linarith only[ii,bi,vn,eu,sern,sbad,sold,t6,t7,t5,t8,sap,sc0]
        ·rcases lt_or_ge ((a/2)) (1) with t7|t7
         ·linarith only[ii,bn,iv,en,sern,so,ord,sdu,zz,wm,sbad,t4,sc2,t6,t7,t5,saa1,sc0]
         ·rcases lt_or_ge (r) (5) with t8|t8
          ·linarith only[ii,bn,vn,sern,so,sdp,sbad,sold,sc2,t6,t7,t5,t8,sc0]
          ·linarith only[ii,bn,vn,en,ki,so,sdp,wm,sbad,sc2,t5,t8,saa1,sc0]
       ·rcases lt_or_ge (k-r) (0) with t6|t6
        ·linarith only[ii,bn,vn,en,so,an,sdp,wm,sbad,sc2,t6,t5,sap,sc0]
        ·rcases sg2 with t7|t7
         ·linarith only[ii,bn,vn,en,so,an,sdp,wm,wv,sbad,t7,t5,sap,sc0]
         ·rcases lt_or_ge ((g/8)) (2) with t8|t8
          ·rcases lt_or_ge (((r-e)/2)) (4) with t9|t9
           ·linarith only[vn,iv,eu,sern,an,wm,wv,t9,t7]
           ·rcases lt_or_ge (r) (9) with t10|t10
            ·linarith only[ii,bi,vn,sern,so,an,wm,sbad,sold,t9,t7,t10,t8,sap,sc0]
            ·linarith only[ii,bn,vn,en,so,sdp,wp,sbad,sc2,t10,t8,sap,sc0]
          ·linarith only[ii,bn,vn,en,so,an,sdp,wm,wv,sbad,sc2,t8,sap,sc0]
   ·linarith only[ii,bn,vn,en,so,an,ord,sdp,sdu,zz,wm,sbad,t0,sc2,t1,sap]

end
open AstraLog6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {i b v k r e w g a d u z n y c:ℤ}
section
lemma pd80 (st:Site i b v k r e w) (an:0≤a) (cn:0≤c) (td8:(k-r+w)%8=0) (wi:w≤r+i) :
  0≤3*k+10*r-5*e-8*w+4*c+13*i+3*b-15*v+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 first | omega | grind -ring
lemma pd81 (st:Site i b v k r e w) (an:0≤a) (g8:8≤g) (dv8:g%8=0) (cd8:c=g-g%16)
  (td8:(k-r+w)%8=0) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (wp:5*w≤4*g+4*r-2*e+5*i+2) :
  0≤3*k+10*r-5*e-8*w+4*c+13*i+3*b-15*v+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ere:e≤r:=by omega
 have ia:i≤1:=by omega
 have ex0:0≤a-a%2:=by omega
 have ex1:8≤g:=by omega
 have ex2:g%16≤8:=by omega
 by_contra! bad
 by_cases bc0:(k-r+w)/8≤1
 ·by_cases bc1:(r-e)/2≤2<;>omega
 have bc1:(g)/16≤0:=by omega
 have bc2:3≤(r-e)/2:=by omega
 by_cases bc3:v≤0
 ·by_cases bc4:k≤10<;>omega
 by_cases bc4:r≤8<;>omega
end
section
lemma pe80 (st:Site i b v k r e w) (an:0≤a) (te8:(k-r+w)%4=0)
  (de8 : -4≤d∧(d<0 → (k-r+w)%8=4)) (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) :
  0≤75*k+42*r-11*e-53*w-16*g+16*d+130*i+21*b-141*v+10*(a-a%2)+13*(g-g%16):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e≤r:=by omega
 have ia:i≤1:=by omega
 have az:0≤a-a%2:=by omega
 subst g
 have lb:=de8.1
 by_contra! bad
 have lim:k-r+w=0∨k-r+w=4∨k-r+w= -4:=by
  clear * - bad az lb eu rn so bi iv bn vn ii wi zero te8;omega
 clear te8
 rcases lim with h|h|h<;>first | omega | (by_cases hp:v=1<;>omega)
lemma pe81 (st:Site i b v k r e w) (an:0≤a) (g8:8≤g) (dv8:g%8=0) (te8:(k-r+w)%4=0)
  (de8 : -4≤d∧(d<0 → (k-r+w)%8=4)) (ve:v=1 → e=1) (gr:g≤r) (wf:w≤r+i∨w=2*g+a-r)
  (wc:w≤2*r+i) :
  0≤75*k+42*r-11*e-53*w-16*g+16*d+130*i+21*b-141*v+10*(a-a%2)+13*(g-g%16):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e≤r:=by omega
 have ia:i≤1:=by omega
 have az:0≤a-a%2:=by omega
 have cg:g%16≤8:=by omega
 have lb:=de8.1
 by_contra! bad
 have gz:g=8:=by
  clear * - bad g8 cg dv8 az lb an eu en ii iv bi bn vn so rn gr wf wc;omega
 subst g
 have rhi:r≤9:=by
  clear * - bad az lb an eu en ii iv bi bn vn so rn gr wf wc;omega
 have qr:k-r+w=0∨k-r+w=4∨k-r+w=8∨k-r+w=12∨k-r+w=16∨k-r+w=20∨k-r+w=24:=by omega
 rcases qr with h|h|h|h|h|h|h<;>first | omega | (interval_cases r<;>omega)
lemma pe82 (st:Site i b v k r e w) (an:0≤a) (g8:8≤g) (dv8:g%8=0) (kn:k=r-w)
  (ne8:a+2*g-w-r≤4*n∨2*g-r-i≤8*n) (ld8:4*(n-n%2)≤d) (dn:0≤d) :
  0≤75*k+42*r-11*e-53*w-16*g+16*d+130*i+21*b-141*v+10*(a-a%2)+13*(g-g%16):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e≤r:=by omega
 have ia:i≤1:=by omega
 have az:0≤a-a%2:=by omega
 have cg:g%16≤8:=by omega
 by_contra! bad
 have lim:g=8∧r≤3:=by omega
 obtain ⟨rfl,rhi⟩:=lim
 have nn:2≤n:=by omega
 have dl:8≤d:=by omega
 interval_cases r<;>first | omega | (by_cases hv:v=1<;>omega)
lemma pe83 (st:Site i b v k r e w) (an:0≤a) (g8:8≤g) (dv8:g%8=0) (te8:(k-r+w)%4=0)
  (de8 : -4≤d∧(d<0 → (k-r+w)%8=4)) (ve:v=1 → e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v)
  (wp:5*w≤4*g+4*r-2*e+5*i+2) (va:v=1 → a=1) :
  0≤75*k+42*r-11*e-53*w-16*g+16*d+130*i+21*b-141*v+10*(a-a%2)+13*(g-g%16):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e≤r:=by omega
 have ia:i≤1:=by omega
 have az:0≤a-a%2:=by omega
 have cg:g%16≤8:=by omega
 have lb:=de8.1
 by_contra! bad
 have ms:g=8∨g=16∨g=24∨g=32∨g=40:=by
  clear * - bad az lb an eu en ii iv bi bn vn so rn wm wv wp g8 dv8 cg;omega
 rcases ms with rfl|rfl|rfl|rfl|rfl
 ·have rr:5≤r∧r≤8∧a≤6:=by
   clear * - bad az lb an eu en ii iv bi bn vn so rn wm wv wp;omega
  obtain ⟨rlo,rhi,ahi⟩:=rr
  interval_cases r<;>first | omega | (interval_cases a<;>first | omega | (interval_cases i<;>omega))
 ·have rr:10≤r∧r≤13∧a≤5:=by
   clear * - bad az lb an eu en ii iv bi bn vn so rn wm wv wp;omega
  obtain ⟨rlo,rhi,ahi⟩:=rr
  interval_cases r<;>first | omega | (interval_cases a<;>first | omega | (interval_cases i<;>omega))
 ·have rr:15≤r∧r≤17∧a≤3:=by
   clear * - bad az lb an eu en ii iv bi bn vn so rn wm wv wp;omega
  obtain ⟨rlo,rhi,ahi⟩:=rr
  interval_cases r<;>first | omega | (interval_cases a<;>first | omega | (interval_cases i<;>omega))
 ·have rr:21≤r∧r≤22∧a≤2:=by
   clear * - bad az lb an eu en ii iv bi bn vn so rn wm wv wp;omega
  obtain ⟨rlo,rhi,ahi⟩:=rr
  interval_cases r<;>first | omega | (interval_cases a<;>first | omega | (interval_cases i<;>omega))
 ·have rr:26≤r∧r≤26∧a≤1:=by
   clear * - bad az lb an eu en ii iv bi bn vn so rn wm wv wp;omega
  obtain ⟨rlo,rhi,ahi⟩:=rr
  interval_cases r<;>first | omega | (interval_cases a<;>first | omega | (interval_cases i<;>omega))
end
section
lemma psm0 (st:Site i b v k r e w) (an:0≤a) (gn:0≤g)
  (cg:c=g-g%2∨(c=g-g%4∧g%2=0)) (wi:w≤r+i) :
  0≤21*k+39*r-15*e-40*w+20*c+100*i-11*b-42*v+8*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 grind -ring
lemma psm1 (st:Site i b v k r e w) (an:0≤a) (gn:0≤g)
  (cg:c=g-g%2∨(c=g-g%4∧g%2=0)) (wm:w=2*g+a-r) (wc:w≤2*r+i)
  (wp:5*w≤4*g+4*r-2*e+5*i+2) :
  0≤21*k+39*r-15*e-40*w+20*c+100*i-11*b-42*v+8*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e≤r:=by omega
 have ia:i≤1:=by omega
 have az:0≤a-a%2:=by omega
 have cut:g=0∨g=1∨g=2∨g=3∨g=4∨g=5∨g=6∨7≤g:=by omega
 rcases cut with rfl|rfl|rfl|rfl|rfl|rfl|rfl|large<;>first | omega | grind -ring
end
section
lemma psp0 (st:Site i b v k r e w) (an:0≤a) (gn:0≤g) (c4:c=g-g%8) (wi:w≤r+i) :
  0≤43*k+42*r-18*e-56*w+27*c+100*i-86*v+8*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e≤r:=by omega
 have ia:i≤1:=by omega
 have az:0≤a-a%2:=by omega
 have cn:0≤c:=by omega
 grind -ring
lemma psp1 (st:Site i b v k r e w) (an:0≤a) (gn:0≤g) (c4:c=g-g%8) (dv4:g%4=0)
  (ev:(k-r+w)%2=0) (wm:w=2*g+a-r) (wc:w≤2*r+i) (wp:5*w≤4*g+4*r-2*e+5*i+2) :
  0≤43*k+42*r-18*e-56*w+27*c+100*i-86*v+8*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ere:e≤r:=by omega
 have ia:i≤1:=by omega
 have ex0:0≤a-a%2:=by omega
 have ex1:0≤c:=by omega
 have ex2:g%8≤4:=by omega
 by_contra! bad
 by_cases bc0:(r-e)/2≤0
 ·have bc1:(g)/4≤0:=by omega
  by_cases bc2:e≤0<;>omega
 by_cases bc1:r≤2
 ·by_cases bc2:(g)/4≤0<;>omega
 by_cases bc2:(g)/8≤0
 ·by_cases bc3:(k-r+w)/2≤2
  ·have bc4:1≤(g)/4:=by omega
   by_cases bc5:i≤0
   ·have bc6:2≤(r-e)/2:=by omega
    have bc7:3≤k:=by omega
    by_cases bc8:v≤0<;>omega
   have bc6:k≤1:=by omega
   by_cases bc7:(k-r+w)/2≤1<;>omega
  by_cases bc4:w≤5
  ·have bc5:1≤v:=by omega
   have bc6:5≤k:=by omega
   have bc7:(k-r+w)/2≤3:=by omega
   by_cases bc8:(r-e)/2≤1<;>omega
  by_cases bc5:i≤0
  ·have bc6:2≤(r-e)/2:=by omega
   have bc7:2≤3*r-2*g-a:=by omega
   by_cases bc8:r≤4
   ·have bc9:1≤(a)/2:=by omega
    have bc10:(k-r+w)/2≤3:=by omega
    by_cases bc11:v≤0<;>omega
   have bc9:2≤(a)/2:=by omega
   have bc10:3≤3*r-2*g-a:=by omega
   have bc11:(r-e)/2≤2:=by omega
   have bc12:k≤5:=by omega
   by_cases bc13:v≤0<;>omega
  have bc6:1≤(a)/2:=by omega
  by_cases bc7:(r-e)/2≤1
  ·by_cases bc8:w≤6<;>omega
  have bc8:3≤k:=by omega
  by_cases bc9:(k-r+w)/2≤3<;>omega
 have bc3:4≤(r-e)/2:=by omega
 have bc4:9≤r:=by omega
 by_cases bc5:(g)/8≤1<;>omega
end
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
section
section
open B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem small_at (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (x:L) :
  let i:=squarePolarAllowance D x
  let b:=orderOneCredit D x
  let v:=alphaThreeCredit D x
  let k:=ord x (ext A.terminalK)
  let r₀:=2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))
  let e₀:=ord x (ext (A.terminalY B))
  let g:=ord x (ext (planeMap (A.secondG B)))
  let w:=g-ord x (ext R)
  let a:=ord x (ext (planeMap (D.gj 2)))
  let c:=terminalDerivativeCharge j J x
  (j≤1 → 0≤21*k+39*r₀-15*e₀-40*w+20*c+100*i-11*b-42*v+8*(a-a%2)) ∧
  (j=2 → (∃ f:EL,rho data=f^2) → 0≤43*k+42*r₀-18*e₀-56*w+27*c+100*i-86*v+8*(a-a%2)):=by
 obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨_,ai,av⟩:=atSite.site_values
 let n:=data.pointNumbers x m
 change TerminalPointRows kind n at pr
 have st:=arithmetic_site data input atSite pr
 have hoG:=terminal_power_order j J Jn x
 dsimp only at hoG
 rw[←gPow] at hoG
 let c:=terminalDerivativeCharge j J x
 let g:=n.secondNumerator
 let H:=((2^j:ℕ):ℤ)
 have dg:g%H=0:=hoG.2.1
 have cg:c=H*(g/H-g/H%2):=hoG.2.2.1
 dsimp only
 rw[ai,av]
 let i:=kind.lowAllowance
 let r:=2*n.terminalDenominator+n.finalSource
 let w:=n.secondNumerator-n.firstDirection
 have hr:=(wall1_basic pr).1
 have loss:n.shiftedLoss=2*w-r:=by
  have:=pr.loss
  have ph:=pr.phi_eq
  dsimp only[r,w]; clear * - hr this ph;omega
 have cases:w≤ r+i∨(w=2*n.secondNumerator+n.leading-r∧w≤2*r+i ∧
   5*w≤4*n.secondNumerator+4*r-2*n.finalSource+5*i+2):=by
  by_cases hw:w≤ r+i
  ·exact Or.inl hw
  right
  have gp:0< n.secondNumerator:=by
   by_contra! h
   have hh:=pr.second_numerator_nonneg
   have:=(wall1_caseA_bounds pr (by clear * - h hh;omega)).2.2.2.1
   dsimp only[r,w,i] at hw; clear * - this hw;omega
  have cl:n.crossPolynomial< n.secondNumerator:=by
   by_contra! h
   have aux:=(wall1_caseB_ge pr gp h).2.2
   have:=st.ii
   dsimp only[r,w,i] at hw; clear * - hw this aux;omega
  obtain ⟨gc,qc,rg,_,_⟩:=wall1_caseB_lt pr gp cl
  have sh:n.shiftedRoot=r-w:=by
   have:=pr.w_eq; have hh:=pr.phi_eq
   dsimp only[r,w]; clear * - this hh gc hr;omega
  have equ:w=2*n.secondNumerator+n.leading-r:=by
   have hp:=pr.polar_eq
   have hh:=pr.polar_triangle
   have hq:=pr.shift_triangle
   have hk : -i≤n.determinantRoot:=st.k
   dsimp only[i,w,r] at hw sh ⊢; clear * - hp hh hq hk hw sh;omega
  have qi:0 ≤ i∧i≤1:=by have:=st.ii; have hv:=st.vn; have hi:=st.iv; unfold i; omega
  have bound:w-i≤ n.effectivePole:=by
   have hp:=pr.shift_cap
   dsimp only[r,w,i] at hw loss qi ⊢; clear * - hp qc hw qi loss rg;omega
  have lim:w≤2*r+i:=by
   have:=pr.effective_pole_cap
   unfold r at *; clear * - this bound qc;omega
  refine ⟨equ,lim,?_⟩
  have pay:=pr.middle_plane
  have hcf:=pr.cross_formula
  have hD:=pr.D_eq
  have hsf:=pr.second_factor
  have hml:=pr.middle_lower
  have hcap:=pr.effective_pole_cap
  have h4pb:4*n.middlePayment i≤2*r-n.effectivePole+2:=by
   unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole
   dsimp only[i,r] at hml ⊢
   clear * - hcap hml qc;omega
  dsimp only[w,r,i] at pay h4pb bound ⊢
  clear * - pay hcf hD hsf h4pb bound gc;omega
 have an:=pr.leading_nonneg
 have gn:=pr.second_numerator_nonneg
 constructor
 ·intro hj
  have lg:c=g-g%2∨(c=g-g%4∧g%2=0):=by
   clear * - dg cg hj
   unfold H at cg dg
   interval_cases j<;>norm_num at cg dg<;>omega
  rcases cases with h|⟨wm,wc,wp⟩
  ·exact psm0 st an gn lg h
  ·exact psm1 st an gn lg wm wc wp
 ·intro hj sq
  obtain ⟨f,hf⟩:=sq
  subst j
  have lg:c=g-g%8:=by
   clear * - dg cg
   unfold H at cg dg
   norm_num at cg dg
   omega
  rcases cases with h|⟨wm,wc,wp⟩
  ·exact psp0 st an gn lg h
  have ord:=rho_order data x m pr
  have fn:f≠0:=by intro z;apply rho_ne data;rw[hf,z,zero_pow (by decide)]
  rw[hf,ord_pow x fn] at ord
  have hoD:=terminal_power_order 2 e en x
  dsimp only at hoD
  rw[←dPow] at hoD
  have dz:n.secondDenominator%4=0:=hoD.2.1
  change (↑(2:ℕ):ℤ)*B6407NativePlace.ord x f=n.secondDenominator+n.determinantRoot-r+w at ord
  have ev:(n.determinantRoot-r+w)%2=0:=by clear * - dz ord;omega
  exact psp1 st an gn lg dg ev wm wc wp
end
section
open B6430Wall1R B6430Wall1Hasse2 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
noncomputable def basicSites (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):Finset L :=
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=ext (planeMap (D.gj 2))
 (((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
  (terminalSupport y ∪ (alphaThreeSites D ∪ orderOneSites D))) ∪
  (terminalSupport lead ∪ ((D.gj 2).map (algebraMap K L)).roots.toFinset)
theorem account (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0) (sites:Finset L) (hs:basicSites A B ⊆ sites) :
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=ext (planeMap (D.gj 2))
 Account (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)
  (∑ x∈sites,squarePolarAllowance D x) (∑ x∈sites,orderOneCredit D x)
  (∑ x∈sites,alphaThreeCredit D x) (∑ x∈sites,ord x k) (∑ x∈sites,ord x d)
  (∑ x∈sites,ord x y) (∑ x∈sites,ord x rv) (∑ x∈sites,ord x g)
  (∑ x∈sites,ord x lead) (∑ x∈sites,ord x lead%2) (∑ x∈sites,terminalDerivativeCharge j J x):=by
 intro g rv k d y lead
 have us:(((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
  (terminalSupport y ∪ (alphaThreeSites D ∪ orderOneSites D))) ∪
  (terminalSupport lead ∪ ((D.gj 2).map (algebraMap K L)).roots.toFinset) ⊆ sites:=hs
 have sg:terminalSupport g ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sr:terminalSupport rv ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sk:terminalSupport k ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sd:terminalSupport d ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sy:terminalSupport y ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sv:alphaThreeSites D ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sb:orderOneSites D ⊆ sites:=by intro x hx; apply us; simp[hx]
 have av:=sum_allowance_le D sites
 obtain ⟨hg,hk,hy,hr,hd⟩:=wall1_global_degrees data input.bn input.qn input.q2 input.width
 change spatialDegree g=_ at hg
 change 2*spatialDegree k=_ at hk
 change spatialDegree y=_ at hy
 change spatialDegree rv=_ at hr
 change 2*spatialDegree d=_ at hd
 have osum:(∑ x∈sites,ord x lead%2)=((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ):=by
  have cover:((D.gj 2).map (algebraMap K L)).roots.toFinset ⊆ sites:=by
   intro x hx; apply us; simp[hx]
  have he:=reduced_leading_degree_eq_odd_sum (algebraMap K L) (D.gj 2) D.g2_ne_zero sites cover
  rw[he,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[lead]
  rw[extended_polynomial_order]
  omega
 have asum:(∑ x∈sites,ord x lead)=((D.gj 2).natDegree:ℤ):=by
  have cover:terminalSupport lead⊆sites:=by intro x hx; apply us; simp[hx]
  have nz:planeMap (D.gj 2)≠0:=fun he =>
   D.g2_ne_zero ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
  rw[terminal_sum_degree lead sites cover]
  dsimp only[lead]
  rw[spatialDegree_extend _ _ nz,spatialDegree_algebraMap]
 have ch:=second_ratio_even_root_cap_tight A B j J e Jn en df₂ gPow dPow sites
 have den:=denominator_coordinate (A:=A) (B:=B) (r:=r)
 have yo:=source_coordinate (A:=A) (B:=B) (r:=r)
 have uo:=u_coordinate (A:=A) (B:=B) (r:=r)
 rw[sum_three_credit D input.cap sites sv,sum_one_credit D sites sb,asum,osum,
  terminal_sum_degree k sites sk,terminal_sum_degree d sites sd,terminal_sum_degree y sites sy,
  terminal_sum_degree rv sites sr,terminal_sum_degree g sites sg,hg,hy,hr]
 constructor
 ·have av':=Int.cast_le (R:=ℚ).mpr av
  push_cast at av'
  simpa only [terminalCoordinates,Nat.cast_add,Int.cast_natCast,Int.cast_sum] using av'
 ·simp[terminalCoordinates]
 ·simp[terminalCoordinates]
 ·have hk':=congrArg (fun a:ℤ => (a:ℚ)) hk
  push_cast at hk'
  exact hk'
 ·have hd':=congrArg (fun a:ℤ => (a:ℚ)) hd
  push_cast at hd' ⊢
  linarith only[yo,uo,hd']
 ·push_cast;exact yo
 ·rfl
 ·unfold qDegree
  push_cast
  rw[den]
 ·rfl
 ·simp
 ·have hi:=Int.cast_le (R:=ℚ).mpr ch
  push_cast at hi ⊢
  linarith only[hi,den,yo]
end
section
theorem small_all (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0)
  (sm:j≤1∨(j=2∧∃ f:EL,rho data=f^2)):Bill (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
 let sites:=basicSites A B
 have ac:=account data input j J e Jn en gPow dPow df₂ sites (Finset.Subset.refl sites)
 have hp:=small_at data input j J e Jn en gPow dPow
 rcases sm with lo|⟨hj,sq⟩
 ·apply ac.sm
  have pay:=Finset.sum_le_sum (s:=sites) (fun x _ => (hp x).1 lo)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·apply ac.sp
  have pay:=Finset.sum_le_sum (s:=sites) (fun x _ => (hp x).2 hj sq)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
theorem log_sum (f:EL) (fn:f≠0) (df:rationalDerivative f≠0)
  (S:Finset L) (cover:terminalSupport (rationalDerivative f/f) ⊆ S) :
  (∑x∈S,ord x (rationalDerivative f/f))≤0:=by
 rw[terminal_sum_degree _ S cover]
 exact (terminal_log_degree fn df).trans (by decide)
theorem charge_at (j:ℕ) (jj:j=2∨j=3) (J:K[X]) (Jn:J≠0)
   (gPow:A.secondG B=J^(2^j)) (x:L) :
  let g:=ord x (ext (planeMap (A.secondG B)))
  terminalDerivativeCharge j J x=g-g%(2*((2:ℤ)^j)):=by
 intro g
 have hp:=terminal_power_order j J Jn x
 dsimp only at hp
 rw[←gPow] at hp
 have dg:g%((2^j:ℕ):ℤ)=0:=hp.2.1
 have hc:terminalDerivativeCharge j J x=((2^j:ℕ):ℤ)*(g/((2^j:ℕ):ℤ)-g/((2^j:ℕ):ℤ)%2):=hp.2.2.1
 clear * - dg hc jj
 rcases jj with rfl|rfl<;>norm_num at dg hc ⊢<;>omega
/-- At a site with the third-order credit, the leading order is exactly one. -/
private theorem threeLeading68 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) :
 alphaThreeCredit D x=1 → ord x (ext (planeMap (D.gj 2)))=1:=by
 obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 rw [atSite.site_values.2.2]
 intro hv
 have hk:kind=.three:=by
  clear * - hv
  cases kind <;>simp [TerminalSiteKind.threeCredit] at *
 exact pr.three_leading hk
section
set_option maxHeartbeats 4800000
local notation "jK" => algebraMap K L
private theorem frf2passCost72 {i b v k r e w g a z u n D y:ℤ}
 (mid:Middle69 i v k r e w g a) (node:0<g → i≤e)
 (lead:v=1 → a=1) (ft:Frame 2 0 i b v k r e w g a z u n D)
 (hp:HPass (2*g) u n y) (adj:2*g=0 → u%4=3 → -1≤y) :
 0≤100046552*k+32201976*r-21241352*e-68524472*w-8220468*g+222014352*i-53443328*b-160861289*v+7540572*(a-a%2)+18501196*(g-g%8)+10960624*y:=by
 have prev0:=frf2short70 ft
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 obtain ⟨hl,h0z,hu1,hs,hnu⟩:=hp
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y0:=h0z (by omega:2*g=0)
  have y3:=adj (by omega:2*g=0)
  by_contra! hbad
  have sap:0≤(a/2):=by clear * - an;omega
  have sbad:222014352*i-53443328*b-160861289*v+100046552*k+32201976*r-21241352*e-68524472*w-8220468*g+7540572*(2*(a/2))+18501196*(g-g%8)+10960624*y≤ -1:=by clear * - hbad;omega
  have scn:0≤(g-g%8):=by clear * - gd g0;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have shu0:4*((u-z)/4)+1≤u-z∨0≤y:=by clear * - y0 zd;omega
  have shu3:u-z≤4*((u-z)/4)+2∨-1≤y:=by clear * - y3 zd;omega
  have sr2:2*v≤r:=by clear * - ii iv z3 rn;omega
  have sre:e≤r:=by clear * - er rn eu en;omega
  have suhi:(u-z)-2*((u-z)/2)≤1:=by clear * - ii;omega
  have sulo:0≤(u-z)-2*((u-z)/2):=by clear * - ii;omega
  have sv1:u-z≤4*((u-z)/4)+3:=by clear * - ii;omega
  have swv:w≤r+i-2*v:=by clear * - wi ii iv z3;omega
  rcases lt_or_ge (((u-z)/2)) (1) with t0|t0
  ·rcases shu0 with t1|t1
   ·rcases lt_or_ge (((u-z)/4)) (0) with t2|t2
    ·rcases shu3 with t3|t3
     ·linarith only[ii,bi,eu,rn,ki,so,ord,scn,sbad,t3,sap,hl,g0,t2]
     ·linarith only[ii,bn,vn,eu,so,ord,scn,sbad,t3,sre,sap,sv1,g0,t2]
    ·rcases lt_or_ge (((r-e)/2)) (1) with t3|t3
     ·linarith only[bi,eu,sern,ord,swv,scn,sbad,t3,sap,hl,t1,g0,t2,wi]
     ·linarith only[ii,bn,vn,eu,sern,so,ord,suhi,scn,sbad,t3,sap,hl,g0,t0]
   ·rcases lt_or_ge (k) (1) with t2|t2
    ·linarith only[ii,bn,vn,so,scn,sbad,sre,sap,t1,g0,wi,t2]
    ·linarith only[ii,bi,eu,so,scn,sbad,sre,sap,t1,g0,wi,t2]
  ·linarith only[ii,bi,eu,so,ord,sulo,scn,sbad,sap,hl,g0,t0,wi,sr2]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·by_contra! hbad
  have saa:2*(a/2)≤a:=by clear * - ii;omega
  have saa1:a≤2*(a/2)+1:=by clear * - ii;omega
  have sap:0≤(a/2):=by clear * - an;omega
  have sbad:222014352*i-53443328*b-160861289*v+100046552*k+32201976*r-21241352*e-68524472*w-8220468*g+7540572*(2*(a/2))+18501196*(g-g%8)+10960624*y≤ -1:=by clear * - hbad;omega
  have sc2:g-4≤(g-g%8):=by clear * - gd;omega
  have sc3:g=4∨2*g≤3*(g-g%8):=by clear * - gd ge;omega
  have scn:0≤(g-g%8):=by clear * - gd ge;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sev:v≤e:=by clear * - ve ii iv en;omega
  have shs:8≤g∨u≤0∨u≤4*(u/4)∨4*(u/4)+2≤u∨0≤y:=by clear * - hs ge gd;omega
  have shu1:4*(u/4)+1≤u∨-1≤y:=by clear * - hu1;omega
  have srg:g+e≤r:=by clear * - gr gd er en eu;omega
  have sth1:v≤0∨a=1:=by clear * - lead ii iv;omega
  have sth2:i≤e:=by clear * - node ge;omega
  have suhi:u-2*(u/2)≤1:=by clear * - ii;omega
  have sulo:0≤u-2*(u/2):=by clear * - ii;omega
  have sv0:4*(u/4)≤u:=by clear * - ii;omega
  have sv1:u≤4*(u/4)+3:=by clear * - ii;omega
  rcases wf with t0|t0
  ·rcases lt_or_ge (k) (3) with t1|t1
   ·linarith only[ii,bn,vn,so,ge,scn,sbad,sap,hl,t1,t0,srg]
   ·linarith only[ii,bi,eu,so,scn,sc2,sbad,sap,hl,t1,t0,srg]
  ·rcases lt_or_ge ((u/4)) (3) with t1|t1
   ·rcases lt_or_ge ((u/2)) (5) with t2|t2
    ·rcases lt_or_ge (k) (5) with t3|t3
     ·rcases lt_or_ge ((a/2)) (2) with t4|t4
      ·rcases lt_or_ge (k-r) (0) with t5|t5
       ·rcases lt_or_ge ((u/4)) (2) with t6|t6
        ·rcases lt_or_ge (e) (1) with t7|t7
         ·rcases lt_or_ge ((a/2)) (1) with t8|t8
          ·rcases lt_or_ge (k) (3) with t9|t9
           ·linarith only[bn,vn,so,an,ge,scn,sbad,sap,hl,gr,t0,t9,t7]
           ·linarith only[ii,bi,so,sc2,saa1,sbad,sev,hl,gr,t0,t9,t7,t8]
          ·rcases lt_or_ge (((r-e)/2)) (3) with t9|t9
           ·rcases lt_or_ge ((u/4)) (1) with t10|t10
            ·linarith only[bn,vn,iv,sern,so,zn,ord,ge,saa,sv1,t0,t9,t10,t7,t8]
            ·rcases shs with t11|t11|t11|t11|t11
             ·linarith only[sern,gr,t11,t9,t7]
             ·linarith only[bn,vn,iv,sern,so,zn,ord,ge,saa,t0,t11,t9,t7,t8]
             ·linarith only[bn,vn,sern,so,zn,ord,ge,sc2,saa,sbad,hl,t0,t6,t11,t9,t7,t8]
             ·linarith only[bn,vn,sern,so,ord,zz,sth2,t11,t9,t10,t5,t7]
             ·linarith only[ii,bn,vn,sern,so,ge,sc2,sbad,t11,t9,t5,t7,t8]
           ·linarith only[ii,bn,vn,en,sern,so,sc2,saa1,sbad,t3,hl,t0,t9,t8]
         ·rcases shu1 with t8|t8
          ·rcases lt_or_ge ((u/4)) (1) with t9|t9
           ·rcases lt_or_ge (k) (3) with t10|t10
            ·linarith only[ii,bn,vn,so,ge,sc2,saa1,sbad,hl,t0,srg,t7,t10]
            ·linarith only[ii,bi,eu,so,zn,ord,ge,sc2,saa1,sbad,sv1,hl,t0,srg,t9,t10]
           ·linarith only[ii,bi,so,ord,ge,zz,sc2,saa1,sbad,hl,t0,srg,t4,t7,t8,t9]
          ·linarith only[ii,bi,vn,so,ge,sc2,saa1,sbad,t0,srg,t4,t7,t8]
        ·linarith only[en,ord,zz,saa1,t3,sv0,t0,t6,srg,t4]
       ·linarith only[ii,bi,en,ge,sc2,saa1,sbad,sev,hl,t0,t5,srg,t4]
      ·rcases ml with t5|t5|t5
       ·linarith only[ii,bi,vn,eu,so,ge,sc2,saa,sbad,hl,t0,t4,t5]
       ·linarith only[ii,bi,vn,eu,so,ge,sc2,saa,sbad,hl,t0,t4,t5]
       ·rcases lt_or_ge (k) (4) with t6|t6
        ·linarith only[bn,vn,en,so,ge,sc2,saa,sbad,hl,t0,srg,t4,t6]
        ·rcases sc3 with t7|t7
         ·rcases sth1 with t8|t8
          ·linarith only[ii,bi,eu,so,sc2,saa1,sbad,hl,t0,t8,t7,t5,t6]
          ·linarith only[saa,t4,t8]
         ·linarith only[ii,bi,vn,eu,so,saa,sbad,hl,t0,t4,t7,t5,t6]
     ·rcases ml with t4|t4|t4
      ·linarith only[ii,bi,vn,en,so,scn,saa1,sbad,t3,hl,t0,srg,t4]
      ·linarith only[ii,bi,iv,en,so,sc2,saa1,sbad,t3,hl,t0,srg,t4]
      ·rcases sc3 with t5|t5
       ·linarith only[ii,bi,so,sc2,saa1,sbad,t3,sev,hl,t0,srg,t5,t4]
       ·linarith only[ii,bi,eu,so,zn,ord,suhi,ge,saa1,sbad,t3,hl,t0,srg,t5,t2]
    ·rcases ml with t3|t3|t3
     ·linarith only[ii,bi,vn,en,so,ord,sulo,zz,scn,saa1,sbad,t3,hl,t0,srg,t2]
     ·linarith only[ii,bi,vn,so,ord,sulo,zz,sc2,saa1,sbad,t3,sev,hl,t0,srg,t2]
     ·linarith only[ii,bi,vn,so,ord,sulo,zz,sc2,saa1,sbad,t3,sev,hl,t0,srg,t2]
   ·rcases ml with t2|t2|t2
    ·linarith only[ii,bi,iv,eu,so,ord,zz,sc2,saa1,sbad,sv0,hl,t0,t1,srg,t2]
    ·linarith only[ii,bi,vn,en,so,ord,zz,sc2,saa1,sbad,sv0,hl,t0,t1,srg,t2]
    ·linarith only[ii,bi,vn,so,ord,zz,sc2,saa1,sbad,sev,sv0,hl,t0,t1,srg,t2]
 ·have ny0a:=hnu un np
  have ny0a:=hnu un np
  by_contra! hbad
  have sap:0≤(a/2):=by clear * - an;omega
  have sbad:222014352*i-53443328*b-160861289*v+100046552*k+32201976*r-21241352*e-68524472*w-8220468*g+7540572*(2*(a/2))+18501196*(g-g%8)+10960624*y≤ -1:=by clear * - hbad;omega
  have sc2:g-4≤(g-g%8):=by clear * - gd;omega
  have scn:0≤(g-g%8):=by clear * - gd ge;omega
  have shn:n-2≤y:=by clear * - ny0a;omega
  have shn4:n≤3∨3≤y:=by clear * - ny0a;omega
  have skv:e+2*v-i≤k:=by clear * - ii iv bn so kn er rn en eu vr ve;omega
  have snv:a+2*g-w-r≤n∨2*g-r-i≤2*n:=by clear * - nv0;omega
  rcases snv with t0|t0
  ·linarith only[ii,bn,vn,eu,rn,so,an,zn,ord,ge,scn,sbad,sap,t0,un,shn]
  ·rcases shn4 with t1|t1
   ·linarith only[ii,bi,vn,so,zn,ord,ge,scn,sbad,sap,t0,skv,t1,un,shn]
   ·linarith only[ii,bi,vn,en,so,zn,ord,scn,sc2,sbad,sap,skv,t1,un]
 ·by_contra! hbad
  have saa:2*(a/2)≤a:=by clear * - ii;omega
  have saa1:a≤2*(a/2)+1:=by clear * - ii;omega
  have sap:0≤(a/2):=by clear * - an;omega
  have sbad:222014352*i-53443328*b-160861289*v+100046552*k+32201976*r-21241352*e-68524472*w-8220468*g+7540572*(2*(a/2))+18501196*(g-g%8)+10960624*y≤ -1:=by clear * - hbad;omega
  have sc0:(g-g%8)=8*(g/8):=by clear * - ii;omega
  have sc2:g-4≤(g-g%8):=by clear * - gd;omega
  have scn:0≤(g-g%8):=by clear * - gd ge;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sg2:g≤8∨12≤g:=by clear * - gd;omega
  have shs:8≤g∨u≤0∨u≤4*(u/4)∨4*(u/4)+2≤u∨0≤y:=by clear * - hs ge gd;omega
  have shu1:4*(u/4)+1≤u∨-1≤y:=by clear * - hu1;omega
  have sth2:i≤e:=by clear * - node ge;omega
  have sv0:4*(u/4)≤u:=by clear * - ii;omega
  have sv1:u≤4*(u/4)+3:=by clear * - ii;omega
  rcases lt_or_ge (r) (3) with t0|t0
  ·linarith only[vn,iv,an,ge,wm,wv,t0]
  ·rcases lt_or_ge ((g/8)) (1) with t1|t1
   ·rcases lt_or_ge ((u/4)) (1) with t2|t2
    ·rcases lt_or_ge (((r-e)/2)) (2) with t3|t3
     ·linarith only[bn,vn,eu,sern,t3,so,an,zn,ord,ge,wm,scn,sbad,sap,sv1,hl,t2]
     ·rcases lt_or_ge (k) (3) with t4|t4
      ·linarith only[ii,bn,vn,en,sern,t3,so,ge,sc2,sbad,sap,hl,t4]
      ·linarith only[ii,bi,eu,sern,t3,so,zn,ord,ge,sc2,sbad,sap,sv1,hl,t4,t2]
    ·rcases lt_or_ge ((u/4)) (2) with t3|t3
     ·rcases lt_or_ge (k) (3) with t4|t4
      ·rcases lt_or_ge (i) (1) with t5|t5
       ·linarith only[bn,vn,so,ord,zz,t0,t4,sv0,t2,t5]
       ·rcases lt_or_ge (2*r-w) (0) with t6|t6
        ·linarith only[vn,iv,wp,t0,sc0,sc2,t6,sth2,t1]
        ·rcases shs with t7|t7|t7|t7|t7
         ·linarith only[sc0,sc2,t7,t1]
         ·linarith only[bn,vn,eu,so,an,zn,ord,ge,wm,scn,sbad,sap,hl,t7,t5]
         ·rcases lt_or_ge (k-r) (-1) with t8|t8
          ·linarith only[bn,vn,eu,so,ord,zz,wm,sc0,sc2,saa1,sbad,sv0,hl,t1,t2,t5,t8]
          ·linarith only[bi,iv,eu,zn,ord,ge,t0,sc2,sbad,sap,hl,t3,t7,t5,t8]
         ·linarith only[vn,iv,ord,zz,wp,t0,sc0,sc2,t4,sth2,t7,t1,t2]
         ·linarith only[vn,eu,so,wm,t0,sc0,sc2,saa1,sbad,t4,t6,t7,t1,t5]
      ·rcases lt_or_ge (v) (1) with t5|t5
       ·rcases lt_or_ge (((r-e)/2)) (2) with t6|t6
        ·rcases lt_or_ge (2*r-w) (1) with t7|t7
         ·rcases lt_or_ge (i) (1) with t8|t8
          ·linarith only[sern,t8,wp,t0,sc0,sc2,t7,t1,t6]
          ·linarith only[bi,eu,sern,t8,wm,wp,sc0,sc2,saa1,sbad,t4,t5,hl,t1,t6]
         ·rcases shs with t8|t8|t8|t8|t8
          ·linarith only[sc0,sc2,t8,t1]
          ·linarith only[eu,sern,an,zn,ord,ge,wm,t4,t8,t6]
          ·linarith only[eu,sern,an,zn,ord,ge,wm,t4,t3,t8,t6]
          ·linarith only[ii,bi,eu,sern,ord,ge,zz,sc2,sbad,t5,sap,hl,t8,t2,t6,t7]
          ·linarith only[ii,bi,eu,sern,ge,sc2,sbad,t4,t5,sap,t8,t6,t7]
        ·rcases lt_or_ge (k) (4) with t7|t7
         ·rcases lt_or_ge ((a/2)) (1) with t8|t8
          ·linarith only[ii,bi,en,sern,wm,sc0,sc2,saa1,sbad,t4,t5,hl,t1,t6,t8]
          ·rcases shs with t9|t9|t9|t9|t9
           ·linarith only[sc0,sc2,t1,t9]
           ·linarith only[ii,bi,vn,eu,so,zn,ord,wm,scn,saa,sbad,t4,hl,t9,t8]
           ·rcases shu1 with t10|t10
            ·linarith only[t10,t9]
            ·linarith only[ii,bi,eu,so,zn,ord,scn,sc2,sbad,t4,t5,t3,t10,t9,t8]
           ·rcases lt_or_ge (i) (1) with t10|t10
            ·linarith only[en,sern,ord,zz,wp,sc0,sc2,t1,t2,t6,t7,t10,t9]
            ·linarith only[bn,vn,en,sern,so,wm,sc0,sc2,saa1,sbad,hl,t1,t6,t7,t10]
           ·linarith only[ii,bn,vn,en,sern,so,ge,sc2,sbad,t9,t6,t7,t8]
         ·linarith only[ii,bi,eu,so,wm,wp,sc0,sc2,saa1,sbad,t5,hl,t1,t7]
       ·linarith only[ii,bi,eu,so,wv,wp,scn,sc2,sbad,t5,sap,hl]
     ·linarith only[ii,bi,iv,en,ord,zz,wm,wv,wp,sc0,sc2,saa1,sbad,sv0,hl,t3,t1]
   ·rcases lt_or_ge (((r-e)/2)) (4) with t2|t2
    ·rcases sg2 with t3|t3
     ·linarith only[ii,bi,vn,eu,sern,so,t3,wv,sc0,sbad,sap,hl,t2,t1]
     ·linarith only[vn,iv,eu,sern,an,t3,wm,wv,t2]
    ·rcases lt_or_ge ((g/8)) (2) with t3|t3
     ·rcases lt_or_ge (k) (9) with t4|t4
      ·rcases lt_or_ge ((u/4)) (4) with t5|t5
       ·linarith only[ii,bn,vn,sern,so,zn,ord,sc0,sc2,sbad,sap,sv1,hl,t2,t5,t4,t1]
       ·rcases shu1 with t6|t6
        ·linarith only[bn,vn,sern,so,ord,zz,wv,sc0,sc2,sbad,sap,hl,t2,t5,t4,t1,t6]
        ·linarith only[ii,bn,vn,en,sern,so,sc0,sc2,sbad,sap,t2,t4,t1,t6]
      ·linarith only[ii,bi,sern,so,wm,wv,wp,sc0,sc2,saa1,sbad,t3,hl,t2,t4]
     ·linarith only[ii,bi,vn,eu,so,wv,wp,sc0,sc2,sbad,t3,sap,hl]

private theorem frf2flatCost72 {i b v k r e w g a z u n D:ℤ}
 (mid:Middle69 i v k r e w g a) (node:0<g → i≤e)
 (lead:v=1 → a=1) (ft:Frame 2 0 i b v k r e w g a z u n D)
 (hf:u=0 → 0<n → 2*z=0 → 2*g=8 → 4≤2*D ∧ (4≤n → 12≤2*D))
 (flat:g=4 → z=0 → 0<u → u%4≤1) :
 0≤29002200*k+7250550*r-2416850*e-14501100*w-7250550*g+43503300*i-44135241*v+4833700*D+2416850*(a-a%2)+3625275*(g-g%8):=by
 have prev0:=frf2short70 ft
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·by_contra! hbad
  have sap:0≤(a/2):=by clear * - an;omega
  have sbad:43503300*i-44135241*v+29002200*k+7250550*r-2416850*e-14501100*w-7250550*g+4833700*D+2416850*(2*(a/2))+3625275*(g-g%8)≤ -1:=by clear * - hbad;omega
  have scn:0≤(g-g%8):=by clear * - gd g0;omega
  have skv:2*v-i≤k:=by clear * - ii iv ki bn so z3;omega
  have sre:e≤r:=by clear * - er rn eu en;omega
  rcases zl with t0|t0
  ·linarith only[bn,vn,rn,so,scn,sbad,sre,sap,g0,t0,wi]
  ·linarith only[bn,ki,so,scn,sbad,sre,sap,g0,t0,skv]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·by_contra! hbad
  have sap:0≤(a/2):=by clear * - an;omega
  have sbad:43503300*i-44135241*v+29002200*k+7250550*r-2416850*e-14501100*w-7250550*g+4833700*D+2416850*(2*(a/2))+3625275*(g-g%8)≤ -1:=by clear * - hbad;omega
  have scn:0≤(g-g%8):=by clear * - gd ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sold:8*k+2*r-4*w-2*g+16*i-4*b-16*v+2*D+2*(a/2)+(g-g%8)≥0:=by clear * - prev0;omega
  have srg:g+e≤r:=by clear * - gr gd er en eu;omega
  have sth2:i≤e:=by clear * - node ge;omega
  rcases lt_or_ge (i) (1) with t0|t0
  ·linarith only[bn,vn,so,scn,sbad,sold,t0,srg]
  ·linarith only[bn,vn,so,sdp,scn,sbad,sap,sth2,t0,srg]
 ·by_contra! hbad
  have sap:0≤(a/2):=by clear * - an;omega
  have sbad:43503300*i-44135241*v+29002200*k+7250550*r-2416850*e-14501100*w-7250550*g+4833700*D+2416850*(2*(a/2))+3625275*(g-g%8)≤ -1:=by clear * - hbad;omega
  have sc2:g-4≤(g-g%8):=by clear * - gd;omega
  have sc3:g=4∨g≤2*(g-g%8):=by clear * - gd ge;omega
  have scn:0≤(g-g%8):=by clear * - gd ge;omega
  have sdpos:0≤D:=by clear * - lo un;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sev:v≤e:=by clear * - ve ii iv en;omega
  have shf:8≤g∨2≤D:=by clear * - hf zz un np ge gd;omega
  have shf2:8≤g∨n≤3∨6≤D:=by clear * - hf zz un np ge gd;omega
  have skv:e+2*v-i≤k:=by clear * - ii iv bn so kn er rn en eu vr ve;omega
  have smc:g=4∨2*g≤3*(g-g%8):=by clear * - ge gd;omega
  have snv:a+2*g-w-r≤n∨2*g-r-i≤2*n:=by clear * - nv0;omega
  have sre:e≤r:=by clear * - er rn eu en;omega
  have sth2:i≤e:=by clear * - node ge;omega
  rcases snv with t0|t0
  ·rcases shf2 with t1|t1|t1
   ·rcases smc with t2|t2
    ·linarith only[t1,t2]
    ·linarith only[bn,vn,so,zn,ord,sbad,sap,sth2,skv,lg,t2,un]
   ·rcases shf with t2|t2
    ·linarith only[bn,vn,iv,eu,so,an,zn,ord,sc2,sbad,sap,sdpos,t0,t1,t2,un]
    ·rcases lt_or_ge (i) (1) with t3|t3
     ·linarith only[bn,vn,eu,so,an,zn,ord,ge,sc2,sbad,t3,sap,t0,t1,t2,un]
     ·rcases sc3 with t4|t4
      ·linarith only[bn,vn,so,zn,ord,sc2,sbad,t3,sap,sth2,skv,t2,un,t4]
      ·linarith only[bn,vn,so,an,zn,ord,sbad,t3,sap,sth2,t0,skv,t1,t2,un,t4]
   ·rcases smc with t2|t2
    ·linarith only[ii,bn,vn,so,zn,ord,scn,sbad,sap,sth2,skv,t1,t2,un]
    ·linarith only[bn,vn,so,zn,ord,sbad,sap,sth2,skv,lg,t2,un]
  ·rcases shf2 with t1|t1|t1
   ·rcases smc with t2|t2
    ·linarith only[t1,t2]
    ·linarith only[bn,vn,so,zn,ord,sbad,sap,sth2,skv,lg,t2,un]
   ·rcases lt_or_ge (r) (2) with t2|t2
    ·linarith only[vn,zn,ord,ge,scn,sbad,sap,sth2,t0,skv,t1,lg,t2,un]
    ·rcases shf with t3|t3
     ·linarith only[bn,vn,iv,eu,so,scn,sbad,t3,sap,sdpos,t0,t1]
     ·rcases lt_or_ge (((r-e)/2)) (1) with t4|t4
      ·linarith only[eu,sern,t2,t4]
      ·rcases lt_or_ge (w) (2) with t5|t5
       ·linarith only[ii,bn,sern,so,ord,zz,scn,sbad,t3,sev,sap,t0,t1,un,t5,t4]
       ·rcases sc3 with t6|t6
        ·rcases lt_or_ge (i) (1) with t7|t7
         ·linarith only[bn,vn,sern,so,zn,ord,sc2,sbad,t3,sap,un,t5,t4,t6,t7]
         ·linarith only[bn,vn,sern,so,sc2,sbad,t3,sap,sth2,t4,t6,t7]
        ·linarith only[bn,vn,iv,sern,so,sbad,t3,sap,sth2,t0,t1,t4,t6]
   ·rcases smc with t2|t2
    ·linarith only[bn,vn,rn,so,scn,sbad,sre,sap,t1,t2]
    ·linarith only[bn,vn,so,zn,ord,sbad,sap,sth2,skv,lg,t2,un]
 ·by_contra! hbad
  have saa1:a≤2*(a/2)+1:=by clear * - ii;omega
  have sap:0≤(a/2):=by clear * - an;omega
  have sbad:43503300*i-44135241*v+29002200*k+7250550*r-2416850*e-14501100*w-7250550*g+4833700*D+2416850*(2*(a/2))+3625275*(g-g%8)≤ -1:=by clear * - hbad;omega
  have sc0:(g-g%8)=8*(g/8):=by clear * - ii;omega
  have sc2:g-4≤(g-g%8):=by clear * - gd;omega
  have sc3:g=4∨2*g≤3*(g-g%8):=by clear * - gd ge;omega
  have scn:0≤(g-g%8):=by clear * - gd ge;omega
  have sdp:-1≤D:=by clear * - lo;omega
  have sern:r-e=2*((r-e)/2):=by clear * - er;omega
  have sflat:8≤g∨u≤0∨u≤4*(u/4)+1:=by clear * - flat gd ge zz;omega
  have sg2:g≤8∨12≤g:=by clear * - gd;omega
  have sold:8*k+2*r-4*w-2*g+16*i-4*b-16*v+2*D+2*(a/2)+(g-g%8)≥0:=by clear * - prev0;omega
  have sth2:i≤e:=by clear * - node ge;omega
  have sv0:4*(u/4)≤u:=by clear * - ii;omega
  have sva:v≤0∨a=1:=by clear * - va ii iv;omega
  rcases lt_or_ge (r) (3) with t0|t0
  ·linarith only[vn,iv,an,ge,wm,wv,t0]
  ·rcases sc3 with t1|t1
   ·rcases sflat with t2|t2|t2
    ·linarith only[t1,t2]
    ·rcases lt_or_ge (r) (5) with t3|t3
     ·linarith only[bn,vn,iv,so,an,zn,ord,ge,wm,t3,t2]
     ·linarith only[bn,vn,eu,so,sdp,sc2,sbad,t3,sap,t1]
    ·rcases lt_or_ge ((u/4)) (1) with t3|t3
     ·rcases lt_or_ge (((r-e)/2)) (2) with t4|t4
      ·linarith only[bn,vn,iv,eu,sern,so,an,zn,ord,ge,wm,t3,t2,t4]
      ·rcases lt_or_ge (i) (1) with t5|t5
       ·linarith only[bn,vn,sern,so,sc2,sbad,sold,t1,t5,t4]
       ·linarith only[bn,vn,sern,so,sdp,sc2,sbad,sap,sth2,t1,t5,t4]
     ·rcases lt_or_ge (k) (2) with t4|t4
      ·linarith only[bn,vn,iv,so,ord,zz,t3,sv0,t0,t4]
      ·rcases lt_or_ge ((u/4)) (2) with t5|t5
       ·rcases lt_or_ge (i) (1) with t6|t6
        ·rcases lt_or_ge (k) (3) with t7|t7
         ·linarith only[bn,vn,so,an,ord,ge,zz,wm,t3,sv0,t7,t6]
         ·rcases lt_or_ge (((r-e)/2)) (2) with t8|t8
          ·rcases sva with t9|t9
           ·linarith only[ii,bn,eu,sern,zn,ord,scn,sbad,sold,t1,t2,t7,t5,t9,t8]
           ·linarith only[eu,sern,zn,ord,ge,wm,t2,t7,t5,t9,t8]
          ·linarith only[bn,vn,sern,so,scn,sbad,sold,t1,t6,t8]
        ·rcases lt_or_ge (((r-e)/2)) (2) with t7|t7
         ·linarith only[iv,eu,sern,zn,ord,sdp,wm,scn,saa1,sbad,t1,t2,t7,t5,t4,t6]
         ·linarith only[bn,vn,en,sern,so,sdp,wm,scn,saa1,sbad,t1,t7,t4,t6]
       ·linarith only[ii,bn,vn,eu,so,ord,sdp,zz,wm,wv,scn,saa1,sbad,sv0,t1,t5]
   ·rcases lt_or_ge ((g/8)) (1) with t2|t2
    ·linarith only[ge,sc0,t1,t2]
    ·rcases lt_or_ge (((r-e)/2)) (4) with t3|t3
     ·rcases sg2 with t4|t4
      ·linarith only[bn,vn,iv,eu,so,an,sdp,wm,wv,sc0,sbad,sap,t2,t4]
      ·linarith only[vn,iv,eu,sern,an,wm,wv,t3,t4]
     ·rcases lt_or_ge ((g/8)) (2) with t4|t4
      ·rcases lt_or_ge (i) (1) with t5|t5
       ·linarith only[bn,vn,sern,so,sc0,sc2,sbad,t3,sold,t5,t4]
       ·linarith only[bn,vn,sern,so,sdp,sc0,sc2,sbad,t3,sap,sth2,t5,t4]
      ·linarith only[bn,vn,iv,eu,so,an,sdp,wm,wv,sc0,sc2,sbad,sap,t4]

theorem sum_f2 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^2)) (dPow:B.den=e^(2^2))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0)):Bill (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
 let m:=hasseR (J.map jK) (e.map jK) (ratModel f).num (ratModel f).denom
 let S:=(basicSites A B ∪ terminalSupport (rationalDerivative f/f)) ∪ (terminalSupport m ∪ terminalSupport f)
 have ac:=account data input 2 J e Jn en gPow dPow df₂ S (Finset.subset_union_left.trans Finset.subset_union_left)
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=log_sum f fn df S (Finset.subset_union_right.trans Finset.subset_union_left)
 have hp:=at_frame data input 2 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));terminalDerivativeCharge 2 J x=g-g%8:=charge_at 2 (by decide) J Jn gPow x
 have num:2^2*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have cuts:=B6444Jet.joint4Pair69 A B J e Jn en gPow dPow num S
 simp only[B6444Jet.CutPair69] at cuts
 rcases cuts with ⟨ht,e0|⟨e0,e1,e2⟩|⟨e0,jj⟩|⟨e0,jj⟩⟩
 ·have pt (x:L):=frf2wide70Cost72 (hp x)
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe0:=Int.cast_le (R:=ℚ).mpr e0
  push_cast at qht qe0
  simp only[source_coordinate (A:=A) (B:=B) (r:=r),denominator_coordinate (A:=A) (B:=B) (r:=r)] at qht qe0
  apply ac.f2wide70 dn qht qe0
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe2:=Int.cast_le (R:=ℚ).mpr e2
  push_cast at qht qe2
  simp only[source_coordinate (A:=A) (B:=B) (r:=r),denominator_coordinate (A:=A) (B:=B) (r:=r)] at qht qe2
  have hw:=flex_frame false data input 2 0 (by decide) (by decide) (by simp) J e Jn en gPow dPow f df hf
  have th (x:L):=(thin_at69 data input x (hw x)).node
  have gm (x:L):ord x (ext (planeMap (A.secondG B))) =4*((J.map jK).rootMultiplicity x:ℤ):=by
   rw[gPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne Jn)),extended_polynomial_order];rfl
  have em (x:L):ord x (ext (planeMap B.den)) =4*((e.map jK).rootMultiplicity x:ℤ):=by
   rw[dPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne en)),extended_polynomial_order];rfl
  have aux (x:L):=hpass x (J.map jK) (e.map jK)
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en) f fn df
    (2*ord x (ext (planeMap (A.secondG B)))) (2*ord x (ext (planeMap B.den)))
    (by have h:=gm x;clear * - h;omega) (by have h:=em x;clear * - h;omega)
  by_cases mz:m=0
  ·have flat (x:L) (gg:ord x (ext (planeMap (A.secondG B)))=4)
     (gz:ord x (ext (planeMap B.den))=0) (pos:0<ord x f) : ord x f%4≤1:=by
    obtain ⟨pn,qn,cop,ofr,_⟩:=ratModel_root_relations f fn
    have gj:(J.map jK).rootMultiplicity x=1:=by have h:=gm x;clear * - h gg;omega
    have ge:(e.map jK).rootMultiplicity x=0:=by have h:=em x;clear * - h gz;omega
    rw[ofr] at pos ⊢
    by_contra! h
    exact B6430Wall1Hasse2.hasse_R_ne_zero_simple_J_mod23 x
     ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
     ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en)
     pn qn cop gj ge pos (by clear * - h;omega) mz
   have pt (x:L):=frf2flatCost72 (middle_at69 data input x (hp x)) (th x) (threeLeading68 data input x) (hp x) ((aux x).2 mz) (flat x)
   apply ac.f2flat72 dn qht qe2
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
   exact pay
  have cp:=native_hasseR_global_divisor_cap A B 2 J e Jn gPow dPow f fn mz S
   (Finset.subset_union_left.trans Finset.subset_union_right)
   (Finset.subset_union_right.trans Finset.subset_union_right)
  have ym:(16:ℚ)*((∑x∈S,ord x m-∑x∈S,|ord x f|:ℤ):ℚ) ≤
     4*(terminalCoordinates A B r 18-terminalCoordinates A B r 19)+yDegree (terminalCoordinates A B r):=by
   have h:=Int.cast_le (R:=ℚ).mpr cp
   rw[Finset.sum_sub_distrib] at h
   push_cast at h ⊢
   rw[denominator_coordinate (A:=A) (B:=B) (r:=r),source_coordinate (A:=A) (B:=B) (r:=r)] at h
   unfold m
   linarith only[h]
  have extra (x:L) (gz:2*ord x (ext (planeMap (A.secondG B)))=0) (hu:ord x f%4=3) :
      -1≤ord x m-|ord x f|:=by
   obtain ⟨pn,qn,cop,ofr,_⟩:=ratModel_root_relations f fn
   have gj:(J.map jK).rootMultiplicity x=0:=by have :=gm x;clear * - this gz;omega
   rw[ofr] at hu ⊢
   exact B6430Wall1Hasse2.hasse_h_mod_three70 x
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn) pn qn cop mz gj hu
  have pt (x:L):=frf2passCost72 (middle_at69 data input x (hp x)) (th x) (threeLeading68 data input x) (hp x) ((aux x).1 mz) (extra x)
  apply ac.f2short70 ym qht qe2
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=frf2guard70 (hp x)
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe0:=Int.cast_le (R:=ℚ).mpr e0
  have qjj:=Int.cast_le (R:=ℚ).mpr jj
  push_cast at qht qe0 qjj
  simp only[source_coordinate (A:=A) (B:=B) (r:=r),denominator_coordinate (A:=A) (B:=B) (r:=r)] at qht qe0 qjj
  apply ac.f2guard70 dn qht qe0 qjj
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=frf2final70Cost72 (hp x)
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe0:=Int.cast_le (R:=ℚ).mpr e0
  have qjj:=Int.cast_le (R:=ℚ).mpr jj
  push_cast at qht qe0 qjj
  simp only[source_coordinate (A:=A) (B:=B) (r:=r),denominator_coordinate (A:=A) (B:=B) (r:=r)] at qht qe0 qjj
  apply ac.f2final70 dn qht qe0 qjj
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
end
set_option maxHeartbeats 8500000 in
private theorem f3Cost72 {i b v k r e w g a z u n D:ℤ}
 (ft:Frame 3 0 i b v k r e w g a z u n D) :
 0≤576*k+1324*r-544*e-564*w-576*g+2432*i-2299*v+576*D+92*(g-g%16):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 have re:e≤r:=by omega
 have dp:-1≤D:=by omega
 have charge:0≤g-g%16:=by
  rcases cs with h|h <;> omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have low: -w≤k+i:=by
   by_cases hw:w<0
   ·have:=zero hw
    omega
   omega
  by_cases hv:v=1
  ·obtain ⟨_,_,_⟩:=z3 hv
   omega
  rcases zl with h|h <;> omega
 have bg:8≤g:=by omega
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have extra:g+e≤r:=by omega
  by_cases hv:v=1
  ·have:=ve hv
   omega
  omega
 ·by_cases hv:v=1
  ·have hr:=vr hv
   have ee:=ve hv
   have bound:3≤r:=by omega
   omega
  omega
 obtain ⟨t,gt⟩:=gd
 have disc:g-8≤g-g%16:=by omega
 clear * - ii bn vn iv en eu er rn so an gt bg zz ord lo dp disc wm wv wp va ve
 by_cases big:64≤g
 ·omega
 have tv:t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7:=by omega
 rcases tv with h|h|h|h|h|h|h
 ·have gg:g=8:=by omega
  rw[gg]
  norm_num
  by_cases hv:v=1
  ·have ea:=ve hv
   have av:=va hv
   by_cases r7:r=7
   ·by_cases k7:k=7 <;> omega
   omega
  have v0:v=0:=by omega
  by_cases i1:i=1
  ·by_cases r5:r=5
   ·by_cases k4:k=4 <;> omega
   omega
  by_cases r6:r=6 <;> omega
 ·have gg:g=16:=by omega
  rw[gg]
  norm_num
  by_cases r11:r=11 <;> by_cases i0:i=0 <;> by_cases wn:w=21 <;> omega
 ·have gg:g=24:=by omega
  rw[gg]
  norm_num
  by_cases r16:r=16
  ·by_cases k16:k=16 <;> omega
  by_cases r17:r=17 <;> omega
 ·have gg:g=32:=by omega
  rw[gg]
  norm_num
  by_cases r22:r=22 <;> by_cases i0:i=0 <;> omega
 ·have gg:g=40:=by omega
  rw[gg]
  norm_num
  by_cases r27:r=27 <;> by_cases i0:i=0 <;> by_cases wn:w=53 <;> omega
 ·have gg:g=48:=by omega
  rw[gg]
  norm_num
  omega
 ·have gg:g=56:=by omega
  rw[gg]
  norm_num
  by_cases r38:r=38 <;> omega

theorem sum_f3 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0)):Bill (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
 let S:=basicSites A B ∪ terminalSupport (rationalDerivative f/f)
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S Finset.subset_union_left
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=log_sum f fn df S Finset.subset_union_right
 have hp:=at_frame data input 3 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have pt (x:L):=f3Cost72 (hp x)
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));terminalDerivativeCharge 3 J x=g-g%16:=charge_at 3 (by decide) J Jn gPow x
 apply ac.f3 dn
 have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
 simp only[←eq] at pay
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
 exact pay
private theorem moved_account69 {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:64*d≤ -64) (high:yDegree x=1024) (fee:(jm:ℚ)≤1)
  (pay:169*(db:ℤ)+106*dp≤53*k+53*(2*t+y)-106*y-10*(g-w)-53*g+63*i-212*v+53*(64*d)+142*jm)
  {cash:ℕ} {spent:ℤ} (le:spent≤(cash:ℤ))
  (better:83*(db:ℤ)+52*dp≤26*k+26*(2*t+y)-52*y-5*(g-w)-26*g+31*i-104*v+26*(64*d)+160*jm+spent):
  LLNarrow70 x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 refine ⟨high,?_,?_⟩ <;> (have dnQ:=Int.cast_le (R:=ℚ).mpr dn;push_cast at dnQ)
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  push_cast at h
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dnQ,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr better
  have l:=Int.cast_le (R:=ℚ).mpr le
  push_cast at h l
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dnQ,fee,l]

private theorem moving_degree69 {v:K[X]} (vn:v≠0) (S:Finset L)
  (hv:terminalSupport (ext (planeMap v))⊆S) :
   (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[terminal_sum_degree _ S hv,spatialDegree_extend _ _ nz,spatialDegree_algebraMap]

theorem moving_ll69 (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0) (hj:9≤j)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^((2:ℕ)^6))
  (gap:yDegree (terminalCoordinates A B r)=1024) : Bypass69 A B r:=by
 intro cut pole T₀ tn cn pn moved
 left
 let S:=((basicSites A B ∪ terminalSupport (ext (planeMap cut))) ∪
          terminalSupport (ext (planeMap pole))) ∪ terminalSupport (rationalDerivative f/f)
 have ac:=account data input j J e Jn en gPow dPow df₂ S (by
  exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have mass:((B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S:ℤ):ℚ)≤1:=by
  rcases cut9_69 (B:=B) input j hj J e Jn en gPow dPow S with ⟨_,hm⟩|⟨low,_⟩|up
  ·exact hm
  ·linarith only[gap,low]
  ·linarith only[gap,up]
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by decide)])
 have dn:(∑ x∈S,ord x (rationalDerivative f/f))≤ -1:=by
  rw[terminal_sum_degree _ S Finset.subset_union_right]
  exact terminal_log_degree fn df
 have bound:64*(∑ x∈S,ord x (rationalDerivative f/f))≤ -64:=by clear * - dn;omega
 have cs:=moving_degree69 cn S (Finset.subset_union_right.trans
   (Finset.subset_union_left.trans Finset.subset_union_left))
 have ps:=moving_degree69 pn S (Finset.subset_union_right.trans Finset.subset_union_left)
 have pay:=Finset.sum_le_sum (s:=S)
   (fun x _ => moving_at69 data input cut pole T₀ (moved data) j hj J e Jn en gPow dPow f df hf x)
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay
 have better:=Finset.sum_le_sum (s:=S)
   (fun x _ => moving_at71 data input cut pole T₀ (moved data) j hj J e Jn en gPow dPow f df hf x)
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at better
 have le:(∑x∈S,(refund49 D cut pole x:ℤ))≤(cash73 A B r cut pole:ℤ):=by
  exact_mod_cast (refund49_sum D cut pole S).trans (old_le_cash73 A B r cut pole)
 left;exact moved_account69 ac bound gap mass pay le better

private def longShort70 : LongRate70 :=⟨24,23,-12,-5,-23,50,-64,23,0⟩
private theorem longShort70_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l≤3) :
    longShort70.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frllshort69 node ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longShort70,zero_mul,add_zero]
 have le:(if 0<g then e else 0)≤e:=by split <;> first | exact le_rfl | exact ft.st.en
 linarith only[p,le]
private def longShort71 : LongRate70 :=⟨31,31,-14,-6,-31,63,-75,31,0⟩
private theorem longShort71_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l≤3) :
    longShort71.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frllshort71 node ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longShort71,zero_mul,add_zero]
 linarith only[p]
private theorem longShort70_account {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ}
  {db dp:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -4) (lo:64≤yDegree x)
  (pay:76*(db:ℤ)+47*dp≤(24)*k+(23)*(2*t+y)+(-12)*y+(-5)*(g-w)+(-23)*g+(50)*i+(-64)*v+(23)*d)
  (extra:99*(db:ℤ)+62*dp≤31*k+31*(2*t+y)+(-14)*y+(-6)*(g-w)+(-31)*g+63*i+(-75)*v+31*d):
  LLShort70 x db dp:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 refine ⟨lo,?_,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]

private def longArc70 : LongRate70 :=⟨26,26,-52,-5,-26,47,-79,26,57⟩
private theorem longArc70_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=4) :
    longArc70.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frllarc69 node sharp ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longArc70,zero_mul,add_zero]
 linarith only[p]
private def longArc71 : LongRate70 :=⟨57,57,-114,-11,-57,129,-138,57,99⟩
private theorem longArc71_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=4) :
    longArc71.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frllarc71 node sharp ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longArc71,zero_mul,add_zero]
 linarith only[p]
private theorem longArc70_account {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -16) (lo:256≤yDegree x) (fee:2*(jm:ℚ)≤yDegree x+44)
  (pay:83*(db:ℤ)+52*dp≤(26)*k+(26)*(2*t+y)+(-52)*y+(-5)*(g-w)+(-26)*g+(47)*i+(-79)*v+(26)*d+(57)*jm)
  (extra:182*(db:ℤ)+114*dp≤57*k+57*(2*t+y)+(-114)*y+(-11)*(g-w)+(-57)*g+129*i+(-138)*v+57*d+99*jm):
  LLArc70 x db dp:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 refine ⟨lo,?_,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]

private def longLow70 : LongRate70 :=⟨21,21,-42,-4,-21,28,-58,21,48⟩
private theorem longLow70_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=5) :
    longLow70.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frlllow69 node sharp ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longLow70,zero_mul,add_zero]
 linarith only[p]
private def longLow71 : LongRate70 :=⟨83,83,-166,-16,-83,99,-202,83,233⟩
private theorem longLow71_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=5) :
    longLow71.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frlllow71 node sharp ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longLow71,zero_mul,add_zero]
 linarith only[p]
private theorem longLow70_account {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -32) (lo:512≤yDegree x) (fee:3*(jm:ℚ)≤yDegree x)
  (pay:67*(db:ℤ)+42*dp≤(21)*k+(21)*(2*t+y)+(-42)*y+(-4)*(g-w)+(-21)*g+(28)*i+(-58)*v+(21)*d+(48)*jm)
  (extra:265*(db:ℤ)+166*dp≤83*k+83*(2*t+y)+(-166)*y+(-16)*(g-w)+(-83)*g+99*i+(-202)*v+83*d+233*jm):
  LLLow70 x db dp:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 refine ⟨lo,?_,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]

private def longDeep70 : LongRate70 :=⟨16,16,-32,-3,-16,32,-45,16,38⟩
private theorem longDeep70_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=6) :
    longDeep70.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frlldeep69 node sharp ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longDeep70,zero_mul,add_zero]
 linarith only[p]
private def longDeep71 : LongRate70 :=⟨461,461,-922,-87,-461,1185,-1207,461,659⟩
private theorem longDeep71_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=6) :
    longDeep71.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frlldeep71 node sharp ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longDeep71,zero_mul,add_zero]
 linarith only[p]
private theorem longDeep70_account {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -64) (lo:2048≤yDegree x) (fee:4*(jm:ℚ)≤yDegree x)
  (pay:51*(db:ℤ)+32*dp≤(16)*k+(16)*(2*t+y)+(-32)*y+(-3)*(g-w)+(-16)*g+(32)*i+(-45)*v+(16)*d+(38)*jm)
  (extra:1470*(db:ℤ)+922*dp≤461*k+461*(2*t+y)+(-922)*y+(-87)*(g-w)+(-461)*g+1185*i+(-1207)*v+461*d+659*jm):
  LLDeep70 x db dp:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 refine ⟨lo,?_,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]

private def longWide70 : LongRate70 :=⟨16,16,-32,-3,-16,40,-64,16,15⟩
private theorem longWide70_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=7) :
    longWide70.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frllwide69 node sharp ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longWide70,zero_mul,add_zero]
 linarith only[p]
private def longWide71 : LongRate70 :=⟨13,13,-26,-2,-13,15,-31,13,37⟩
private theorem longWide71_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=7) :
    longWide71.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frllwide71 node sharp ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longWide71,zero_mul,add_zero]
 linarith only[p]
private theorem longWide70_account {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -128) (lo:2048≤yDegree x) (fee:(jm:ℚ)≤1)
  (pay:51*(db:ℤ)+32*dp≤(16)*k+(16)*(2*t+y)+(-32)*y+(-3)*(g-w)+(-16)*g+(40)*i+(-64)*v+(16)*d+(15)*jm)
  (extra:41*(db:ℤ)+26*dp≤13*k+13*(2*t+y)+(-26)*y+(-2)*(g-w)+(-13)*g+15*i+(-31)*v+13*d+37*jm):
  LLWide70 x db dp:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 refine ⟨lo,?_,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]

private def longBroad70 : LongRate70 :=⟨11,11,-19,-2,-11,25,-30,11,0⟩
private theorem longBroad70_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:4≤l) :
    longBroad70.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frllbroad69 node sharp ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longBroad70,zero_mul,add_zero]
 linarith only[p]
private def longBroad71 : LongRate70 :=⟨11,11,-22,-2,-11,23,-28,11,0⟩
private theorem longBroad71_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:4≤l) :
    longBroad71.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frllbroad71 node sharp ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longBroad71,zero_mul,add_zero]
 linarith only[p]
private theorem longBroad70_account {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ}
  {db dp:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -16) (lo:4096≤yDegree x)
  (pay:35*(db:ℤ)+22*dp≤(11)*k+(11)*(2*t+y)+(-19)*y+(-2)*(g-w)+(-11)*g+(25)*i+(-30)*v+(11)*d)
  (extra:35*(db:ℤ)+22*dp≤11*k+11*(2*t+y)+(-22)*y+(-2)*(g-w)+(-11)*g+23*i+(-28)*v+11*d):
  LLBroad70 x db dp:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 refine ⟨lo,?_,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]

/-- At the first logarithmic level an order-one credit without a source
    forces the integral charge to be odd. Recover this unit before summing. -/
private theorem lloneParity72 {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
 (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l)
 (lj:l+3≤j) (h:l=1) :
 0≤10*k+10*r-5*e-2*w-10*g+26*i-b-26*v+10*((2:ℤ)^l*D):=by
 have base:=frllone65 ft hj hl lj h
 have ge:2∣g:=dvd_trans (by simpa using pow_dvd_pow (2:ℤ) (show 1≤j by omega)) ft.gd
 have ze:2∣z:=dvd_trans (by simpa using pow_dvd_pow (2:ℤ) (show 1≤j by omega)) ft.zd
 have ord:=ft.ord
 have bi:=ft.st.bi
 have iv:=ft.st.iv
 have vn:=ft.st.vn
 have en:=ft.st.en
 rw[h,pow_one] at base ord ⊢
 clear * - base ord ge ze bi iv vn en
 by_cases be:b≤e
 ·omega
 have hi:i=1:=by omega
 have hb:b=1:=by omega
 have he:e=0:=by omega
 have hv:v=0:=by omega
 subst i b e v
 omega

theorem sum_ll (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0) (l:ℕ) (hl:1≤l) (lj:l+3≤j)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^l)):Bill (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) ∨ Bypass69 A B r:=by
 let S₀:=basicSites A B ∪ terminalSupport (rationalDerivative f/f)
 have ac₀:=account data input j J e Jn en gPow dPow df₂ S₀ Finset.subset_union_left
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=log_sum f fn df S₀ Finset.subset_union_right
 have hp:=at_frame data input j l (by omega) (.inl lj) J e Jn en gPow dPow f df hf
 by_cases h:l=1
 ·left;apply ac₀.llone65 (mul_nonpos_of_nonneg_of_nonpos (show 0≤(2:ℤ)^l by positivity) dn)
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => lloneParity72 (hp x) (by omega) hl lj (by omega))
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 right
 by_cases special:l=6 ∧ yDegree (terminalCoordinates A B r)=1024
 ·obtain ⟨rfl,gap⟩:=special
  exact moving_ll69 data input j J e Jn en gPow dPow df₂ lj f df hf gap
 intro cut pole T₀ tn cn pn moved
 left
 let S:=((basicSites A B ∪ terminalSupport (ext (planeMap cut))) ∪
          terminalSupport (ext (planeMap pole))) ∪ terminalSupport (rationalDerivative f/f)
 have ac:=account data input j J e Jn en gPow dPow df₂ S (by
  exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have cs:=moving_degree69 cn S (Finset.subset_union_right.trans
   (Finset.subset_union_left.trans Finset.subset_union_left))
 have ps:=moving_degree69 pn S (Finset.subset_union_right.trans Finset.subset_union_left)
 have bound (w:ℤ) (hw:w≤(2:ℤ)^l) :
   (2:ℤ)^l*(∑ x∈S,ord x (rationalDerivative f/f))≤ -w:=by
  have logdeg:(∑ x∈S,ord x (rationalDerivative f/f))≤ -1:=by
   rw[terminal_sum_degree _ S Finset.subset_union_right]
   exact terminal_log_degree fn df
  have u:=mul_le_mul_of_nonneg_left logdeg (show 0≤(2:ℤ)^l by positivity)
  rw[mul_neg_one] at u
  exact u.trans (neg_le_neg hw)
 have refund:Refund73 (terminalCoordinates A B r) j l cut.natDegree pole.natDegree
    (cash73 A B r cut pole) (B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S):=by
  intro q ok
  have le:(∑x∈S,(refund49 D cut pole x:ℤ))≤(cash73 A B r cut pole:ℤ):=by
   exact_mod_cast (refund49_sum D cut pole S).trans (old_le_cash73 A B r cut pole)
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,(∑ _x∈S,(0:ℤ)),_,_,ac,bound _ le_rfl,le,fun eq=>by omega,?_⟩
  have p:=Finset.sum_le_sum (s:=S) (fun x _ =>
    rate_at73 data input cut pole T₀ (moved data) j l q ok J e Jn en gPow dPow f df hf x
      (c:=terminalDerivativeCharge j J x) (ex:=0) (fun eq=>by omega))
  simp only [Rate73.due,Rate73.val,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,cs,ps] at p
  exact p
 have two:2≤l:=by omega
 have h2:(2:ℤ)^2≤2^l:=pow_le_pow_right₀ (by decide) two
 have small:64≤yDegree (terminalCoordinates A B r):=by
  have le:=long_height69 (B:=B) input j J e gPow dPow (r:=r)
  have pw:(2:ℚ)^5≤2^j:=pow_le_pow_right₀ (by decide) (by omega)
  linarith only[le,pw]
 by_cases hs:l≤3
 ·have gd:=longShort70_ok lj two hs
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    shifted_at70 data input cut pole T₀ (moved data) j l longShort70 gd hl lj J e Jn en gPow dPow f df hf x)
  simp only[LongRate70.due,LongRate70.value,longShort70,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
  have gd71:=longShort71_ok lj two hs
  have extra71:=Finset.sum_le_sum (s:=S) (fun x _ =>
    shifted_at70 data input cut pole T₀ (moved data) j l longShort71 gd71 hl lj J e Jn en gPow dPow f df hf x)
  simp only[LongRate70.due,LongRate70.value,longShort71,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra71
  right;left;exact ⟨longShort70_account ac (bound 4 h2) small paid extra71,refund.Short lj (by omega)⟩
 have late:4≤l:=by omega
 have h4:(2:ℤ)^4≤2^l:=pow_le_pow_right₀ (by decide) late
 have wide (h:4096≤yDegree (terminalCoordinates A B r)) : LLPaid73 (terminalCoordinates A B r)
    ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)
    cut.natDegree pole.natDegree T₀.natDegree (cash73 A B r cut pole):=by
  have gd:=longBroad70_ok lj two late
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    shifted_at70 data input cut pole T₀ (moved data) j l longBroad70 gd hl lj J e Jn en gPow dPow f df hf x)
  simp only[LongRate70.due,LongRate70.value,longBroad70,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
  have gd71:=longBroad71_ok lj two late
  have extra71:=Finset.sum_le_sum (s:=S) (fun x _ =>
    shifted_at70 data input cut pole T₀ (moved data) j l longBroad71 gd71 hl lj J e Jn en gPow dPow f df hf x)
  simp only[LongRate70.due,LongRate70.value,longBroad71,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra71
  right;right;right;right;right;right;exact ⟨longBroad70_account ac (bound 16 h4) h paid extra71,refund.Broad lj (by omega)⟩
 by_cases at4:l=4
 ·rcases cut7_69 (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨lo,hi,mass⟩|up
  ·have gd:=longArc70_ok lj two at4
   have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
     shifted_at70 data input cut pole T₀ (moved data) j l longArc70 gd hl lj J e Jn en gPow dPow f df hf x)
   simp only[LongRate70.due,LongRate70.value,longArc70,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
   have gd71:=longArc71_ok lj two at4
   have extra71:=Finset.sum_le_sum (s:=S) (fun x _ =>
     shifted_at70 data input cut pole T₀ (moved data) j l longArc71 gd71 hl lj J e Jn en gPow dPow f df hf x)
   simp only[LongRate70.due,LongRate70.value,longArc71,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra71
   right;right;left;exact ⟨longArc70_account ac (bound 16 h4) lo mass paid extra71,refund.Arc lj (by omega)⟩
  exact wide up
 have h5:(2:ℤ)^5≤2^l:=pow_le_pow_right₀ (by decide) (by omega)
 by_cases at5:l=5
 ·rcases cut8_69 (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨lo,hi,mass⟩|up
  ·have gd:=longLow70_ok lj two at5
   have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
     shifted_at70 data input cut pole T₀ (moved data) j l longLow70 gd hl lj J e Jn en gPow dPow f df hf x)
   simp only[LongRate70.due,LongRate70.value,longLow70,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
   have gd71:=longLow71_ok lj two at5
   have extra71:=Finset.sum_le_sum (s:=S) (fun x _ =>
     shifted_at70 data input cut pole T₀ (moved data) j l longLow71 gd71 hl lj J e Jn en gPow dPow f df hf x)
   simp only[LongRate70.due,LongRate70.value,longLow71,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra71
   right;right;right;left;exact ⟨longLow70_account ac (bound 32 h5) lo mass paid extra71,refund.Low lj (by omega)⟩
  exact wide up
 have h6:(2:ℤ)^6≤2^l:=pow_le_pow_right₀ (by decide) (by omega)
 by_cases at6:l=6
 ·rcases cut9_69 (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨gap,hm⟩|⟨lo,hi,mass⟩|up
  ·exact (special ⟨at6,gap⟩).elim
  ·have gd:=longDeep70_ok lj two at6
   have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
     shifted_at70 data input cut pole T₀ (moved data) j l longDeep70 gd hl lj J e Jn en gPow dPow f df hf x)
   simp only[LongRate70.due,LongRate70.value,longDeep70,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
   have gd71:=longDeep71_ok lj two at6
   have extra71:=Finset.sum_le_sum (s:=S) (fun x _ =>
     shifted_at70 data input cut pole T₀ (moved data) j l longDeep71 gd71 hl lj J e Jn en gPow dPow f df hf x)
   simp only[LongRate70.due,LongRate70.value,longDeep71,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra71
   right;right;right;right;left;exact ⟨longDeep70_account ac (bound 64 h6) lo mass paid extra71,refund.Deep lj (by omega)⟩
  exact wide up
 have h7:(2:ℤ)^7≤2^l:=pow_le_pow_right₀ (by decide) (by omega)
 rcases cut10_69 (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨lo,mass⟩|up
 ·have at7:l=7:=by
   have le:=long_height69 (B:=B) input j J e gPow dPow (r:=r)
   by_contra h
   have pw:(2:ℚ)^11≤2^j:=pow_le_pow_right₀ (by decide) (by omega)
   linarith only[le,pw,lo]
  have gd:=longWide70_ok lj two at7
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    shifted_at70 data input cut pole T₀ (moved data) j l longWide70 gd hl lj J e Jn en gPow dPow f df hf x)
  simp only[LongRate70.due,LongRate70.value,longWide70,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
  have gd71:=longWide71_ok lj two at7
  have extra71:=Finset.sum_le_sum (s:=S) (fun x _ =>
    shifted_at70 data input cut pole T₀ (moved data) j l longWide71 gd71 hl lj J e Jn en gPow dPow f df hf x)
  simp only[LongRate70.due,LongRate70.value,longWide71,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra71
  right;right;right;right;right;left;exact ⟨longWide70_account ac (bound 128 h7) lo.ge mass paid extra71,refund.Wide lj (by omega)⟩
 exact wide up

end
end
end
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
section
open AstraLog6430
theorem fre8 {i b v k r e w g a z u n D:ℤ} (ft:EFrame false 3 2 i b v k r e w g a z u n D) :
  0≤75*k+42*r-11*e-53*w-16*g+16*(4*D)+130*i+21*b-141*v+10*(a-a%2)+13*(g-g%16):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv8:g%8=0:=Int.dvd_iff_emod_eq_zero.mp gd
 have zd:z%8=0:=Int.dvd_iff_emod_eq_zero.mp zd
 norm_num only [show (2:ℤ)^2=4 by decide,show (2:ℤ)^3=8 by decide,cond_false] at cs ord
 have te:(k-r+w)%4=0:=by omega
 have de : -4≤4*D∧(4*D<0 → (k-r+w)%8=4):=by omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact pe80 st an te de g0 wi zero z3
 have g8:8≤g:=by omega
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact pe81 st an g8 dv8 te de ve gr wf wc
 ·have nv:a+2*g-w-r≤4*n∨2*g-r-i≤8*n:=by omega
  exact pe82 st an g8 dv8 kn nv (by omega) (by omega)
 exact pe83 st an g8 dv8 te de ve wm wv wp va
section
open B6430Wall1R B6430Wall1Hasse2 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem eight_cases63 (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3)) (S:Finset L):
  let y:=yDegree (terminalCoordinates A B r)
  59920≤y ∨ (96:ℚ)*B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S ≤ 2097152+33*y+4*(terminalCoordinates A B r 18-terminalCoordinates A B r 19):=by
 dsimp only
 have num:2^3*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 rw[←source_coordinate (A:=A) (B:=B) (r:=r)]
 obtain ⟨cap,high|low⟩:=B6444Jet.joint8Rate72 A B J e Jn en gPow dPow num S
 ·left
  have hh:(59920:ℤ)≤((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by omega
  exact_mod_cast hh
 ·right
  have qt:=Int.cast_le (R:=ℚ).mpr low
  push_cast at qt
  have den:=denominator_coordinate (A:=A) (B:=B) (r:=r)
  linarith only[qt,den]
theorem asym_cases70 (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3)) (S:Finset L):
  let y:=yDegree (terminalCoordinates A B r)
  (2097152≤34*y+4*((terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2) ∧
    (30*y≤132*((terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2) ∨ 63000≤y)) ∨ (96:ℚ)*B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S ≤ 2097152+35*y:=by
 dsimp only
 have num:2^3*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 rw[←source_coordinate (A:=A) (B:=B) (r:=r)]
 rcases B6444Jet.joint8Split72 A B J e Jn en gPow dPow num S with ⟨high,split⟩|low
 ·left
  have qt:=Int.cast_le (R:=ℚ).mpr high
  push_cast at qt
  rw[denominator_coordinate (A:=A) (B:=B) (r:=r)] at qt
  refine ⟨qt,?_⟩
  rcases split with sm|lg
  ·left
   have q:=Int.cast_le (R:=ℚ).mpr sm
   push_cast at q
   rw[denominator_coordinate (A:=A) (B:=B) (r:=r)] at q
   exact q
  exact Or.inr (by exact_mod_cast lg)
 ·right;exact_mod_cast low
open B6401KerDOrders in
private theorem odd65 (D:KerD45Data) (x:K):
  (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x ∧
  (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have a3:D.f0.coeff 3=(D.gj 1).derivative:=(D.f0_coeff_odd 1).trans (B6407ExteriorNative.gj_derivative D 1).symm
 have a5:D.f0.coeff 5=(D.gj 2).derivative:=(D.f0_coeff_odd 2).trans (B6407ExteriorNative.gj_derivative D 2).symm
 rw[coeff_map,coeff_map,a3,a5]
 exact ⟨rfl,rfl⟩
private theorem double_zero65 (v:K[X]) (x:K) (n:v≠0) (h:2≤ v.rootMultiplicity x):
  v.eval x=0∧v.derivative.eval x=0:=by
 refine ⟨(rootMultiplicity_pos n).mp (by omega),?_⟩
 by_cases z:v.derivative=0
 ·rw[z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact (rootMultiplicity_pos z).mp (by omega)
noncomputable def exceptionalGrid64 (D:KerD45Data):Finset L:=
 (narrowSites65 D).map
  ⟨fun i => (algebraMap K L) (BinaryIRSProfile.domain i),fun _ _ h =>
   BinaryIRSProfile.domain.injective ((algebraMap K L).injective h)⟩
noncomputable def e8Credit64 (D:KerD45Data) (x:L):ℤ:=
 if x∈exceptionalGrid64 D then 1 else 0
theorem creditSum64 (S:Finset L):
  ((∑ x∈S,e8Credit64 D x:ℤ):ℚ)≤terminalCoordinates A B r 20:=by
 unfold e8Credit64
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈exceptionalGrid64 D)⊆exceptionalGrid64 D:=
  fun _ h => (Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 have eq:(exceptionalGrid64 D).card=(narrowSites65 D).card:=by
  rw[exceptionalGrid64,Finset.card_map]
 rw[eq] at le
 change _ ≤ ((narrowSites65 D).card:ℚ)
 exact_mod_cast le
theorem sourceCredit64 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hg:0<ord x (ext (planeMap (A.secondG B)))) (he:ord x (ext (A.terminalY B))=1)
  (ha:0<ord x (ext (planeMap (D.gj 2)))) (hi:squarePolarAllowance D x=0) (hv:alphaThreeCredit D x=0):
  1≤e8Credit64 D x:=by
 obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨me,ai,av⟩:=atSite.site_values
 rw[ai] at hi
 rw[av] at hv
 cases atSite with
 | exterior away =>
  have no:ord x (ext (A.terminalY B))=0:=pr.exteriorY1 rfl hg
  exact False.elim (zero_ne_one (no.symm.trans he))
 | high i atNode two reg =>
  have no:ord x (ext (planeMap (D.gj 2)))=0:=pr.high_leading rfl
  exact False.elim ((ne_of_gt ha) no)
 | exception i atNode ex =>
  let pnt:=data.pointNumbers x m
  change TerminalPointRows .exception pnt at pr
  change pnt.finalSource=1 at he
  change 0<pnt.leading at ha
  have step:2≤pnt.leading ∨ 1≤pnt.middle:=by
   have c:0≤pnt.firstCoefficient:=by simpa [TerminalSiteKind.lowAllowance] using pr.source_lower
   have odd:=pr.second_factor
   have split:=pr.first_factor
   have bit:=pr.first_source_simple
   clear * - ha c odd split he bit
   omega
  have native:i∈nativeExceptionalTwoSites D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,ex⟩
  rw[nativeExceptionalTwoSites_fibre] at native
  have cond:i∈narrowSites65 D:=by
   obtain ⟨two,bad⟩:=(Finset.mem_filter.mp native).2
   refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,bad,?_⟩
   rcases step with high|high
   ·right
    have lead:2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):=by
     change 2≤ord x (ext (planeMap (D.gj 2))) at high
     rw[atNode,extended_polynomial_order,←eq_rootMultiplicity_map (algebraMap K L).injective] at high
     exact_mod_cast high
    exact (odd65 D _).2.trans (double_zero65 _ _ D.g2_ne_zero lead).2
   ·left
    have mid:2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i):=by
     change 1≤ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom)) at high
     change ord x (ext (planeMap Ndom))=1 at me
     rw[me,atNode,extended_polynomial_order,←eq_rootMultiplicity_map (algebraMap K L).injective] at high
     omega
    exact (odd65 D _).1.trans (double_zero65 _ _ input.bn mid).2
  have mem:x∈exceptionalGrid64 D:=Finset.mem_map.mpr ⟨i,cond,atNode.symm⟩
  simp only[e8Credit64,if_pos mem,le_refl]
 | one i atNode one => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | zero i atNode zero => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | three i atNode three => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hv))
noncomputable def offCredit72 (D:KerD45Data) (x:L):ℤ:=
 if x∈offGrid72 D then 1 else 0
private theorem offSum72 (D:KerD45Data) (S:Finset L):
  ((∑ x∈S,offCredit72 D x:ℤ):ℚ)≤(offGrid72 D).card:=by
 unfold offCredit72
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈offGrid72 D)⊆offGrid72 D:=fun _ h => (Finset.mem_filter.mp h).2
 exact_mod_cast Finset.card_le_card sub

private theorem offWr72 {kind:TerminalSiteKind} {m:TerminalPointNumbers}
  (pr:TerminalPointRows kind m) (g:m.secondNumerator=8) (r0:2*m.terminalDenominator+m.finalSource=6):
  kind.isNode=0 ∧ m.wronskianOrder=6:=by
 have f:=pr.second_factor
 have w:=pr.wronskian
 have s:=pr.second_source_simple
 have u:=pr.originY1
 have d:=pr.D_eq
 have c:=pr.coprime_second
 have l:=pr.cross_low
 have h:=pr.cross_upper_first
 have a:=pr.first_denominator_nonneg
 have n:=pr.source_lower
 have p:0<m.secondNumerator:=by omega
 rw[if_pos p] at u
 have nz:m.finalSource=0:=by clear * - r0 s;omega
 have out:kind.isNode=0:=by
  have ne:kind.isNode≠1:=fun h=>zero_ne_one (nz.symm.trans (u h))
  cases kind <;> first |rfl | exact False.elim (ne rfl)
 have small:kind.lowAllowance≤1:=by cases kind <;> decide
 have den:m.secondDenominator=0:=c.resolve_left (by omega)
 have far:m.crossPolynomial<m.secondNumerator+m.firstDenominator:=by
  clear * - g r0 f d a n nz small
  omega
 have le₁: m.firstNumerator+m.secondDenominator≤m.crossPolynomial:=
  (min_le_iff.mp l).resolve_right (not_le_of_gt far)
 rw[min_eq_left far.le] at h
 exact ⟨out,by clear * - r0 f w d den le₁ h;omega⟩

/-- A simple leading zero with positive determinant and Wronskian orders forces both remaining slope coefficients to vanish. -/
private theorem offSite72 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hg:ord x (ext (planeMap (A.secondG B)))=8)
  (hr:2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))=6)
  (hk:ord x (ext A.terminalK)=7)
  (ha:ord x (ext (planeMap (D.gj 2)))=1):
  1≤offCredit72 D x:=by
 obtain ⟨kind,site⟩:=exists_terminalSiteAt D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 obtain ⟨out,hq⟩:=offWr72 pr hg hr
 have away:∀i:BinaryIRSProfile.Index,x≠(algebraMap K L) (BinaryIRSProfile.domain i):=by
  cases site with
  | exterior h=>exact fun i hi=>h ⟨i,hi⟩
  | _=>exact False.elim (zero_ne_one out.symm)
 let j:=algebraMap K L
 have pos (f:K[X]) (h:0<ord x (ext (planeMap f))):(f.map j).eval x=0:=by
  rw[extended_polynomial_order] at h
  have t:0<(f.map j).rootMultiplicity x:=by exact_mod_cast h
  exact (rootMultiplicity_pos (by intro z;rw[z,rootMultiplicity_zero] at t;omega)).mp t
 have qz:=(pos q (by change ord x (ext (planeMap q))=6 at hq;omega))
 have az:=pos (D.gj 2) (by omega)
 have an:(D.gj 2).map j≠0:=(Polynomial.map_ne_zero_iff j.injective).mpr D.g2_ne_zero
 have asimple:((D.gj 2).map j).rootMultiplicity x=1:=by
  rw[extended_polynomial_order] at ha
  exact_mod_cast ha
 have ap:((D.gj 2).map j).derivative.eval x≠0:=by
  have h:=eval_iterate_derivative_rootMultiplicity (p:=(D.gj 2).map j) (t:=x)
  rw[asimple] at h
  simpa [asimple] using (show (derivative^[1] ((D.gj 2).map j)).eval x≠0 by
   rw[h,←asimple]
   simpa [asimple] using eval_divByMonic_pow_rootMultiplicity_ne_zero x an)
 have nn:Ndom≠0:=by intro h;have a:=B6407ExteriorNative.locator_degree;rw[h,natDegree_zero] at a;omega
 have nd:planeMap Ndom≠0:=fun z=>nn (IsFractionRing.injective K[X] E (by simpa [planeMap] using z))
 have eq:planeMap (p^2+q*r)=(A.terminalK)^2*(planeMap Ndom)^2:=by
  rw[←data.det,nativeDeterminantValue,map_add,map_mul,map_pow,div_mul_cancel₀ _ (pow_ne_zero 2 nd)]
 have dd:0<ord x (ext (planeMap (p^2+q*r))):=by
  rw[eq,map_mul,map_pow,map_pow,ord_mul x (pow_ne_zero _ (extend_ne data.root_ne)) (pow_ne_zero _ (extend_ne nd)),
    ord_pow x (extend_ne data.root_ne),ord_pow x (extend_ne nd),hk,extended_polynomial_order]
  norm_num
  omega
 have pz:(p.map j).eval x=0:=by
  have h:=pos _ dd
  rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,eval_add,eval_mul,eval_pow,qz,zero_mul,add_zero] at h
  exact eq_zero_of_pow_eq_zero h
 have atSlope (f t:K[X]) (tt:t^2=(D.gj 2*f).derivative) (tz:(t.map j).eval x=0):(f.map j).eval x=0:=by
  have hh:=congrArg (fun u:K[X]=>(u.map j).eval x) tt
  rw[Polynomial.map_pow,eval_pow,tz,zero_pow (by decide),←derivative_map,Polynomial.map_mul,
   derivative_mul,eval_add,eval_mul,eval_mul,az,zero_mul,add_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left ap
 have mem:x∈offGrid72 D:=Finset.mem_filter.mpr
  ⟨Multiset.mem_toFinset.mpr ((mem_roots an).mpr az),atSlope _ p input.p2 pz,atSlope _ q input.q2 qz,away⟩
 simp [offCredit72,mem]

theorem sum_e8 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^2)) (guard:offGuard72 (terminalCoordinates A B r) (offGrid72 D).card):Bill (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
 let S:=basicSites A B ∪ terminalSupport (rationalDerivative f/f)
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S Finset.subset_union_left
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ)≤4 by decide) (log_sum f fn df S Finset.subset_union_right)
 have hp:=flex_frame false data input 3 2 (by decide) (by decide) (by simp) J e Jn en gPow dPow f df hf
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));terminalDerivativeCharge 3 J x=g-g%16:=charge_at 3 (by decide) J Jn gPow x
 have nn (x:L):0≤e8Credit64 D x:=by unfold e8Credit64;split <;> decide
 have tag (x:L):=thin_at69 data input x (hp x)
 have mn (x:L):0≤mark71 D x:=by unfold mark71;split <;> decide
 have capM:terminalCoordinates A B r 22≤terminalCoordinates A B r 5:=by
  change ((narrowOne71 D).card:ℚ)≤D.n1
  have cap:(narrowOne71 D).card≤D.n1:=by
   unfold KerD45Data.n1 narrowOne71
   apply Finset.card_le_card
   intro i hi
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  exact_mod_cast cap
 have on (x:L):0≤offCredit72 D x:=by unfold offCredit72;split <;> decide
 apply ac.e8lo63 dn (offGrid72 D).card capM guard (offSum72 D S) (creditSum64 (A:=A) (B:=B) (r:=r) S) (markSum71 (A:=A) (B:=B) (r:=r) S)
 ·have pt (x:L):=frthin069 (threeLeading68 data input x) (tag x).node (tag x).width (hp x) (nn x) (sourceCredit64 data input x)
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=frthin169 (threeLeading68 data input x) (tag x).node (tag x).width (hp x) (nn x) (sourceCredit64 data input x)
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=frthin269 (threeLeading68 data input x) (tag x).node (tag x).width (hp x) (nn x) (sourceCredit64 data input x)
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=frthin369 (threeLeading68 data input x) (tag x).node (tag x).width (hp x) (nn x) (sourceCredit64 data input x) (mn x) ⟨mark_at71 data input x⟩
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=fre80Off72 (threeLeading68 data input x) (tag x).node (tag x).width (hp x) (nn x) (sourceCredit64 data input x) (mn x) ⟨mark_at71 data input x⟩ (on x) (offSite72 data input x)
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=fre83Off72 (threeLeading68 data input x) (tag x).node (tag x).width (hp x) (nn x) (sourceCredit64 data input x) (mn x) ⟨mark_at71 data input x⟩ (on x) (offSite72 data input x)
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
theorem sum_d8 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
  (df₂:(J*e).derivative≠0)
  (f:EL) (hf:rho data=f^(8)):Bill (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
 let S:=basicSites A B
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S (Finset.Subset.refl S)
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have pt (x:L) :
  let i:=squarePolarAllowance D x
  let b:=orderOneCredit D x
  let v:=alphaThreeCredit D x
  let k:=ord x (ext A.terminalK)
  let t:=2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))
  let y:=ord x (ext (A.terminalY B))
  let g:=ord x (ext (planeMap (A.secondG B)))
  let w:=g-ord x (ext R)
  let a:=ord x (ext (planeMap (D.gj 2)))
  let c:=terminalDerivativeCharge 3 J x
  0≤3*k+10*t-5*y-8*w+4*c+13*i+3*b-15*v+1*(a-a%2):=by
  obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_,ai,av⟩:=atSite.site_values
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have hg:=terminal_power_order 3 J Jn x
  have hz:=terminal_power_order 3 e en x
  dsimp only at hg hz
  rw[← gPow] at hg
  rw[← dPow] at hz
  have dg:n.secondNumerator%8=0:=hg.2.1
  have dz:n.secondDenominator%8=0:=hz.2.1
  have hc:terminalDerivativeCharge 3 J x=n.secondNumerator-n.secondNumerator%16 :=
   charge_at 3 (by decide) J Jn gPow x
  have h:=rho_order data x m pr
  rw[hf,ord_pow x fn] at h
  change ((8:ℕ):ℤ)*ord x f=n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection) at h
  have td:(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))%8=0:=by omega
  have st:=arithmetic_site data input atSite pr
  have es:=evenSite (c:=terminalDerivativeCharge 3 J x) (P:=8) pr st (.inl rfl)
   (Int.dvd_iff_emod_eq_zero.mpr dg) (by omega) (by omega)
  dsimp only
  rw[ai,av]
  rcases es.cases with wi|⟨wm,wv,wp,gg⟩
  ·exact pd80 st es.an es.cn td wi
  exact pd81 st es.an (by clear * - gg;omega) dg hc td wm wv wp
 apply ac.d8
 have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
 exact pay
end
end
section
open B6430Wall1R B6430Wall1Hasse2 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
local notation "jK" => algebraMap K L
section
private theorem source_zero68 {j l:ℕ} {i b v k r e w g a z u n d:ℤ}
    (ft:Frame j l i b v k r e w g a z u n d)
    (src:g=0 → (i=1 ∨ v=1) → e=0) :
    g=0 → e=1 → i+v=0:=by
 obtain ⟨ii,_,_,vn,iv,_⟩:=ft.st
 intro g0 he
 have o:=src g0
 clear * - o ii vn iv he
 omega
set_option maxHeartbeats 2800000 in
private theorem charge_round70 {H g c:ℤ} (hp:0<H) (mo:g%H=0)
    (cost:c=H*(g/H-(g/H)%2)) (upper:g≤H∨2*H≤g) :
    (g≤2*H ∨ 3*H≤g) ∧ (g≤3*H ∨ 4*H≤g) ∧ (g≤H ∨ 3*H≤g ∨ g≤c) := by
 have dv:=Int.dvd_iff_emod_eq_zero.mpr mo
 have gt3 : g≤2*H ∨ 3*H≤g := by
  by_cases le:g≤2*H
  ·exact Or.inl le
  have t:=Int.le_of_dvd (show 0<g-2*H by omega) (dvd_sub dv (dvd_mul_left _ 2))
  omega
 refine ⟨gt3,?_,?_⟩
 ·by_cases le:g≤3*H
  ·exact Or.inl le
  have t:=Int.le_of_dvd (show 0<g-3*H by omega) (dvd_sub dv (dvd_mul_left _ 3))
  omega
 ·rcases upper with le|ge
  ·exact Or.inl le
  rcases gt3 with le|gt
  ·have eq:=le_antisymm le ge
   rw [eq,Int.mul_ediv_cancel _ hp.ne'] at cost
   norm_num at cost
   omega
  ·exact Or.inr (Or.inl gt)
private theorem two_steps70 {p g d:ℤ} (pd:d∣p) (gd:d∣g) :
    (p≤g ∨ g+d≤p) ∧ (p≤g+d ∨ g+2*d≤p) := by
 constructor
 ·by_cases pl:p≤g
  ·exact Or.inl pl
  have :=Int.le_of_dvd (show 0<p-g by omega) (dvd_sub pd gd)
  omega
 ·by_cases pl:p≤g+d
  ·exact Or.inl pl
  have :=Int.le_of_dvd (show 0<p-(g+d) by omega) (dvd_sub pd (dvd_add gd (dvd_refl _)))
  omega
set_option maxHeartbeats 3800000 in
private theorem zeroCost72 {i b v k r e w g a z u n D:ℤ} {j:ℕ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:5≤j) (tw:(e+u)%4=0) :
 0≤1*k+17*r-8*e-2*w-9*g+13*i-26*v+9*D:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 have dv:32∣g:=dvd_trans (show (2:ℤ)^5∣2^j from pow_dvd_pow _ hj) gd
 have dz:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 simp only[pow_zero,one_mul] at ord cs
 have dp:-1≤D:=by omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·by_cases hv:v=1
  ·obtain ⟨rr,ww,_⟩:=z3 hv
   by_cases r2:r=2 <;> omega
  by_cases r0:r=0
  ·have :0≤D:=by omega
   omega
  by_cases r1:r=1
  ·by_cases iw:i=1
   ·omega
   by_cases w1:w=1
   ·have kk:3≤k:=by omega
    omega
   omega
  omega
 have bg:32≤g:=by omega
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·have ee:e=0:=by omega
  have vv:v=0:=by omega
  have ld:g-D≤r+i:=lg
  linarith only[ee,vv,kn,ld,ii,bn,so,rn]
 by_cases big:64≤g
 ·omega
 have gg:g=32:=by omega
 by_cases r21:r=21
 ·have wi:w=43∧i=1∧v=0:=by omega
  have kk:21≤k:=by omega
  omega
 by_cases r22:r=22
 ·have dg:0≤D:=by omega
  have vv:v=0:=by omega
  omega
 by_cases r23:r=23
 ·by_cases vv:v=1
  ·have ea:=va vv
   have ww:w=42:=by omega
   have kk:24≤k:=by omega
   omega
  omega
 omega

theorem zero_high66 (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0)
  (j7:6≤j) (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
  (tw:∀x:L,(ord x (ext (A.terminalY B))+ord x f)%4≤1) :
  Bill (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
 let y₀:=ext (A.terminalY B)
 let M:=y₀*f
 let G:=ext (planeMap (A.secondG B))
 let h:ℤ:=2^j
 have hb:64≤h:=show (2:ℤ)^6≤2^j from pow_le_pow_right₀ (by decide) j7
 have fn:f≠0:=Deep66.nz df
 have yn:y₀≠0:=(_root_.map_ne_zero_iff ext (ext).injective).mpr (A.terminalY_ne B)
 have mn:M≠0:=mul_ne_zero yn fn
 have mo (x:L):ord x M=ord x y₀+ord x f:=ord_mul x yn fn
 have hp:=at_frame data input j 0 (by omega) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have charges (x:L):
    0≤terminalDerivativeCharge j J x∧ord x G-h≤terminalDerivativeCharge j J x∧
    (ord x G≤0∨h≤ord x G)∧(ord x G≤h∨2*h≤ord x G):=by
  have t:=terminal_power_order j J Jn x
  dsimp only at t
  rw[←gPow,Nat.cast_pow,Nat.cast_ofNat] at t
  exact t.2.2.2
 let base:=basicSites A B ∪ terminalSupport (rationalDerivative f/f)
 by_cases dz:rationalDerivative M=0
 ·let S:=base
  have ac:=account data input j J e Jn en gPow dPow df₂ S Finset.subset_union_left
  have dn:=log_sum f fn df S Finset.subset_union_right
  have pt (x:L):=zeroCost72 (hp x) (by omega) (by
   have ht:=tw x
   have ev:ord x M%2≠1:=fun ho=>(rational_derivative_odd_order x mn ho).1 dz
   rw[mo] at ev
   change (ord x y₀+ord x f)%4≤1 at ht
   change (ord x y₀+ord x f)%4=0
   omega)
  apply ac.zhnilnew66 dn
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
 have aux (x:L) :
   (ord x G≤2*h ∨ 3*h≤ord x G) ∧ (ord x G≤3*h ∨ 4*h≤ord x G) ∧
   (ord x G≤h ∨ 3*h≤ord x G ∨ ord x G≤terminalDerivativeCharge j J x) := by
  have t:=terminal_power_order j J Jn x
  dsimp only at t
  rw[←gPow,Nat.cast_pow,Nat.cast_ofNat] at t
  exact charge_round70 (by positivity) t.2.1 t.2.2.1 (charges x).2.2.2
 let cut:ℕ:=if 7≤j then j-1 else j-2
 have lowcut:j-2≤cut:=by unfold cut;split <;>omega
 have highcut:cut≤j-1:=by unfold cut;split <;>omega
 rcases terminal_power_or_derivative (rationalDerivative M) cut with ⟨R₁,form⟩|⟨l,lj,R₁,dr,form⟩
 ·let S:=base ∪ (terminalSupport (rationalDerivative M) ∪ terminalSupport M)
  have ac:=account data input j J e Jn en gPow dPow df₂ S
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have dn:=log_sum f fn df S (Finset.subset_union_right.trans Finset.subset_union_left)
  have yn₁:=Deep66.sum_first mn dz S
   (Finset.subset_union_left.trans Finset.subset_union_right)
   (Finset.subset_union_right.trans Finset.subset_union_right)
  let d:ℤ:=2^(j-2)
  have hh:4*d=h:=by
   change (2:ℤ)^2*2^(j-2)=2^j
   rw[←pow_add,show 2+(j-2)=j by omega]
  have rn:R₁≠0:=by intro z;apply dz;rw[form,z,zero_pow (by positivity)]
  have yr (x:L): -((ord x y₀+ord x f)%2)≤ord x (rationalDerivative M)-ord x M:=by
   rw[←mo];have b:=rational_derivative_lower_order x mn dz;omega
  have rise (x:L) (g0:ord x G=h) (hi:ord x G+d+2≤ord x y₀+ord x f) :
      ord x G+2*d≤ord x (rationalDerivative M)-ord x M+ord x y₀+ord x f:=by
   have dv:d∣ord x (rationalDerivative M):=by
    rw[form,ord_pow x rn,Nat.cast_pow,Nat.cast_ofNat]
    exact dvd_trans (show d∣(2:ℤ)^cut from pow_dvd_pow _ lowcut) (dvd_mul_right _ _)
   have gt:d∣ord x G+d:=by rw[g0,←hh];exact dvd_add (dvd_mul_left _ _) (dvd_refl _)
   have lo:=rational_derivative_lower_order x mn dz
   rw[mo] at lo ⊢
   have step:=Int.le_of_dvd (show 0<ord x (rationalDerivative M)-(ord x G+d) by omega) (dvd_sub dv gt)
   omega
  have rises (x:L) (eq:ord x G=h) (large:5*h+8≤4*(ord x y₀+ord x f)) :
    6*h≤4*(ord x (rationalDerivative M)-ord x M+ord x y₀+ord x f) := by
   have t:=rise x eq (by clear * - eq large hh;omega)
   clear * - t eq hh
   omega
  by_cases j8:7≤j
  ·have hh₀:128≤h:=show (2:ℤ)^7≤2^j from pow_le_pow_right₀ (by decide) j8
   have hdv:128∣h:=show (2:ℤ)^7∣2^j from pow_dvd_pow _ j8
   have hd:2*(2:ℤ)^cut=h:=by
    rw[show cut=j-1 from if_pos j8,mul_comm,←pow_succ,show j-1+1=j by omega]
   have rising (x:L) (_:ord x G=h) (large:h+2≤ord x y₀+ord x f) :
     3*h≤2*(ord x (rationalDerivative M)-ord x M+ord x y₀+ord x f):=by
    have dv:(2:ℤ)^cut∣ord x (rationalDerivative M):=by
     rw[form,ord_pow x rn,Nat.cast_pow,Nat.cast_ofNat]
     exact dvd_mul_right _ _
    have gt:(2:ℤ)^cut∣h:=by rw[←hd];exact dvd_mul_left _ _
    have lo:=rational_derivative_lower_order x mn dz
    rw[mo] at lo ⊢
    have step:=Int.le_of_dvd (show 0<ord x (rationalDerivative M)-h by omega) (dvd_sub dv gt)
    omega
   have prev (x:L):=frzhfirst71 (middle_at69 data input x (hp x)) (hp x) j8 (tw x) hh₀
     (charges x).2.2.1 (charges x).2.2.2 hdv (aux x).1 (aux x).2.2
     (charges x).1 (charges x).2.1 (yr x) (rising x)
   have pt (x:L):=frzhfirst71Cost72 (middle_at69 data input x (hp x)) (hp x) (by omega) (tw x) (Or.inr hh₀)
     (charges x).2.2.1 (charges x).2.2.2 (dvd_trans (by decide: (32:ℤ)∣128) hdv) (aux x).1 (aux x).2.2
     (charges x).1 (charges x).2.1 (yr x) (rising x) (prev x)
   apply ac.zh5plain67 dn yn₁
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
  have hh₀:64=h:=by unfold h;rw[show j=6 by omega];decide
  have hdv:64∣h:=dvd_of_eq hh₀
  have pt (x:L):=frzhfirst64x70Cost72 (middle_at69 data input x (hp x)) (hp x) j7 (tw x) hh₀
    (charges x).2.2.1 (charges x).2.2.2 hdv (aux x).1 (aux x).2.1 (aux x).2.2
    (charges x).1 (charges x).2.1 (yr x) (rises x)
  apply ac.zh6new66 dn yn₁
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
 ·let S:=base ∪ (terminalSupport (rationalDerivative R₁) ∪ terminalSupport M)
  have ac:=account data input j J e Jn en gPow dPow df₂ S
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have dn:=log_sum f fn df S (Finset.subset_union_right.trans Finset.subset_union_left)
  have yn₁:=Deep66.sum_power mn dz dr l form S
   (Finset.subset_union_left.trans Finset.subset_union_right)
   (Finset.subset_union_right.trans Finset.subset_union_right)
  let d:ℤ:=2^l
  let X₁:=ext (planeMap e)
  let U₁:=(X₁^(2^(j-l)))^2
  have dy:rationalDerivative y₀=(U₁^2)^(2^l):=by
   have der₂ (p:K[X]):(p^2).derivative=0:=by
    rw[pow_two,derivative_mul,mul_comm (derivative p) p]
    exact CharTwo.add_self_eq_zero _
   have der₄ (p:K[X]):(p^4).derivative=0:=by rw[show (4:ℕ)=2*2 by decide,pow_mul,der₂]
   have dy₀:(alphaY (C A.eta) B.num B.den).derivative=B.den^4:=by
    simp only[alphaY,derivative_add,derivative_mul,der₄,derivative_X,der₂,mul_zero,zero_mul,add_zero,zero_add,mul_one]
   change rationalDerivative (ext (algebraMap K[X] E (alphaY (C A.eta) B.num B.den)))=_
   rw[rationalDerivative_extend,rationalDerivative_algebraMap,dy₀,dPow,map_pow,map_pow,map_pow,map_pow]
   change (X₁^(2^j))^4=(((X₁^(2^(j-l)))^2)^2)^(2^l)
   simp only[←pow_mul]
   congr 1
   calc
    _ = (2^(j-l)*2^l)*4 := by rw[←pow_add,show j-l+l=j by omega]
    _ = _ := by ring
  let tax (x:L):=(2:ℤ)^l*ord x (rationalDerivative R₁)-ord x M
  have yl (x:L): -d-(ord x y₀+ord x f)%2≤tax x:=by
   have b:=Deep66.derivative_bound x mn dz dr l form
   unfold tax;rw[←mo];omega
  have ny (x:L) (u0:ord x f=0) (_:0<ord x (f+1)) :
    ord x (f+1)-d-(ord x (f+1)+ord x y₀)%2≤tax x:=by
   have b:=Deep66.near_bound x yn df dr l form dy
   unfold tax;rw[mo,u0,add_comm (ord x (f+1)) (ord x y₀)];omega
  have zy (x:L) (_:ord x G=0) :
    let m:=ord x y₀+ord x f-ord x (ext (planeMap B.den))
    (0≤m → -m≤tax x) ∧ (m<0 → m-2≤tax x):=by
   have dv:2*(2:ℤ)^l∣(2:ℤ)^j:=by
    rw[mul_comm,←pow_succ];exact pow_dvd_pow _ (by omega)
   have t:=Deep66.small_zero x mn dz dr l form _ (dvd_trans dv (hp x).zd)
   dsimp only[tax];rw[←mo];exact t
  have ep:1≤d:=show 0<(2:ℤ)^l by positivity
  have rnd (x:L):let p:=ord x y₀+ord x f+tax x;
                 (p≤ord x G ∨ ord x G+2*d≤p) ∧ (p≤ord x G+2*d ∨ ord x G+4*d≤p) := by
   have dv:2*d∣(2:ℤ)^j:=by
    unfold d
    rw[mul_comm,←pow_succ];exact pow_dvd_pow _ (by omega)
   have ds:2∣ord x (rationalDerivative R₁):=by
    have rn:rationalOdd R₁≠0:=by intro h;apply dr;rw[rationalDerivative,h,zero_pow (by decide)]
    rw[rationalDerivative,ord_pow x rn,Nat.cast_ofNat];exact dvd_mul_right _ _
   have dd:2*d∣ord x y₀+ord x f+tax x:=by
    unfold tax
    rw[←mo,add_sub_cancel,mul_comm (2:ℤ) d]
    exact mul_dvd_mul_left _ ds
   have rr:=two_steps70 dd (show 2*d∣ord x G from dvd_trans dv (hp x).gd)
   dsimp only
   clear * - rr
   omega
  by_cases edge:l+2=j
  ·have j8:7≤j:=by
    by_contra hj
    have cap:cut=j-2:=if_neg hj
    omega
   have hh₀:128≤h:=show (2:ℤ)^7≤2^j from pow_le_pow_right₀ (by decide) j8
   have hdv:128∣h:=show (2:ℤ)^7∣2^j from pow_dvd_pow _ j8
   have hh:4*d=h:=by
    change (2:ℤ)^2*2^l=2^j
    rw[←pow_add,show 2+l=j by omega]
   have pt (x:L):=frzhmiddle71Cost72 (middle_at69 data input x (hp x)) (hp x) j8 (tw x) hh₀
     (charges x).2.2.1 (charges x).2.2.2 hdv (aux x).1 (aux x).2.2
     (charges x).1 (charges x).2.1 hh (yl x) (ny x) (zy x) (rnd x).1 (rnd x).2
   unfold tax at pt
   apply ac.zhfirstnew66 dn yn₁
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
  have es:8*d=h ∨ 16*d≤h := by
   by_cases hj:l+3=j
   ·left
    change (2:ℤ)^3*2^l=2^j
    rw[←pow_add,show 3+l=j by omega]
   right
   change (2:ℤ)^4*2^l≤2^j
   rw[←pow_add]
   exact pow_le_pow_right₀ (by decide) (by omega)
  have pt (x:L):=frzhlast70Cost72 (middle_at69 data input x (hp x)) (hp x) j7 (tw x) hb
    (charges x).2.2.1 (charges x).2.2.2 ep es (yl x) (ny x) (zy x) (rnd x).1 (rnd x).2
  unfold tax at pt
  apply ac.zhlastnew66 dn yn₁
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
/-- The order on the denominator is a multiple of 32. Translating by
that order leaves both derivative parity constraints unchanged. -/
private theorem ratio_shift72 {i b v k r e w g a z u n d y:ℤ}
 (p:RatioSite72 i b v k r e w g a z u n d y) :
 RatioSite72 i b v k r e w g a 0 (u-z) n d y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs,shift,three,small,large,tw,yl,ny,node,near⟩:=p
 by_cases zg:z=0
 ·subst z
  rw[sub_zero]
  exact ⟨st,an,zn,gd,zd,ord,lo,cs,shift,three,small,large,tw,yl,ny,node,near⟩
 rcases cs with cc|cc
 ·have g0:=cc.1
  norm_num at zd ord
  refine ⟨st,an,le_rfl,gd,dvd_zero _,?_,?_,.inl cc,shift,three,small,large,?_,?_,?_,node,?_⟩
  ·norm_num
   clear * - ord
   omega
  ·clear * - zd lo;omega
  ·clear * - zd tw;omega
  ·clear * - zd yl;omega
  ·intro _ _ gp;exact False.elim ((ne_of_gt gp) g0)
  ·intro gp;exact False.elim ((ne_of_gt gp) g0)
 ·exact False.elim (zg cc.2.1)

private theorem ratio_cap72 {x:ℕ→ℚ} {z:ℚ} {i b v k t e w g a z0 c d y sp:ℤ}
  (ac:Account x z i b v k t e w g a z0 c) (zn:0≤z)
  (dn:d≤0) (dy:y≤0) (hsp:(sp:ℚ)=x 23)
  (add:∀ kk rr ee ww gg ii bb vv ff yy aa cc pp:ℤ,
    (∀ i b v k r e w g a t u n D y:ℤ, RatioSite72 i b v k r e w g a t u n D y →
     0≤kk*k+rr*r+ee*e+ww*w+gg*g+ii*i+bb*b+vv*v+ff*D+yy*y+aa*a+cc*(g-g%64)+
       pp*(if g=0 then 0 else max 0 (2*r-w+2*i-4*v))) →
    0≤kk*k+rr*(2*t+e)+ee*e+ww*(g-w)+gg*g+ii*i+bb*b+vv*v+ff*d+yy*y+aa*a+cc*c+pp*sp) :
  RatioCap72 x z:=by
 intro kk rr ee ww gg ii bb vv ff yy aa zz cc pp hi hf hy hc rate
 have hzz:0≤zz:=by
  have zero:RatioSite72 0 0 0 0 0 0 0 0 0 32 32 0 0 0:=by
   constructor
   ·constructor <;> norm_num
   all_goals norm_num
  have q:=rate _ _ _ _ _ _ _ _ _ _ _ _ _ _ zero
  norm_num at q
  linarith only[q]
 have pay:=add kk rr ee ww gg ii bb vv ff yy aa cc pp (by
  intro i b v k r e w g a t u n D y s
  simpa only[mul_zero,add_zero] using rate _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ratio_shift72 s))
 have pay' := Int.cast_le (R:=ℚ).mpr pay
 push_cast at pay'
 have ci:0≤(ii:ℚ):=by exact_mod_cast hi
 have cf:0≤(ff:ℚ):=by exact_mod_cast hf
 have cy:0≤(yy:ℚ):=by exact_mod_cast hy
 have cc':0≤(cc:ℚ):=by exact_mod_cast hc
 have cz:0≤(zz:ℚ):=by exact_mod_cast hzz
 have dn':(d:ℚ)≤0:=by exact_mod_cast dn
 have dy':(y:ℚ)≤0:=by exact_mod_cast dy
 have eqk:(k:ℚ)=x 10/2:=by linarith only[ac.ik]
 have eqc:(c:ℚ)≤(x 18-x 19)/2+yDegree x/4:=by linarith only[ac.ic]
 rw[eqk,ac.ir,ac.ie,ac.iw,ac.ig,ac.ib,ac.iv,ac.ia,hsp] at pay'
 linarith only [pay',mul_le_mul_of_nonneg_left ac.ii ci,mul_le_mul_of_nonneg_left eqc cc',
   mul_nonneg cz zn,mul_nonpos_of_nonneg_of_nonpos cf dn',mul_nonpos_of_nonneg_of_nonpos cy dy']

private theorem ratio_account69 {x:ℕ→ℚ} {z:ℚ} {i b v k t e w g a z0 c d y sp zh:ℤ}
  {db dp dt cash:ℕ} (ac:Account x z i b v k t e w g a z0 c)
  (dn:d≤0) (dy:y≤0)
  (pa:721*(db:ℤ)+373*dp ≤ 443*k+294*(2*t+e)-115*e-128*(g-w)-311*g+900*i-328*b-891*v+179*d+132*y)
  (pb:0 ≤ 1729*k+1271*(2*t+e)-1226*e-813*(g-w)-887*g+6000*i-2073*b-6000*v+45*d+842*y)
  (pc:0 ≤ 1828*k+1172*(2*t+e)-455*e-514*(g-w)-1272*g+6000*i-2179*b-6000*v+717*d+555*y)
  (pd:8700*(db:ℤ)+4850*dp ≤ 3002*k+1925*(2*t+e)-751*e-847*(g-w)-2088*g+6000*i-956*b-5999*v+1174*d+914*y)
  (pe:0 ≤ 2125*k+2119*(2*t+e)-2114*e-1311*(g-w)-1064*g+3474*i-25*b-1509*v+5*d+1060*y)
  (pf:0 ≤ 4*k+(2*t+e)-e-(g-w)-2*g+12*i-4*v+2*y+2*sp)
  (hsp:(sp:ℚ)=x 23) (dz:zh≤0) (cap:RatioCap72 x z)
  (pg:106*(db:ℤ)+62*dp-49*dt ≤ 38*k+24*(2*t+e)-10*e-6*(g-w)-32*g+75*i-75*v+13*d+5*y+15*zh ∨
    908*(db:ℤ)+481*dp+41*dt ≤ 359*k+122*(2*t+e)-43*e-68*(g-w)-219*g+662*i-160*b-578*v+79*d+140*y ∧
    908*(db:ℤ)+481*dp+41*dt+10*(2*k-(g-w)-5*db-2*dp+dt-4*v-3*i) ≤
      2*(cash:ℤ)+359*k+122*(2*t+e)-43*e-68*(g-w)-219*g+662*i-160*b-578*v+79*d+140*y):
  RatioBill69 x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 have dy:=Int.cast_le (R:=ℚ).mpr dy
 have pa:=Int.cast_le (R:=ℚ).mpr pa
 have pb:=Int.cast_le (R:=ℚ).mpr pb
 have pc:=Int.cast_le (R:=ℚ).mpr pc
 have pd:=Int.cast_le (R:=ℚ).mpr pd
 have pe:=Int.cast_le (R:=ℚ).mpr pe
 have pf:=Int.cast_le (R:=ℚ).mpr pf
 push_cast at dn dy pa pb pc pd pe pf
 refine ⟨?_,?_,?_,?_,?_,?_,cap,?_⟩
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pa,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pb,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pc,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pd,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pe,dn,dy]
 ·linarith only[ii,iv,ik,ir,ie,iw,ig,pf,dy,hsp]
 ·have dz:=Int.cast_le (R:=ℚ).mpr dz
  push_cast at dz
  rcases pg with pg|pg
  ·left
   have pg:=Int.cast_le (R:=ℚ).mpr pg
   push_cast at pg
   linarith only[ii,iv,ik,ir,ie,iw,ig,pg,dn,dy,dz]
  ·right
   obtain ⟨old,new⟩ := pg
   have old := Int.cast_le (R:=ℚ).mpr old
   have new := Int.cast_le (R:=ℚ).mpr new
   push_cast at old new
   exact ⟨by linarith only[ii,ib,iv,ik,ir,ie,iw,ig,old,dn,dy],
     by linarith only[ii,ib,iv,ik,ir,ie,iw,ig,new,dn,dy]⟩

private theorem ratio_degree69 {v:K[X]} (vn:v≠0) (S:Finset L)
  (hv:terminalSupport (ext (planeMap v))⊆S) :
  (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[terminal_sum_degree _ S hv,spatialDegree_extend _ _ nz,spatialDegree_algebraMap]

set_option maxHeartbeats 5600000 in
theorem fifth67 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
  (tw:∀x:L,(ord x (ext (A.terminalY B))+ord x f)%4≤1) :
  Bill (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) ∨ Bypass69 A B r:=by
 let y₀:=ext (A.terminalY B)
 let S:=basicSites A B ∪ terminalSupport (rationalDerivative f/f)
 have hp:=at_frame data input 5 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have sp:=z5split67 J e en gPow dPow
 have fn:f≠0:=Z5.nz df
 have mo (x:L):ord x (y₀*f)=ord x y₀+ord x f:=ord_mul x sp.nz fn
 have tw' (x:L):ord x (y₀*f)%4≤1:=by rw[mo];exact tw x
 have ce (x:L):let g:=ord x (ext (planeMap (A.secondG B)));terminalDerivativeCharge 5 J x=g-g%64:=by
  have t:=terminal_power_order 5 J Jn x
  dsimp only at t
  rw[←gPow] at t
  have ce:=t.2.2.1
  have g0:=t.2.1
  clear * - ce g0
  dsimp only
  norm_num at ce g0 ⊢
  omega
 rcases Z5.three71 sp df tw' with ⟨R₀,form⟩|⟨T₀,deg,alt⟩
 ·let M:=y₀*f
  have mn:M≠0:=mul_ne_zero sp.nz fn
  by_cases dz:rationalDerivative M=0
  ·have ac:=account data input 5 J e Jn en gPow dPow df₂ S Finset.subset_union_left
   have dn:=log_sum f fn df S Finset.subset_union_right
   have pt (x:L):=zeroCost72 (hp x) (by decide) (by
    have ht:=tw x
    have ev:ord x (y₀*f)%2≠1:=fun ho=>(rational_derivative_odd_order x mn ho).1 dz
    rw[mo] at ev
    change (ord x y₀+ord x f)%4≤1 at ht
    change (ord x y₀+ord x f)%4=0
    omega)
   left;apply ac.zhnilnew66 dn
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
  let S₅:=S ∪ (terminalSupport (rationalDerivative M) ∪ terminalSupport M)
  have ac:=account data input 5 J e Jn en gPow dPow df₂ S₅
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have dn:=log_sum f fn df S₅ (Finset.subset_union_right.trans Finset.subset_union_left)
  have dy:=Deep66.sum_first mn dz S₅
   (Finset.subset_union_left.trans Finset.subset_union_right)
   (Finset.subset_union_right.trans Finset.subset_union_right)
  have rn:R₀≠0:=by intro z;apply dz;rw[show M=y₀*f from rfl,form,z,zero_pow (by positivity)]
  have pt (x:L):=frzhfirst5Cost72 (middle_at69 data input x (hp x)) (hp x) (tw x) (ce x) (y:=ord x (rationalDerivative M)-ord x M)
   (by
    change -((ord x y₀+ord x f)%2)≤_
    rw[←mo];have lo:=rational_derivative_lower_order x mn dz
    change ord x M-ord x M%2 ≤ ord x (rationalDerivative M) at lo
    change -((ord x M)%2)≤_
    omega)
   (by
    intro _ hi
    have dv:(16:ℤ)∣ord x (rationalDerivative M):=by
     rw[show M=y₀*f from rfl,form,ord_pow x rn,Nat.cast_pow,Nat.cast_ofNat]
     exact dvd_mul_right _ _
    have lo:=rational_derivative_lower_order x mn dz
    change 34≤ord x y₀+ord x f at hi
    change 48≤ord x (rationalDerivative M)-ord x M+ord x y₀+ord x f
    have mm:ord x M=ord x y₀+ord x f:=mo x
    clear * - dv lo hi mm
    omega)
  left;apply ac.zh5plain67 dn dy
  have pay:=Finset.sum_le_sum (s:=S₅) (fun x _ => pt x)
  simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
 let S' := S ∪ terminalSupport T₀
 have ac:=account data input 5 J e Jn en gPow dPow df₂ S'
   (Finset.subset_union_left.trans Finset.subset_union_left)
 have dn:=log_sum f fn df S' (Finset.subset_union_right.trans Finset.subset_union_left)
 have dy:(∑ x∈S',ord x T₀)≤0:=by
  rw[terminal_sum_degree _ S' Finset.subset_union_right]
  exact deg
 have near (x:L) (hu:ord x f=0) (hn:0<ord x (f+1)) (hg:0<ord x (ext (planeMap (A.secondG B)))) :
   Z5.Near y₀ f x:=by
  have t:=hp x
  refine ⟨t.st.en,t.st.eu,?_,hu,hn⟩
  have nn:B.den≠0:=by rw[dPow];exact pow_ne_zero _ en
  dsimp only[y₀]
  rw[z5dy67,ord_pow x (extN5 nn)]
  rcases t.cases with l|r
  ·exact False.elim ((ne_of_gt hg) l.1)
  rw[r.2.1,mul_zero]
 rcases alt with ⟨⟨yl,ny⟩,big,aux,auxdeg,round,roundN⟩|⟨yl,ny⟩
 ·right
  intro cut pole root tn cn pn moved
  right;left
  let S₂:=((S' ∪ terminalSupport aux) ∪ terminalSupport (ext (planeMap root)) ∪ terminalSupport (ext (planeMap cut))) ∪ terminalSupport (ext (planeMap pole))
  have le:S'⊆S₂:=Finset.subset_union_left.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have ac₂:=account data input 5 J e Jn en gPow dPow df₂ S₂
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans le))
  have dn₂:=log_sum f fn df S₂ (Finset.subset_union_right.trans (Finset.subset_union_left.trans le))
  have dy₂:(∑ x∈S₂,ord x T₀)≤0:=by
   rw[terminal_sum_degree _ S₂ (Finset.subset_union_right.trans le)]
   exact deg
  have dz₂:(∑ x∈S₂,ord x aux)≤0:=by
   rw[terminal_sum_degree _ S₂ (Finset.subset_union_right.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)))]
   exact auxdeg
  have ts:=ratio_degree69 tn S₂ (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have cs:=ratio_degree69 cn S₂ (Finset.subset_union_right.trans Finset.subset_union_left)
  have ps:=ratio_degree69 pn S₂ Finset.subset_union_right
  have hw:=flex_frame false data input 5 0 (by decide) (by decide) (by simp) J e Jn en gPow dPow f df hf
  let rLocal73 := r
  have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let e:=ord x (ext (A.terminalY B))
    let r:=2*ord x (ext (A.terminalD B))+e
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=squarePolarAllowance D x
    let b:=orderOneCredit D x
    let v:=alphaThreeCredit D x
    let d:=ord x (rationalDerivative f/f)
    let y:=ord x T₀
    let zh:=ord x aux
    721*ord x (ext (planeMap cut))+373*ord x (ext (planeMap pole)) ≤
      443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*d+132*y ∧
    0 ≤ 1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*d+842*y ∧
    0 ≤ 1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*d+555*y ∧
    8700*ord x (ext (planeMap cut))+4850*ord x (ext (planeMap pole)) ≤
      3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*d+914*y ∧
    0 ≤ 2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*d+1060*y ∧
    0 ≤ 4*k+r-e-w-2*g+12*i-4*v+2*y+2*credit71 A B x ∧
    (big=false → 106*ord x (ext (planeMap cut))+62*ord x (ext (planeMap pole))-49*ord x (ext (planeMap root)) ≤ 38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*d+5*y+15*zh) ∧
    (big=true → 908*ord x (ext (planeMap cut))+481*ord x (ext (planeMap pole))+41*ord x (ext (planeMap root)) ≤ 359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*d+140*y) ∧
    (big=true → 908*ord x (ext (planeMap cut))+481*ord x (ext (planeMap pole))+41*ord x (ext (planeMap root))+
      10*(2*k-w-5*ord x (ext (planeMap cut))-2*ord x (ext (planeMap pole))+ord x (ext (planeMap root))-4*v-3*i)
      ≤ 2*(due73 A B rLocal73 cut pole x:ℤ)+359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*d+140*y):=by
   obtain ⟨kind,site⟩:=exists_terminalSiteAt D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x site
   obtain ⟨_,ai,av⟩:=site.site_values
   have ft:=hp x
   have node:=(thin_at69 data input x (hw x)).node
   rw[ai,av] at ft
   rw[ai] at node
   dsimp only
   rw[ai,av]
   have bz:kind=.zero → orderOneCredit D x=0:=by
    intro eq
    have st:TerminalSiteAt D x .zero:=eq ▸ site
    exact zero_site47 st
   have nn:0≤ord x (ext (planeMap cut)):=by
    rw[extended_polynomial_order];exact Int.natCast_nonneg _
   have low:=yl x
   rw[mo] at low
   have hm:=moved data x m kind site pr
   have mid:=middle_at69 data input x (hp x)
   rw[ai,av] at mid
   have pt0:=ratio_point69 pr hm ft bz nn (tw x) low
   have pt1:=pt0 (fun hu hn hg=>⟨Z5.near_D df x hu,
      ny x (near x hu hn hg) _ (hp x).gd⟩) node
   have pt2:=ratio_toll70 pr hm ft bz nn (tw x) low (fun hu hn hg=>⟨Z5.near_D df x hu,
      ny x (near x hu hn hg) _ (hp x).gd⟩) node mid (ratio_near70 data x df hf pr)
   have zr:=round x
   rw[mo] at zr
   have pt3:=ratio_toll71 pr hm ft bz nn (tw x) low (fun hu hn hg=>⟨Z5.near_D df x hu,
      ny x (near x hu hn hg) _ (hp x).gd⟩) node mid (ratio_near70 data x df hf pr)
      (big:=big) (zh:=ord x aux) zr (fun hu hn hg=>roundN x (near x hu hn hg))
   have pt4:=ratio_toll73 (Int.natCast_nonneg (due73 A B r cut pole x))
      (due_of_mark73 data input site pr cut pole) pr hm ft bz nn (tw x) low
      (fun hu hn hg=>⟨Z5.near_D df x hu,ny x (near x hu hn hg) _ (hp x).gd⟩) node mid
      (ratio_near70 data x df hf pr) (big:=big) (zh:=ord x aux) zr
      (fun hu hn hg=>roundN x (near x hu hn hg))
   refine ⟨pt1.1,pt1.2.1,pt1.2.2,pt2.1,pt2.2,?_,pt3.1,pt3.2,pt4.2⟩
   unfold credit71
   rw[ai,av]
   exact ratio_spare71 ft (tw x) low (fun hu hn hg=>⟨Z5.near_D df x hu,
     ny x (near x hu hn hg) _ (hp x).gd⟩) node
  have pa:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).1)
  have pb:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.1)
  have pc:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.1)
  have pd:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.2.1)
  have pe:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.2.2.1)
  have pf:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.2.2.2.1)
  have sg:terminalSupport (ext (planeMap (A.secondG B)))⊆S₂:=by
   intro x hx
   apply le
   simp only [S',S,basicSites,Finset.mem_union,hx,true_or]
  have paid:=sum_credit71 A B S₂ sg
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pa pb pc pd pe pf
  rw[paid] at pf
  refine ratio_account69 ac₂ dn₂ dy₂ pa pb pc pd pe pf rfl dz₂ ?_ ?_
  ·refine ratio_cap72 ac₂ (by positivity) dn₂ dy₂ (sp:=total71 A B) rfl ?_
   intro kk rr ee ww gg ii bb vv ff yy aa cc pp rate
   have extra (x:L) :
      let k:=ord x (ext A.terminalK)
      let e:=ord x (ext (A.terminalY B))
      let r:=2*ord x (ext (A.terminalD B))+e
      let g:=ord x (ext (planeMap (A.secondG B)))
      let w:=g-ord x (ext R)
      let i:=squarePolarAllowance D x
      let b:=orderOneCredit D x
      let v:=alphaThreeCredit D x
      let d:=ord x (rationalDerivative f/f)
      let y:=ord x T₀
      let a:=ord x (ext (planeMap (D.gj 2)))
      0≤kk*k+rr*r+ee*e+ww*w+gg*g+ii*i+bb*b+vv*v+ff*d+yy*y+aa*a+
        cc*terminalDerivativeCharge 5 J x+pp*credit71 A B x:=by
    obtain ⟨kind,site⟩:=exists_terminalSiteAt D input.cap x
    obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
      input.Tn input.norm input.width input.cap input.primitive x site
    obtain ⟨_,ai,av⟩:=site.site_values
    have ft:=hp x
    have node:=(thin_at69 data input x (hw x)).node
    have mid:=middle_at69 data input x (hp x)
    rw[ai,av] at ft mid
    rw[ai] at node
    have low:=yl x
    rw[mo] at low
    have cb:=pr.middle_lower
    have ha:=pr.leading_nonneg
    have strong:=ratio_near70 data x df hf pr 0 (by clear * - ha;omega) (by clear * - cb;omega)
    dsimp only
    unfold credit71 spare71
    rw[ai,av,ce x]
    exact rate _ _ _ _ _ _ _ _ _ _ _ _ _ _
     ⟨ft.st,ft.an,ft.zn,ft.gd,ft.zd,ft.ord,ft.lo,ft.cases,mid.shift,mid.three,mid.small,mid.large,
      tw x,low,fun hu hn hg=>⟨Z5.near_D df x hu,ny x (near x hu hn hg) _ (hp x).gd⟩,node,strong⟩
   have sum:=Finset.sum_le_sum (s:=S₂) (fun x _ => extra x)
   simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,paid] using sum
  cases hb:big
  ·left
   have pg:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.2.2.2.2.1 hb)
   simpa only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps,ts] using pg
  ·right
   constructor
   ·have pg:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.2.2.2.2.2.1 hb)
    simpa only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps,ts] using pg
   ·have pg:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.2.2.2.2.2.2 hb)
    simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps,ts] at pg
    have earned : (∑x∈S₂,(due73 A B r cut pole x:ℤ)) ≤ (cash73 A B r cut pole:ℤ) := by
      exact_mod_cast due_sum73 A B r cut pole S₂
    linarith only [pg,earned]
 ·have pt (x:L):=z5_log67 (middle_at69 data input x (hp x)) (hp x) (tw x) (y:=ord x T₀)
    (by have t:=yl x;rw[mo] at t;exact t)
    (Z5.near_odd69 df x) (Z5.near_D df x)
    (fun hu hn hg=>ny x (near x hu hn hg))
  left;apply ac.zh5log67 dn dy
  have pay:=Finset.sum_le_sum (s:=S') (fun x _ => pt x)
  simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
theorem high_all (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0)
  (j4:4≤j) (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0)) :
  Bill (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) ∨ Bypass69 A B r:=by
 let y:=(alphaY (C A.eta) B.num B.den).map jK
 let a:=(jK A.eta)^2
 let P:=mpol y f
 let S:=(basicSites A B ∪ terminalSupport (rationalDerivative f/f)) ∪ P.roots.toFinset
 have ac:=account data input j J e Jn en gPow dPow df₂ S
   (Finset.subset_union_left.trans Finset.subset_union_left)
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=log_sum f fn df S (Finset.subset_union_right.trans Finset.subset_union_left)
 have hp:=at_frame data input j 0 (by omega) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have yn:y≠0 :=
  (Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr (alphaY_separable (c:=C A.eta) B.coprime).ne_zero
 have ty:twist a y=0:=by
  have hh:y=alphaY (C (jK A.eta)) (B.num.map jK) (B.den.map jK):=by
   simp only[y,alphaY,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C]
  rw[hh];exact tw_Y _ _ _
 have ey (x:L):ord x (ext (A.terminalY B))=(y.rootMultiplicity x:ℤ) :=
  extended_polynomial_order _ _
 by_cases zero:twist a P=0
 ·have tw (x:L):(ord x (ext (A.terminalY B))+ord x f)%4≤1:=by
   rw[ey];exact (tw_local yn fn x a).1 zero
  obtain jh|jh|jh : j=4∨j=5∨6≤j:=by omega
  ·subst j
   have ce (x:L):let g:=ord x (ext (planeMap (A.secondG B)));terminalDerivativeCharge 4 J x=g-g%32:=by
    have t:=terminal_power_order 4 J Jn x
    dsimp only at t
    rw[←gPow] at t
    have ce:=t.2.2.1
    have g0:=t.2.1
    clear * - ce g0
    dsimp only
    norm_num at ce g0 ⊢
    omega
   have pt (x:L):=frzh4new66 (hp x) (tw x) (ce x)
   left;apply ac.zh4new66 dn
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
  ·subst j
   exact fifth67 data input J e Jn en gPow dPow df₂ f df hf tw
  left;exact zero_high66 data input j J e Jn en gPow dPow df₂ jh f df hf tw
 ·have pt (x:L):=ordinaryCost72 (middle_at69 data input x (hp x)) (hp x) j4 ((tw_local yn fn x a).2 zero).1
    (by rw[ey];exact ((tw_local yn fn x a).2 zero).2)
    (by rw[ey];intro hu;exact tw_near yn fn (add_one df) x a hu ty zero)
  have yn':(∑x∈S,twcost a P x)≤0:=tw_sum a P S Finset.subset_union_right
  left;apply ac.uhstd63 dn yn'
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
end
section
theorem third_all (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^1)):Bill (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
 let m:=hasseR (J.map jK) (e.map jK) (ratModel f).num (ratModel f).denom
 let S:=((basicSites A B ∪ ((alphaY (C A.eta) B.num B.den).map (algebraMap K L)).roots.toFinset) ∪ terminalSupport (rationalDerivative f/f)) ∪
  (terminalSupport m ∪ terminalSupport f)
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S
  ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ)≤2 by decide)
  (log_sum f fn df S (Finset.subset_union_right.trans Finset.subset_union_left))
 have hp:=at_frame data input 3 1 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));terminalDerivativeCharge 3 J x=g-g%16:=charge_at 3 (by decide) J Jn gPow x
 have gm (x:L):ord x (ext (planeMap (A.secondG B)))=8*((J.map jK).rootMultiplicity x:ℤ):=by
  rw[gPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne Jn)),extended_polynomial_order];rfl
 have em (x:L):ord x (ext (planeMap B.den))=8*((e.map jK).rootMultiplicity x:ℤ):=by
  rw[dPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne en)),extended_polynomial_order];rfl
 have aux (x:L):=hpass x (J.map jK) (e.map jK)
   ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
   ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en) f fn df _ _ (gm x) (em x)
 by_cases mz:m=0
 ·rcases asym_cases70 input J e Jn en gPow dPow S with high|fee
  ·have nn (x:L):0≤e8Credit64 D x:=by unfold e8Credit64;split <;> decide
   have rise (x:L) (gh:ord x (ext (planeMap (A.secondG B)))=8) (eh:ord x (ext (planeMap B.den))=0)
       (div:ord x f%4=0):2≤ord x (rationalDerivative f/f):=by
    obtain ⟨pn,qn,cop,ofr,lr,_⟩:=ratModel_root_relations f fn
    obtain ⟨wn,wo⟩:=lr df
    have gj:(J.map jK).rootMultiplicity x=1:=by have :=gm x;clear * - this gh;omega
    have ge:(e.map jK).rootMultiplicity x=0:=by have :=em x;clear * - this eh;omega
    rw[wo,ofr]
    rw[ofr] at div
    exact B6430Wall1Hasse2.flat_four71 x
     ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
     ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en)
     pn qn cop wn mz gj ge (Int.dvd_iff_emod_eq_zero.mpr div)
   have flat (x:L) (gg:ord x (ext (planeMap (A.secondG B)))=8)
       (gz:ord x (ext (planeMap B.den))=0) (pos:0<ord x f) : ord x f%4≤1:=by
    obtain ⟨pn,qn,cop,ofr,_⟩:=ratModel_root_relations f fn
    have gj:(J.map jK).rootMultiplicity x=1:=by have h:=gm x;clear * - h gg;omega
    have ge:(e.map jK).rootMultiplicity x=0:=by have h:=em x;clear * - h gz;omega
    rw[ofr] at pos ⊢
    by_contra! h
    exact B6430Wall1Hasse2.hasse_R_ne_zero_simple_J_mod23 x
     ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
     ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en)
     pn qn cop gj ge pos (by clear * - h;omega) mz
   have weak:=flex_frame false data input 3 1 (by decide) (by decide) (by simp) J e Jn en gPow dPow f df hf
   have tag (x:L):=thin_at69 data input x (weak x)
   have ep:0≤terminalCoordinates A B r 7:=by
    change 0≤((Finset.univ.filter fun i:BinaryIRSProfile.Index => D.k i=2 ∧
     D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).card:ℚ)
    positivity
   apply ac.z3high67 dn high.1 high.2 ep (creditSum64 (A:=A) (B:=B) (r:=r) S)
   ·have pt (x:L):=frz3thin72Cost72 (polar_at67 data input x) (source_zero68 (hp x) (source_at_zero67 data input x)) (middle_at69 data input x (hp x)) (hp x) ((aux x).2 mz) (rise x) (nn x) (sourceCredit64 data input x) (flat x) (threeLeading68 data input x) (tag x).node (tag x).width
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
    exact pay
   ·have pt (x:L):=frz3head72Cost72 (polar_at67 data input x) (source_zero68 (hp x) (source_at_zero67 data input x)) (middle_at69 data input x (hp x)) (hp x) ((aux x).2 mz) (rise x) (nn x) (sourceCredit64 data input x) (flat x) (threeLeading68 data input x) (tag x).node (tag x).width
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
    exact pay
   ·have pt (x:L):=frz3wide72Cost72 (polar_at67 data input x) (source_zero68 (hp x) (source_at_zero67 data input x)) (middle_at69 data input x (hp x)) (hp x) ((aux x).2 mz) (rise x) (nn x) (sourceCredit64 data input x) (flat x) (threeLeading68 data input x) (tag x).node (tag x).width
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
    exact pay
  ·have pt (x:L):=frz3low67Cost72 (middle_at69 data input x (hp x)) (polar_at67 data input x) (source_zero68 (hp x) (source_at_zero67 data input x)) (hp x) ((aux x).2 mz)
   apply ac.z3low67 dn fee
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
   exact pay
 have cp:=native_hasseR_global_divisor_cap A B 3 J e Jn gPow dPow f fn mz S
  (Finset.subset_union_left.trans Finset.subset_union_right)
  (Finset.subset_union_right.trans Finset.subset_union_right)
 have ym:(32:ℚ)*((∑x∈S,ord x m-∑x∈S,|ord x f|:ℤ):ℚ) ≤
    4*(terminalCoordinates A B r 18-terminalCoordinates A B r 19)+yDegree (terminalCoordinates A B r):=by
  have h:=Int.cast_le (R:=ℚ).mpr cp
  rw[Finset.sum_sub_distrib] at h
  push_cast at h ⊢
  rw[denominator_coordinate (A:=A) (B:=B) (r:=r),source_coordinate (A:=A) (B:=B) (r:=r)] at h
  unfold m
  linarith only[h]
 have extra (x:L) (gz:ord x (ext (planeMap (A.secondG B)))=0) (hu:ord x f%4=3) :
     -1≤ord x m-|ord x f|:=by
  obtain ⟨pn,qn,cop,ofr,_⟩:=ratModel_root_relations f fn
  have gj:(J.map jK).rootMultiplicity x=0:=by have :=gm x;clear * - this gz;omega
  rw[ofr] at hu ⊢
  exact B6430Wall1Hasse2.hasse_h_mod_three70 x
   ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn) pn qn cop mz gj hu
 by_cases high:59920≤yDegree (terminalCoordinates A B r)
 ·have pt (x:L):=fru3hi70Cost72 (polar_at67 data input x) (source_zero68 (hp x) (source_at_zero67 data input x)) (middle_at69 data input x (hp x)) (hp x) ((aux x).1 mz) (extra x)
  apply ac.u3hi63 dn ym high
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have fee:=(eight_cases63 input J e Jn en gPow dPow S).resolve_left high
  have pt (x:L):=fru3lo70Cost72 (polar_at67 data input x) (source_zero68 (hp x) (source_at_zero67 data input x)) (middle_at69 data input x (hp x)) (hp x) ((aux x).1 mz) (extra x)
  apply ac.u3lo63 dn ym fee (le_of_not_ge high)
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
theorem alternatives (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0) (guard:offGuard72 (terminalCoordinates A B r) (offGrid72 D).card) :
  (Bill (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) ∨ Bypass69 A B r) ∨
    (4≤j∧∃ f:EL,rho data=f^(2^(j-2))):=by
 by_cases low:j≤1
 ·left;exact .inl (small_all data input j J e Jn en gPow dPow df₂ (.inl low))
 by_cases mid:j=2
 ·subst j
  left;left
  by_cases z:rationalDerivative (rho data)=0
  ·exact small_all data input 2 J e Jn en gPow dPow df₂
    (.inr ⟨rfl,(rational_derivative_eq_zero_iff_square _).mp z⟩)
  exact sum_f2 data input J e Jn en gPow dPow df₂ _ z (by simp)
 have j3:3≤j:=by omega
 rcases rho_power_split data j j3 with h|h|⟨l,hl,f,fd,hf⟩
 ·obtain ⟨rfl,f,hf⟩:=h
  left;left
  by_cases der:rationalDerivative f=0
  ·obtain ⟨g,hg⟩:=(rational_derivative_eq_zero_iff_square _).mp der
   exact sum_d8 data input J e Jn en gPow dPow df₂ g (by rw[hf,hg,←pow_mul])
  exact sum_e8 data input J e Jn en gPow dPow df₂ f der hf guard
 ·exact .inr h
 left
 by_cases l0:l=0
 ·subst l
  by_cases h:j=3
  ·subst j;left;exact sum_f3 data input J e Jn en gPow dPow df₂ f fd hf
  exact high_all data input j J e Jn en gPow dPow df₂ (by omega) f fd hf
 rcases hl with ok|⟨rfl,rfl⟩
 ·exact sum_ll data input j J e Jn en gPow dPow df₂ l (by omega) ok f fd hf
 left;exact third_all data input J e Jn en gPow dPow df₂ f fd hf
