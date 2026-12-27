import ProximityPrize.SubmissionBinaryLower.RatioPoint69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
open AlphaTerminalLog6430
theorem ratio_spare71 {i b v k r e w g a z u n D y:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (yl: -2*((e+u)%2) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D-8 ≤ y ∧ (g-2*e ≤ y ∨ 2*D-g+2*e ≤ y))
 (no:0<g → i≤e) :
 0 ≤ 4*k+r-e-w-2*g+12*i-4*b-8*v+2*y+2*spare71 i v r w g:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,parts⟩:=ft
 norm_num at parts gd zd ord
 rcases parts with ⟨zero,wi,neg,three,d⟩|⟨positive,eq,ve,pp⟩
 ·rw[spare71,if_pos zero]
  have re:0≤r-e:=by omega
  by_cases h:v=1
  ·specialize three h
   have hp:(e+u)%2=(k+w)%2:=by clear * - ord zd er;omega
   by_cases h0:w=0
   ·by_cases h2:k=2<;>omega
   omega
  have v0:v=0:=by omega
  have hp:(e+u)%2=(k+w)%2:=by clear * - ord zd er;omega
  clear * - v0 zero wi neg hp ii bi bn ki so re rn eu yl er
  by_cases high:0 < i
  ·omega
  have hi:i=0:=by omega
  subst i
  by_cases t:k≤1
  ·by_cases h:k≤0
   ·by_cases h1:w<0
    ·specialize neg h1;omega
    have kw:k=0∧w=0:=by omega
    omega
   have k1:k=1:=by omega
   subst k
   by_cases h1:w=1<;>omega
  omega
 have pos:0<g:=by omega
 have save:2*r-w+2*i-4*v≤spare71 i v r w g:=by
  rw[spare71,if_neg (ne_of_gt pos)];exact le_max_right _ _
 have small:=no pos
 rcases pp with ⟨gr,c,d,w1,w2⟩|⟨kr,gd1,vr,hu,hn,alt⟩|⟨wr,wl,ww,va⟩
 ·omega
 ·obtain ⟨nd,dy,ny'⟩:=ny hu hn pos
  have he0:e≤r:=by omega
  have kk:0≤k:=by omega
  by_cases hv:v=1
  ·specialize ve hv
   specialize vr hv
   by_cases hi:5≤k
   ·omega
   have kb:k≤4:=by omega
   interval_cases k <;> omega
  have h0:v=0:=by omega
  have rb:r≤3*k+3*i-b:=by omega
  rcases ny' with cut|cut
  ·by_cases hi:k=0
   ·by_cases hi2:i=0 <;> omega
   omega
  omega
 have re:0≤r-e:=by omega
 have lo':e+u=4*((e+u)/4)+(e+u)%2:=by clear * - tw;omega
 by_cases h:0 < i
 ·omega
 have hi:i=0:=by omega
 by_cases h:v=1
 ·specialize va h
  omega
 have hv:v=0:=by omega
 have hb:b=0:=by omega
 subst i v z b
 let δ:=2*k-w
 let h':=2*r-w
 have key:0≤δ∧0≤h'∧2*(e+u)=6*e+8*((r-e)/2)+δ-3*h':=by
  unfold δ h'
  clear * - er ord so bn wl
  omega
 have pe: e+4*((e+u)%2)≤a+2*δ+2*h':=by
  clear * - key en eu an lo'
  by_cases stop:3≤δ+h'
  ·omega
  interval_cases e <;> omega
 unfold δ h' at pe
 clear * - pe save wr yl
 omega
end ProximityPrize.SubmissionBinaryLower.T60
