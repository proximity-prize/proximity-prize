import ProximityPrize.SubmissionBinaryLower.Mid72
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
set_option Elab.async false
set_option linter.all false
section ProofsTFrame70
set_option maxHeartbeats 1200000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube
theorem EgW {j l:ℕ} (lj:l+2<=j) (hl:4<=j) {i b k r e w g a z u n D t y F c m h AHl:ℤ}
  (s:uuC i a h t y F g e c m k w r)
  (AFp:0<=b/\ b<=i)
  (so:b-3*i<=2*k-w)
  (gd:(2:ℤ)^j∣g) (zd:(2:ℤ)^j∣z) (gn:0<=g) (zn:0<=z)
  (WU:0<g ->z=0) (fd:0<=AHl)
  (ho:(2:ℤ)^l*u=z+k-r+w) (lo:-(u%2)<=D)
  (Wu:0<g ->c<g ->0<a+2*g-w-r ->
    u=0/\ n-n%2<=D/\ min (a+2*g-w-r) (g+AHl-c)<=(2:ℤ)^l*n):
  Frame j l i b 0 k r e w g a z u n D/\
  (g=0 ->i=1\/(0:ℤ)=1 ->e=0)/\ (g=0 ->r=1 ->w=1 ->k<=1):=by
 have il:=s.low
 have el:=s.src
 have ⟨rn,kn,_⟩:=s.basic gn
 have st:YC i b 0 k r e w:=⟨by omega,AFp.2,AFp.1,le_rfl,by omega,
  by omega,by omega,s.AE6,rn,kn,by omega⟩
 have sh (hg:g=0) (hr:r=1) (hw:w=1):k<=1:=by
  have:=(s.CWt hg).2.1
  have:=s.AE6
  omega
 have node (hg:g=0) (hv:i=1\/(0:ℤ)=1):e=0:=s.zero hg (hv.resolve_right (by decide))
 refine ⟨?_,node,sh⟩
 have hh:0<(2:ℤ)^l:=by positivity
 have h2:(2:ℤ)*2^l∣2^j:=by
  rw[mul_comm,<-pow_succ]
  exact pow_dvd_pow _ (by omega)
 refine ⟨st,s.ADK,zn,gd,zd,ho,lo,?_⟩
 simp only[cond_true,show (0:ℤ)≠1 by decide,false_implies,true_and,and_true,mul_zero,sub_zero]
 by_cases gz:g=0
 .obtain ⟨wi,_,ww⟩:=s.CWt gz
  exact Or.inl ⟨gz,wi,ww,H9v hh (h2.trans zd)
    (by linarith only[ho]:(2:ℤ)^l*u=z+(k-r+w)) lo⟩
 have gp:0<g:=by omega
 have g8:4*(2:ℤ)^l<=g:=by
  apply Int.le_of_dvd gp
  have eq:(4:ℤ)*2^l=2^(l+2):=by rw[pow_add];ring
  rw[eq]
  exact dvd_trans (pow_dvd_pow _ lj) gd
 have gg:16<=g:=Int.le_of_dvd gp ((pow_dvd_pow (2:ℤ) (show 4<=j by omega)).trans gd)
 have z0:=WU gp
 right
 refine ⟨by omega,z0,?_⟩
 by_cases X4:g<=c
 .have ⟨fr,fw⟩:=s.DFc gp X4
  left
  exact ⟨by omega,.inr (by omega),.inl (by omega),.inl (by omega),by omega⟩
 have cg:c<g:=by omega
 have al:=s.ADK
 by_cases lf:0<a+2*g-w-r
 .have ⟨un,nd,pm⟩:=Wu gp cg lf
  rw[un,mul_zero] at ho
  have kw:k=r-w:=by omega
  have cp:=s.poly
  have cr:2*c<=r+i:=by have:=s.KX;have:=s.first;omega
  by_cases Yw:2*g<=w+r
  .by_cases lr:w<=r
   .left
    exact ⟨by omega,.inl Yw,.inr Yw,.inl (by omega),by omega⟩
   have m1:=s.D1q gp cg kw
   have h1:w<=r+i:=by omega
   left
   exact ⟨by omega,.inl Yw,.inr Yw,.inl h1,by omega⟩
  have bd:g-(2:ℤ)^l*D<=r+i:=by
   by_cases ok:g<=r+i
   .have hz:0<=D:=by rw[un] at lo;omega
    have:=mul_nonneg hh.le hz
    omega
   have bound:w-g+(2:ℤ)^l<=i:=by omega
   exact ICu hh (h2.trans gd) cr cp fd al bound
    (mul_le_mul_of_nonneg_left nd hh.le) pm
  have pn:0<n:=by
   by_contra! hn
   exact (not_le_of_gt (lt_min lf (by omega))) (pm.trans (mul_nonpos_of_nonneg_of_nonpos hh.le hn))
  right;left
  refine ⟨kw,bd,un,pn,?_⟩
  rcases min_le_iff.mp pm with x|x
  .exact .inl (by omega)
  .exact .inr (by omega)
 by_cases rw:r<w
 .right;right
  simpa only[show (0:ℤ)≠1 by decide,false_implies,and_true,mul_zero,sub_zero] using s.EYD (by omega) cg (by omega) rw
 left
 exact ⟨by omega,.inl (by omega),.inr (by omega),.inl (by omega),by omega⟩
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTFrame70
section ProofsTMoveShape69
set_option maxHeartbeats 1200000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube
theorem SRT {i b k r e w g a z u n D t y F c m h AHl:ℤ}
  (s:uuC i a h t y F g e c m k w r)
  (AFp:0<=b/\ b<=i)
  (so:b-3*i<=2*k-w)
  (gd:(2:ℤ)^9∣g) (zd:(2:ℤ)^9∣z) (gn:0<=g) (zn:0<=z)
  (WU:0<g ->z=0) (fd:0<=AHl)
  (ho:64*u=z+k-r+w) (lo:-(u%2)<=D)
  (Wu:0<g ->c<g ->0<a+2*g-w-r ->
    u=0/\ n-n%2<=D/\ min (a+2*g-w-r) (g+AHl-c)<=64*n):
  0<=53*k+53*r-106*e-10*w-53*g+63*i+0*b+53*(64*D)+142*(if 0<g then e else 0):=by
 have il:=s.low
 have el:=s.src
 have ⟨rn,kn,_⟩:=s.basic gn
 have st:YC i b 0 k r e w:=⟨by omega,AFp.2,AFp.1,le_rfl,by omega,
  by omega,by omega,s.AE6,rn,kn,by omega⟩
 have sh (hg:g=0) (hr:r=1) (hw:w=1):k<=1:=by
  have:=(s.CWt hg).2.1
  have:=s.AE6
  omega
 have node (hg:g=0) (hv:i=1\/(0:ℤ)=1):e=0:=s.zero hg (hv.resolve_right (by decide))
 suffices fm:Frame 9 6 i b 0 k r e w g a z u n D by
  have KX:=Mym node sh fm (by decide) (by decide) (by decide) (by decide) rfl
  norm_num at KX
  simpa using KX
 refine ⟨st,s.ADK,zn,gd,zd,by norm_num;exact ho,lo,?_⟩
 norm_num
 by_cases gz:g=0
 .obtain ⟨wi,_,ww⟩:=s.CWt gz
  left
  refine ⟨gz,wi,ww,?_⟩
  have away:=H9v (show (0:ℤ)<64 by decide) (show 2*64∣z from dvd_trans (by decide:(2:ℤ)*64∣2^9) zd)
   (by linarith only[ho]:64*u=z+(k-r+w)) lo
  clear * - away
  omega
 have gp:0<g:=by omega
 have K2:512<=g:=Int.le_of_dvd gp gd
 have z0:=WU gp
 right
 refine ⟨by omega,z0,?_⟩
 by_cases X4:g<=c
 .have ⟨fr,fw⟩:=s.DFc gp X4
  left
  exact ⟨by omega,.inr (by omega),.inl (by omega),.inl (by omega),by omega⟩
 have cg:c<g:=by omega
 have al:=s.ADK
 by_cases lf:0<a+2*g-w-r
 .have ⟨un,nd,pm⟩:=Wu gp cg lf
  have kw:k=r-w:=by omega
  have cp:=s.poly
  have cr:2*c<=r+i:=by have:=s.KX;have:=s.first;omega
  by_cases Yw:2*g<=w+r
  .by_cases lr:w<=r
   .left
    exact ⟨by omega,.inl Yw,.inr Yw,.inl (by omega),by omega⟩
   have m1:=s.D1q gp cg kw
   have h1:w<=r+i:=by omega
   left
   exact ⟨by omega,.inl Yw,.inr Yw,.inl h1,by omega⟩
  have bound:w-g+64<=i:=by omega
  have bd:=ICu (show (0:ℤ)<64 by decide)
   (dvd_trans (show (2:ℤ)*64∣2^9 by decide) gd) cr cp fd al bound
   (mul_le_mul_of_nonneg_left nd (show (0:ℤ)<=64 by decide)) pm
  right;left
  refine ⟨kw,by omega,un,by omega,?_⟩
  rcases min_le_iff.mp pm with x|x
  .exact .inl (by omega)
  .exact .inr (by omega)
 by_cases rw:r<w
 .right;right
  exact s.EYD (by omega) cg (by omega) rw
 left
 exact ⟨by omega,.inl (by omega),.inr (by omega),.inl (by omega),by omega⟩
theorem SRU {i b k r e w g a z u n D t y F c m h AHl:ℤ}
  (s:uuC i a h t y F g e c m k w r)
  (AFp:0<=b/\ b<=i)
  (so:b-3*i<=2*k-w)
  (gd:(2:ℤ)^9∣g) (zd:(2:ℤ)^9∣z) (gn:0<=g) (zn:0<=z)
  (WU:0<g ->z=0) (fd:0<=AHl)
  (ho:64*u=z+k-r+w) (lo:-(u%2)<=D)
  (Wu:0<g ->c<g ->0<a+2*g-w-r ->
    u=0/\ n-n%2<=D/\ min (a+2*g-w-r) (g+AHl-c)<=64*n) {O7:ℤ} (pos:0<=O7) (floor:8*k-4*w-34-31*i+a+e<=O7):
  0<=52*k+52*r-104*e-10*w-52*g+92*i+0*b+52*(64*D)+320*(if 0<g then e else 0)+O7:=by
 have il:=s.low
 have el:=s.src
 have ⟨rn,kn,_⟩:=s.basic gn
 have st:YC i b 0 k r e w:=⟨by omega,AFp.2,AFp.1,le_rfl,by omega,
  by omega,by omega,s.AE6,rn,kn,by omega⟩
 have sh (hg:g=0) (hr:r=1) (hw:w=1):k<=1:=by
  have:=(s.CWt hg).2.1
  have:=s.AE6
  omega
 have node (hg:g=0) (hv:i=1\/(0:ℤ)=1):e=0:=s.zero hg (hv.resolve_right (by decide))
 suffices fm:Frame 9 6 i b 0 k r e w g a z u n D by
  have KX:=Myn node sh fm (by decide) (by decide) (by decide) (by decide) rfl pos floor
  norm_num at KX
  simpa using KX
 refine ⟨st,s.ADK,zn,gd,zd,by norm_num;exact ho,lo,?_⟩
 norm_num
 by_cases gz:g=0
 .obtain ⟨wi,_,ww⟩:=s.CWt gz
  left
  refine ⟨gz,wi,ww,?_⟩
  have away:=H9v (show (0:ℤ)<64 by decide) (show 2*64∣z from dvd_trans (by decide:(2:ℤ)*64∣2^9) zd)
   (by linarith only[ho]:64*u=z+(k-r+w)) lo
  clear * - away
  omega
 have gp:0<g:=by omega
 have K2:512<=g:=Int.le_of_dvd gp gd
 have z0:=WU gp
 right
 refine ⟨by omega,z0,?_⟩
 by_cases X4:g<=c
 .have ⟨fr,fw⟩:=s.DFc gp X4
  left
  exact ⟨by omega,.inr (by omega),.inl (by omega),.inl (by omega),by omega⟩
 have cg:c<g:=by omega
 have al:=s.ADK
 by_cases lf:0<a+2*g-w-r
 .have ⟨un,nd,pm⟩:=Wu gp cg lf
  have kw:k=r-w:=by omega
  have cp:=s.poly
  have cr:2*c<=r+i:=by have:=s.KX;have:=s.first;omega
  by_cases Yw:2*g<=w+r
  .by_cases lr:w<=r
   .left
    exact ⟨by omega,.inl Yw,.inr Yw,.inl (by omega),by omega⟩
   have m1:=s.D1q gp cg kw
   have h1:w<=r+i:=by omega
   left
   exact ⟨by omega,.inl Yw,.inr Yw,.inl h1,by omega⟩
  have bound:w-g+64<=i:=by omega
  have bd:=ICu (show (0:ℤ)<64 by decide)
   (dvd_trans (show (2:ℤ)*64∣2^9 by decide) gd) cr cp fd al bound
   (mul_le_mul_of_nonneg_left nd (show (0:ℤ)<=64 by decide)) pm
  right;left
  refine ⟨kw,by omega,un,by omega,?_⟩
  rcases min_le_iff.mp pm with x|x
  .exact .inl (by omega)
  .exact .inr (by omega)
 by_cases rw:r<w
 .right;right
  exact s.EYD (by omega) cg (by omega) rw
 left
 exact ⟨by omega,.inl (by omega),.inr (by omega),.inl (by omega),by omega⟩
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTMoveShape69
