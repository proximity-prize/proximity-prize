import ProximityPrize.SubmissionBinaryLower.Mid72
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
set_option linter.all false
set_option Elab.async false
section ProofsTFrame70
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430 B6430Wall1R

theorem shifted_frame70 {j l:ℕ} (lj:l+2≤j) (hl:4≤j) {i b k r e w g a z u n D t y F c m h d₁:ℤ}
  (s:TShape47 i a h t y F g e c m k w r)
  (credit:0≤b ∧ b≤ i)
  (so:b-3*i≤2*k-w)
  (gd:(2:ℤ)^j∣g) (zd:(2:ℤ)^j∣z) (gn:0≤g) (zn:0≤z)
  (cop:0<g → z=0) (fd:0≤d₁)
  (ho:(2:ℤ)^l*u=z+k-r+w) (lo:-(u%2)≤D)
  (near:0<g → c<g → 0<a+2*g-w-r →
    u=0 ∧ n-n%2≤D ∧ min (a+2*g-w-r) (g+d₁-c)≤(2:ℤ)^l*n) :
  Frame j l i b 0 k r e w g a z u n D ∧
  (g=0 → i=1∨(0:ℤ)=1 → e=0) ∧ (g=0 → r=1 → w=1 → k≤1):=by
 have il:=s.low
 have el:=s.src
 have ⟨rn,kn,_⟩:=s.basic gn
 have st:Site i b 0 k r e w:=⟨by omega,credit.2,credit.1,le_rfl,by omega,
  by omega,by omega,s.parity,rn,kn,by omega⟩
 have sh (hg:g=0) (hr:r=1) (hw:w=1) : k≤1:=by
  have := (s.atZero hg).2.1
  have := s.parity
  omega
 have node (hg:g=0) (hv:i=1∨(0:ℤ)=1) : e=0:=s.zero hg (hv.resolve_right (by decide))
 refine ⟨?_,node,sh⟩
 have hh:0<(2:ℤ)^l:=by positivity
 have h2:(2:ℤ)*2^l∣2^j:=by
  rw[mul_comm,←pow_succ]
  exact pow_dvd_pow _ (by omega)
 refine ⟨st,s.lead,zn,gd,zd,ho,lo,?_⟩
 simp only[cond_true,show (0:ℤ)≠1 by decide,false_implies,true_and,and_true,mul_zero,sub_zero]
 by_cases gz:g=0
 ·obtain ⟨wi,_,ww⟩:=s.atZero gz
  exact Or.inl ⟨gz,wi,ww,away_log_bound hh (h2.trans zd)
    (by linarith only[ho] : (2:ℤ)^l*u=z+(k-r+w)) lo⟩
 have gp:0<g:=by omega
 have g8:4*(2:ℤ)^l≤g:=by
  apply Int.le_of_dvd gp
  have eq:(4:ℤ)*2^l=2^(l+2):=by rw[pow_add];ring
  rw[eq]
  exact dvd_trans (pow_dvd_pow _ lj) gd
 have gg:16≤g:=Int.le_of_dvd gp ((pow_dvd_pow (2:ℤ) (show 4≤j by omega)).trans gd)
 have z0:=cop gp
 right
 refine ⟨by omega,z0,?_⟩
 by_cases far:g≤c
 ·have ⟨fr,fw⟩:=s.atFar gp far
  left
  exact ⟨by omega,.inr (by omega),.inl (by omega),.inl (by omega),by omega⟩
 have cg:c<g:=by omega
 have al:=s.lead
 by_cases lf:0<a+2*g-w-r
 ·have ⟨un,nd,pm⟩:=near gp cg lf
  rw[un,mul_zero] at ho
  have kw:k=r-w:=by omega
  have cp:=s.poly
  have cr:2*c≤r+i:=by have:=s.pay; have:=s.first; omega
  by_cases wide:2*g≤w+r
  ·by_cases lr:w≤r
   ·left
    exact ⟨by omega,.inl wide,.inr wide,.inl (by omega),by omega⟩
   have m1:=s.atNear gp cg kw
   have h1:w≤r+i:=by omega
   left
   exact ⟨by omega,.inl wide,.inr wide,.inl h1,by omega⟩
  have bd:g-(2:ℤ)^l*D≤r+i:=by
   by_cases ok:g≤r+i
   ·have hz:0≤D:=by rw[un] at lo;omega
    have :=mul_nonneg hh.le hz
    omega
   have bound:w-g+(2:ℤ)^l≤ i:=by omega
   exact near_log_bound hh (h2.trans gd) cr cp fd al bound
    (mul_le_mul_of_nonneg_left nd hh.le) pm
  have pn:0<n:=by
   by_contra! hn
   exact (not_le_of_gt (lt_min lf (by omega))) (pm.trans (mul_nonpos_of_nonneg_of_nonpos hh.le hn))
  right;left
  refine ⟨kw,bd,un,pn,?_⟩
  rcases min_le_iff.mp pm with x|x
  ·exact .inl (by omega)
  ·exact .inr (by omega)
 by_cases rw:r<w
 ·right;right
  simpa only[show (0:ℤ)≠1 by decide,false_implies,and_true,mul_zero,sub_zero] using s.atMain (by omega) cg (by omega) rw
 left
 exact ⟨by omega,.inl (by omega),.inr (by omega),.inl (by omega),by omega⟩

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTFrame70

section ProofsTMoveShape69
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430 B6430Wall1R

theorem moving_shape69 {i b k r e w g a z u n D t y F c m h d₁:ℤ}
  (s:TShape47 i a h t y F g e c m k w r)
  (credit:0≤b ∧ b≤ i)
  (so:b-3*i≤2*k-w)
  (gd:(2:ℤ)^9∣g) (zd:(2:ℤ)^9∣z) (gn:0≤g) (zn:0≤z)
  (cop:0<g → z=0) (fd:0≤d₁)
  (ho:64*u=z+k-r+w) (lo:-(u%2)≤D)
  (near:0<g → c<g → 0<a+2*g-w-r →
    u=0 ∧ n-n%2≤D ∧ min (a+2*g-w-r) (g+d₁-c)≤64*n) :
  0≤53*k+53*r-106*e-10*w-53*g+63*i+0*b+53*(64*D)+142*(if 0<g then e else 0):=by
 have il:=s.low
 have el:=s.src
 have ⟨rn,kn,_⟩:=s.basic gn
 have st:Site i b 0 k r e w:=⟨by omega,credit.2,credit.1,le_rfl,by omega,
  by omega,by omega,s.parity,rn,kn,by omega⟩
 have sh (hg:g=0) (hr:r=1) (hw:w=1) : k≤1:=by
  have := (s.atZero hg).2.1
  have := s.parity
  omega
 have node (hg:g=0) (hv:i=1∨(0:ℤ)=1) : e=0:=s.zero hg (hv.resolve_right (by decide))
 suffices fm:Frame 9 6 i b 0 k r e w g a z u n D by
  have pay:=frllnarrow68 node sh fm (by decide) (by decide) (by decide) (by decide) rfl
  norm_num at pay
  simpa using pay
 refine ⟨st,s.lead,zn,gd,zd,by norm_num;exact ho,lo,?_⟩
 norm_num
 by_cases gz:g=0
 ·obtain ⟨wi,_,ww⟩:=s.atZero gz
  left
  refine ⟨gz,wi,ww,?_⟩
  have away:=away_log_bound (show (0:ℤ)<64 by decide) (show 2*64∣z from dvd_trans (by decide:(2:ℤ)*64∣2^9) zd)
   (by linarith only[ho] : 64*u=z+(k-r+w)) lo
  clear * - away
  omega
 have gp:0<g:=by omega
 have g512:512≤g:=Int.le_of_dvd gp gd
 have z0:=cop gp
 right
 refine ⟨by omega,z0,?_⟩
 by_cases far:g≤c
 ·have ⟨fr,fw⟩:=s.atFar gp far
  left
  exact ⟨by omega,.inr (by omega),.inl (by omega),.inl (by omega),by omega⟩
 have cg:c<g:=by omega
 have al:=s.lead
 by_cases lf:0<a+2*g-w-r
 ·have ⟨un,nd,pm⟩:=near gp cg lf
  have kw:k=r-w:=by omega
  have cp:=s.poly
  have cr:2*c≤r+i:=by have:=s.pay; have:=s.first; omega
  by_cases wide:2*g≤w+r
  ·by_cases lr:w≤r
   ·left
    exact ⟨by omega,.inl wide,.inr wide,.inl (by omega),by omega⟩
   have m1:=s.atNear gp cg kw
   have h1:w≤r+i:=by omega
   left
   exact ⟨by omega,.inl wide,.inr wide,.inl h1,by omega⟩
  have bound:w-g+64≤ i:=by omega
  have bd:=near_log_bound (show (0:ℤ)<64 by decide)
   (dvd_trans (show (2:ℤ)*64∣2^9 by decide) gd) cr cp fd al bound
   (mul_le_mul_of_nonneg_left nd (show (0:ℤ)≤64 by decide)) pm
  right;left
  refine ⟨kw,by omega,un,by omega,?_⟩
  rcases min_le_iff.mp pm with x|x
  ·exact .inl (by omega)
  ·exact .inr (by omega)
 by_cases rw:r<w
 ·right;right
  exact s.atMain (by omega) cg (by omega) rw
 left
 exact ⟨by omega,.inl (by omega),.inr (by omega),.inl (by omega),by omega⟩

theorem moving_shape71 {i b k r e w g a z u n D t y F c m h d₁:ℤ}
  (s:TShape47 i a h t y F g e c m k w r)
  (credit:0≤b ∧ b≤ i)
  (so:b-3*i≤2*k-w)
  (gd:(2:ℤ)^9∣g) (zd:(2:ℤ)^9∣z) (gn:0≤g) (zn:0≤z)
  (cop:0<g → z=0) (fd:0≤d₁)
  (ho:64*u=z+k-r+w) (lo:-(u%2)≤D)
  (near:0<g → c<g → 0<a+2*g-w-r →
    u=0 ∧ n-n%2≤D ∧ min (a+2*g-w-r) (g+d₁-c)≤64*n) {cash:ℤ} (pos:0≤cash) (floor:8*k-4*w-34-31*i+a+e≤cash) :
  0≤52*k+52*r-104*e-10*w-52*g+92*i+0*b+52*(64*D)+320*(if 0<g then e else 0)+cash:=by
 have il:=s.low
 have el:=s.src
 have ⟨rn,kn,_⟩:=s.basic gn
 have st:Site i b 0 k r e w:=⟨by omega,credit.2,credit.1,le_rfl,by omega,
  by omega,by omega,s.parity,rn,kn,by omega⟩
 have sh (hg:g=0) (hr:r=1) (hw:w=1) : k≤1:=by
  have := (s.atZero hg).2.1
  have := s.parity
  omega
 have node (hg:g=0) (hv:i=1∨(0:ℤ)=1) : e=0:=s.zero hg (hv.resolve_right (by decide))
 suffices fm:Frame 9 6 i b 0 k r e w g a z u n D by
  have pay:=frllreserve71 node sh fm (by decide) (by decide) (by decide) (by decide) rfl pos floor
  norm_num at pay
  simpa using pay
 refine ⟨st,s.lead,zn,gd,zd,by norm_num;exact ho,lo,?_⟩
 norm_num
 by_cases gz:g=0
 ·obtain ⟨wi,_,ww⟩:=s.atZero gz
  left
  refine ⟨gz,wi,ww,?_⟩
  have away:=away_log_bound (show (0:ℤ)<64 by decide) (show 2*64∣z from dvd_trans (by decide:(2:ℤ)*64∣2^9) zd)
   (by linarith only[ho] : 64*u=z+(k-r+w)) lo
  clear * - away
  omega
 have gp:0<g:=by omega
 have g512:512≤g:=Int.le_of_dvd gp gd
 have z0:=cop gp
 right
 refine ⟨by omega,z0,?_⟩
 by_cases far:g≤c
 ·have ⟨fr,fw⟩:=s.atFar gp far
  left
  exact ⟨by omega,.inr (by omega),.inl (by omega),.inl (by omega),by omega⟩
 have cg:c<g:=by omega
 have al:=s.lead
 by_cases lf:0<a+2*g-w-r
 ·have ⟨un,nd,pm⟩:=near gp cg lf
  have kw:k=r-w:=by omega
  have cp:=s.poly
  have cr:2*c≤r+i:=by have:=s.pay; have:=s.first; omega
  by_cases wide:2*g≤w+r
  ·by_cases lr:w≤r
   ·left
    exact ⟨by omega,.inl wide,.inr wide,.inl (by omega),by omega⟩
   have m1:=s.atNear gp cg kw
   have h1:w≤r+i:=by omega
   left
   exact ⟨by omega,.inl wide,.inr wide,.inl h1,by omega⟩
  have bound:w-g+64≤ i:=by omega
  have bd:=near_log_bound (show (0:ℤ)<64 by decide)
   (dvd_trans (show (2:ℤ)*64∣2^9 by decide) gd) cr cp fd al bound
   (mul_le_mul_of_nonneg_left nd (show (0:ℤ)≤64 by decide)) pm
  right;left
  refine ⟨kw,by omega,un,by omega,?_⟩
  rcases min_le_iff.mp pm with x|x
  ·exact .inl (by omega)
  ·exact .inr (by omega)
 by_cases rw:r<w
 ·right;right
  exact s.atMain (by omega) cg (by omega) rw
 left
 exact ⟨by omega,.inl (by omega),.inr (by omega),.inl (by omega),by omega⟩

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTMoveShape69
