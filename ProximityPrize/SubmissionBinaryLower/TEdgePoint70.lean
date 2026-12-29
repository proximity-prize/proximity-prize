import ProximityPrize.SubmissionBinaryLower.TEdge70
import ProximityPrize.SubmissionBinaryLower.TShiftPoint70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 600000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ
structure EdgeBonus70 (h g z u n d c x:ℤ) : Prop where
 cn:0<=c
 fee:g-4*h<=c
 dbl:g=8*h  ->  g<=c
 cov:z<=x
 simple:g=0  ->  u=1  ->  4*h<=x
 odd:g=4*h  ->  0<u  ->  u%4≠2 /\ u%4≠3
 near:g=4*h  ->  u=0  ->  0<n  ->  2<=d /\ (4<=n  ->  6<=d)
private theorem uCAP {h z u d t x:ℤ} (hp:4<=h) (zn:0<=z) (zd:4*h∣z) (ord:h*u=z+t)
    (lo:-(u%2)<=d) (cov:z<=x) (one:u=1 -> 4*h<=x) :
    (0<=h*d \/ 0<=-t-h \/ 0<=t-3*h \/ 0<=x-4*h) /\
    (0<=-t-h \/ 0<=t-h \/ 0<=t /\ 0<=-t) /\
    (0<=h*d \/ 0<=-t-h \/ 0<=t-h):=by
 obtain ⟨m,hm⟩:=zd
 have eq:t=h*(u-4*m):=by linear_combination -ord-hm
 have hx:0<=h:=by omega
 have big (b:ℤ) (hb:b<=u-4*m):h*b<=t:=eq ▸ mul_le_mul_of_nonneg_left hb hx
 have small (b:ℤ) (hb:u-4*m<=b):t<=h*b:=eq ▸ mul_le_mul_of_nonneg_left hb hx
 rcases lt_trichotomy (u-4*m) 0 with a|a|a
 .have :=small (-1) (by omega);omega
 .rw[a,mul_zero] at eq
  have :=mul_nonneg hx (show 0<=d by clear * - a lo;omega)
  omega
 have :=big 1 (by omega)
 by_cases good:0<=d
 .have :=mul_nonneg hx good;omega
 by_cases hi:3<=u-4*m
 .have :=big 3 hi;omega
 by_cases zero:z=0
 .have mn:m=0:=by
   rw[zero] at hm
   exact (mul_eq_zero.mp hm.symm).resolve_left (by omega)
  have :=one (by omega)
  omega
 have :=Int.le_of_dvd (show 0<z by omega) (show 4*h∣z from ⟨m,hm⟩)
 omega
private theorem uCAM {h g u d t:ℤ} (hp:4<=h) (gp:4*h<=g) (alt:g=4*h\/8*h<=g)
  (ord:h*u=t) (lo:-(u%2)<=d) (odd:g=4*h -> 0<u -> u%4≠2/\u%4≠3) :
  (0<=g-8*h \/ 0<=h*d \/ 0<=5*h-t \/ 0<=t-9*h) /\
  (0<=t-h \/ 0<=-t-h \/ 0<=t /\ 0<=-t) /\
  (0<=h*d \/ 0<=t-h \/ 0<=-t-h) /\
  (0<=h*d \/ 0<=t-3*h \/ 0<=-t-3*h \/ 0<=t-h /\ 0<=h-t \/ 0<=-t-h /\ 0<=h+t) /\
  (0<=g-8*h \/ 0<=-t \/ 0<=h-t \/ 0<=t-4*h) /\
  (0<=g-8*h \/ 0<=h*d \/ 0<=h-t \/ 0<=t-5*h):=by
 have hx:0<=h:=by omega
 have big (a:ℤ) (ha:a<=u):h*a<=t:=ord ▸ mul_le_mul_of_nonneg_left ha hx
 have small (a:ℤ) (ha:u<=a):t<=h*a:=ord ▸ mul_le_mul_of_nonneg_left ha hx
 have pos (hd:0<=d):0<=h*d:=mul_nonneg hx hd
 rcases lt_trichotomy u 0 with a|a|a
 .have :=small (-1) (by omega)
  by_cases hd:0<=d
  .have :=pos hd;omega
  by_cases p:u<= -3
  .have :=small (-3) p;omega
  have p1:u= -1:=by omega
  rw[p1] at ord
  omega
 .have :=pos (by omega)
  rw[a] at ord
  omega
 have :=big 1 (by omega)
 by_cases p:u=1
 .rw[p] at ord;omega
 by_cases hd:0<=d
 .have :=pos hd
  rcases alt with eq|hi
  .have :=odd eq a
   have :=big 4 (by omega);omega
  omega
 have :=big 3 (by omega)
 rcases alt with eq|hi
 .have :=odd eq a
  have :=big 5 (by omega)
  by_cases five:u=5
  .rw[five] at ord;omega
  have :=big 9 (by omega);omega
 omega
theorem uATF {j l:ℕ} {i b v k r e w g a z u n d c x:ℤ}
 (lj:l+2=j) (hl:2<=l) (fr:Frame j l i b v k r e w g a z u n d)
 (node:g=0 -> (i=1\/v=1) -> e=0) (sharp:g=0 -> r=1 -> w=1 -> k<=1)
 (pay:EdgeBonus70 ((2:ℤ)^l) g z u n d c x) :
 uAQo i v k r e w g a c x ((2:ℤ)^l*d) ((2:ℤ)^l):=by
 let h:ℤ:=2^l
 have hp:4<=h:=pow_le_pow_right₀ (by decide : (1:ℤ)<=2) hl
 have hj:(2:ℤ)^j=4*h:=by rw[<-lj,pow_add];unfold h;ring
 have gd:4*h∣g:=hj ▸ fr.gd
 have zd:4*h∣z:=hj ▸ fr.zd
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,_,_,ord,lo,cs⟩:=fr
 change EdgeBonus70 h g z u n d c x at pay
 obtain ⟨cn,fee,dbl,cov,simple,odd,near⟩:=pay
 change h*u=z+k-r+w at ord
 have low:0<=h*d+h:=by
  have hh:=mul_le_mul_of_nonneg_left (show -1<=d by clear * - lo; omega) (show 0<=h by clear * - hp; omega)
  clear * - hh
  omega
 change uAQo i v k r e w g a c x (h*d) h
 refine ⟨⟨ii,vn,by clear * - iv;omega,en,by clear * - eu;omega,rn,by clear * - ki;omega,by clear * - so bn;omega,an,cn,zn.trans cov,low,by clear * - er;omega⟩,?_⟩
 simp only[cond_true] at cs
 rcases cs with ⟨gz,wi,ww,vh,_⟩|⟨gp,z0,ve,ways⟩
 .have no:r=1  ->  w=1  ->  False:=by
   intro rr we
   clear * - gz node sharp hp rr we en eu er zd ord ii iv ki so bn vn
   have e1:e=1:=by omega
   have i0:i≠1:=fun i1=>by have:=node gz (.inl i1);omega
   have kl:=sharp gz rr we
   have hm:h∣k:=by
    have dv:h∣z:=dvd_trans (dvd_mul_left _ 4) zd
    rw[show k=h*u-z by omega]
    exact dvd_sub (dvd_mul_right _ _) dv
   have :=Int.le_of_dvd (show 0<k by omega) hm
   omega
  obtain ⟨p,q,r0⟩:=uCAP (t:=k-r+w) hp zn zd (by clear * - ord;omega) lo cov (simple gz)
  exact Or.inl ⟨by clear * - gz;omega,by clear * - wi;omega,by clear * - ww;omega,
    by clear * - vh iv ii;omega,by clear * - vh iv ii;omega,by clear * - iv;omega,by clear * - no;by_contra! nh;exact no (by omega) (by omega),
    by clear * - p;omega,by clear * - q;omega,by clear * - r0;omega⟩
 right
 have gl:=Int.le_of_dvd (show 0<g by clear * - gp;omega) gd
 have alt:g=4*h\/8*h<=g:=by
  clear * - hp gl gd
  by_cases eq:g=4*h
  .exact .inl eq
  have :=Int.le_of_dvd (show 0<g-4*h by omega) (dvd_sub gd (dvd_refl _))
  omega
 have two:0<=g-12*h \/ 0<=4*h-g \/ 0<=c-g:=by
  clear * - hp gl gd dbl alt
  by_cases eq:g=8*h
  .have :=dbl eq;omega
  rcases alt with q|q
  .omega
  have dv:4*h∣8*h:=⟨2,by ring⟩
  have :=Int.le_of_dvd (show 0<g-8*h by omega) (dvd_sub gd dv)
  omega
 obtain ⟨a18,a19,a20,a21,a22,a23⟩:=uCAM (t:=k-r+w) hp gl alt (by clear * - z0 ord;omega) lo odd
 have a14:0<=e-v:=by clear * - iv ii ve en;omega
 have a15:0<=g-8*h\/0<=4*h-g:=by clear * - alt;omega
 have a16:0<=c-g+4*h:=by clear * - fee;omega
 have a13:0<=g-4*h:=by clear * - gl;omega
 rcases ways with ⟨ge,ge2,ge3,we,wi⟩|⟨ke,be,vl,un,np,mn⟩|⟨eq,up,cap,av⟩
 .exact Or.inl ⟨a13,a14,a15,a16,two,
   by clear * - a18;omega,by clear * - a19;omega,by clear * - a20;omega,
   by clear * - a21;omega,by clear * - a22;omega,by clear * - a23;omega,
   by clear * - ge;omega,by clear * - ge2;omega,by clear * - ge3;omega,
   by clear * - we;omega,by clear * - wi;omega⟩
 .change g-h*d<=r+i at be
  have le:0<=h*d-g \/ 0<=r+i-h:=by
   clear * - gd be
   by_cases ok:0<g-h*d
   .have dv:h∣g-h*d:=dvd_sub (dvd_trans (dvd_mul_left _ 4) gd) (dvd_mul_right _ _)
    have :=Int.le_of_dvd ok dv
    omega
   omega
  have dn:=mul_nonneg (show 0<=h by clear * - hp; omega) (show 0<=d by clear * - un lo;omega)
  have step:0<=g-8*h \/ (0<=h*d-2*h /\ (0<=h*d-6*h \/ 0<=3*h-a-2*g+w+r \/ 0<=6*h-2*g+r+i)):=by
   clear * - hp alt near un np mn
   rcases alt with eq|hi
   .obtain ⟨floor,rise⟩:=near eq un np
    right
    have base:=mul_le_mul_of_nonneg_left floor (show 0<=h by clear * - hp; omega)
    refine ⟨by omega,?_⟩
    by_cases tall:4<=n
    .have :=mul_le_mul_of_nonneg_left (rise tall) (show 0<=h by clear * - hp; omega)
     omega
    have lim:=mul_le_mul_of_nonneg_left (show n<=3 by omega) (show 0<=h by clear * - hp; omega)
    change a+2*g-w-r<=h*n \/ 2*g-r-i<=2*(h*n) at mn
    clear * - mn lim
    omega
   omega
  exact Or.inr (Or.inl ⟨a13,a14,a15,a16,two,
   by clear * - a18;omega,by clear * - a19;omega,by clear * - a20;omega,
   by clear * - a21;omega,by clear * - a22;omega,by clear * - a23;omega,
   by clear * - ke;omega,by clear * - be;omega,le,by clear * - vl iv ii;omega,
   dn,by clear * - step;omega,by clear * - step;omega⟩)
 .exact Or.inr (Or.inr ⟨a13,a14,a15,a16,two,
   by clear * - a18;omega,by clear * - a19;omega,by clear * - a20;omega,
   by clear * - a21;omega,by clear * - a22;omega,by clear * - a23;omega,
   by clear * - eq;omega,by clear * - up;omega,by clear * - cap;omega,
   by clear * - av iv ii;omega⟩)
theorem uCAN {kind:TerminalSiteKind} {s:TerminalPointNumbers} {j l:ℕ} (q:EdgeRate70) (rate:q.Good ((2:ℤ)^l)) (hl:2<=l) {db dp dt b u n D:ℤ}
  (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
  (fj:l+2=j) (ft:Frame j l kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  {c x:ℤ} (bonus:EdgeBonus70 ((2:ℤ)^l) s.secondNumerator s.secondDenominator u n D c x)
  (node:s.secondNumerator=0  ->  (kind.lowAllowance=1 \/ kind.threeCredit=1)  ->  s.finalSource=0)
  (sharp:s.secondNumerator=0  ->  2*s.terminalDenominator+s.finalSource=1  ->
    s.secondNumerator-s.firstDirection=1  ->  s.determinantRoot<=1)
  (near:0<s.secondNumerator  ->  s.crossPolynomial<s.secondNumerator  ->
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)  ->
    u=0 /\ n-n%2<=D /\ min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.logSecond<=(2:ℤ)^l*n) :
  q.due db dp<=q.value kind.lowAllowance kind.threeCredit s.determinantRoot (2*s.terminalDenominator+s.finalSource)
  s.finalSource s.secondNumerator c x ((2:ℤ)^l*D):=by
 have ord:=ft.ord
 obtain ⟨hp,hd,hx,hc,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .simpa only[EdgeRate70.due,mul_zero,add_zero] using cost (uATF fj hl ft node sharp bonus)
 .obtain ⟨k,r,w,e⟩:=raw.paid pr
  have h2:(2:ℤ)*2^l∣2^j:=by
   rw[mul_comm,<-pow_succ];exact pow_dvd_pow _ (by omega)
  obtain ⟨z,hz⟩:=h2.trans ft.zd
  have hu:u=2*z:=by
   apply mul_left_cancel₀ (show (2:ℤ)^l≠0 by positivity)
   rw[ord,hz]
   linear_combination k-r+w
  have hd0:=ft.lo
  have hD:0<=D:=by omega
  have plus:=mul_nonneg hd (mul_nonneg (show (0:ℤ)<=2^l by positivity) hD)
  unfold EdgeRate70.due EdgeRate70.value
  rw[raw.low,raw.three]
  have no:=raw.noG
  rw[if_neg (by omega : ¬ 0<s.secondNumerator)]
  have credit:=mul_nonneg hc bonus.cn
  have extra:=mul_nonneg hx (ft.zn.trans bonus.cov)
  linear_combination plus+credit+extra-q.k*k-q.r*r-q.e*e-q.g*no
 have ss:=raw.normalize pr
 have cop:0<s.secondNumerator  ->  s.secondDenominator=0:=by
  intro h
  exact pr.coprime_second.resolve_left (by omega)
 have so:=raw.so pr 0 (by cases kind <;>decide) (by simp)
 have cc:0<=kind.lowAllowance:=by cases kind <;>decide
 have fs:=uAW6 (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) ft.gd ft.zd
   pr.second_numerator_nonneg pr.second_denominator_nonneg cop pr.first_denominator_nonneg
   (by clear * - ord;omega) ft.lo
 obtain ⟨fr,ns,sh⟩:=fs (by
   intro gp cg lf
   have hn:=near gp cg (by clear * - lf;omega)
   unfold TerminalPointNumbers.logSecond at hn
   clear * - hn
   omega)
 have h:=cost (uATF fj hl fr ns sh bonus)
 have extra:=mul_nonneg hp (show 0<=dt-dt%2 by have := raw.pos;omega)
 rw[raw.three]
 unfold EdgeRate70.value at h ⊢
 unfold EdgeRate70.due
 linear_combination h+extra
theorem uCAO {kind:TerminalSiteKind} {s:TerminalPointNumbers} {j l:ℕ} (q:EdgeRate70) (p:ℤ) (rate:q.Good72 p ((2:ℤ)^l)) (hl:2<=l) {db dp dt b u n D:ℤ}
  (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
  {fund:ℤ} (pos:0<=fund)
  (floor:8*(s.determinantRoot-2*db-dp)-4*(s.secondNumerator-s.firstDirection+db)-34-31*kind.lowAllowance<=fund)
  (fj:l+2=j) (ft:Frame j l kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  {c x:ℤ} (bonus:EdgeBonus70 ((2:ℤ)^l) s.secondNumerator s.secondDenominator u n D c x)
  (node:s.secondNumerator=0  ->  (kind.lowAllowance=1 \/ kind.threeCredit=1)  ->  s.finalSource=0)
  (sharp:s.secondNumerator=0  ->  2*s.terminalDenominator+s.finalSource=1  ->
    s.secondNumerator-s.firstDirection=1  ->  s.determinantRoot<=1)
  (near:0<s.secondNumerator  ->  s.crossPolynomial<s.secondNumerator  ->
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)  ->
    u=0 /\ n-n%2<=D /\ min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.logSecond<=(2:ℤ)^l*n) :
  q.due db dp<=q.value kind.lowAllowance kind.threeCredit s.determinantRoot (2*s.terminalDenominator+s.finalSource)
  s.finalSource s.secondNumerator c x ((2:ℤ)^l*D)+p*fund:=by
 have ord:=ft.ord
 obtain ⟨hp,hpn,hd,hx,hc,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .simpa only[EdgeRate70.due,mul_zero,add_zero] using cost (uATF fj hl ft node sharp bonus) fund pos (by simpa using floor)
 .obtain ⟨k,r,w,e⟩:=raw.paid pr
  have h2:(2:ℤ)*2^l∣2^j:=by
   rw[mul_comm,<-pow_succ];exact pow_dvd_pow _ (by omega)
  obtain ⟨z,hz⟩:=h2.trans ft.zd
  have hu:u=2*z:=by
   apply mul_left_cancel₀ (show (2:ℤ)^l≠0 by positivity)
   rw[ord,hz]
   linear_combination k-r+w
  have hd0:=ft.lo
  have hD:0<=D:=by omega
  have plus:=mul_nonneg hd (mul_nonneg (show (0:ℤ)<=2^l by positivity) hD)
  unfold EdgeRate70.due EdgeRate70.value
  rw[raw.low,raw.three]
  have no:=raw.noG
  rw[if_neg (by omega : ¬ 0<s.secondNumerator)]
  have credit:=mul_nonneg hc bonus.cn
  have extra:=mul_nonneg hx (ft.zn.trans bonus.cov)
  linear_combination mul_nonneg hpn pos+plus+credit+extra-q.k*k-q.r*r-q.e*e-q.g*no
 have ss:=raw.normalize pr
 have cop:0<s.secondNumerator  ->  s.secondDenominator=0:=by
  intro h
  exact pr.coprime_second.resolve_left (by omega)
 have so:=raw.so pr 0 (by cases kind <;>decide) (by simp)
 have cc:0<=kind.lowAllowance:=by cases kind <;>decide
 have fs:=uAW6 (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) ft.gd ft.zd
   pr.second_numerator_nonneg pr.second_denominator_nonneg cop pr.first_denominator_nonneg
   (by clear * - ord;omega) ft.lo
 obtain ⟨fr,ns,sh⟩:=fs (by
   intro gp cg lf
   have hn:=near gp cg (by clear * - lf;omega)
   unfold TerminalPointNumbers.logSecond at hn
   clear * - hn
   omega)
 have adj:0<=dt-dt%2:=by have :=raw.pos;omega
 have h:=cost (uATF fj hl fr ns sh bonus) (fund+4*(dt-dt%2)) (by omega) (by clear * - floor; omega)
 have extra:=mul_nonneg (sub_nonneg.mpr hp) adj
 rw[raw.three]
 unfold EdgeRate70.value at h ⊢
 unfold EdgeRate70.due
 linear_combination h+extra
end ProximityPrize.SubmissionBinaryLower.T60
