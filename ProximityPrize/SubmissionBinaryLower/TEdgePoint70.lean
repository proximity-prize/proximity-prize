import ProximityPrize.SubmissionBinaryLower.TEdge70
import ProximityPrize.SubmissionBinaryLower.TShiftPoint70
local notation "OB" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 600000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ
structure DmS (h g z u n d c x:ℤ):Prop where
 cn:0<=c
 MO:g-4*h<=c
 dbl:g=8*h  ->g<=c
 cov:z<=x
 simple:g=0  ->u=1  ->4*h<=x
 odd:g=4*h  ->0<u  ->u%4≠2/\ u%4≠3
 Wu:g=4*h  ->u=0  ->0<n  ->2<=d/\ (4<=n  ->6<=d)
private theorem K3 {h z u d t x:ℤ} (hp:4<=h) (zn:0<=z) (zd:4*h∣z) (ord:h*u=z+t)
    (lo:-(u%2)<=d) (cov:z<=x) (one:u=1 ->4*h<=x):
    (0<=h*d \/0<=-t-h \/0<=t-3*h \/0<=x-4*h)/\
    (0<=-t-h \/0<=t-h \/0<=t/\ 0<=-t)/\
    (0<=h*d \/0<=-t-h \/0<=t-h):=by
 obtain ⟨m,hm⟩:=zd
 have eq:t=h*(u-4*m):=by linear_combination -ord-hm
 have hx:0<=h:=by omega
 have Qm (b:ℤ) (hb:b<=u-4*m):h*b<=t:=eq ▸ mul_le_mul_of_nonneg_left hb hx
 have small (b:ℤ) (hb:u-4*m<=b):t<=h*b:=eq ▸ mul_le_mul_of_nonneg_left hb hx
 rcases lt_trichotomy (u-4*m) 0 with a|a|a
 .have:=small (-1) (by omega);omega
 .rw[a,mul_zero] at eq
  have :=mul_nonneg hx (show 0<=d by clear * - a lo;omega)
  omega
 have:=Qm 1 (by omega)
 by_cases good:0<=d
 .have:=mul_nonneg hx good;omega
 by_cases hi:3<=u-4*m
 .have:=Qm 3 hi;omega
 by_cases zero:z=0
 .have mn:m=0:=by
   rw[zero] at hm
   exact (mul_eq_zero.mp hm.symm).resolve_left (by omega)
  have:=one (by omega)
  omega
 have:=Int.le_of_dvd (show 0<z by omega) (show 4*h∣z from ⟨m,hm⟩)
 omega
private theorem K2 {h g u d t:ℤ} (hp:4<=h) (gp:4*h<=g) (alt:g=4*h\/8*h<=g)
  (ord:h*u=t) (lo:-(u%2)<=d) (odd:g=4*h ->0<u ->u%4≠2/\u%4≠3):
  (0<=g-8*h \/0<=h*d \/0<=5*h-t \/0<=t-9*h)/\
  (0<=t-h \/0<=-t-h \/0<=t/\ 0<=-t)/\
  (0<=h*d \/0<=t-h \/0<=-t-h)/\
  (0<=h*d \/0<=t-3*h \/0<=-t-3*h \/0<=t-h/\ 0<=h-t \/0<=-t-h/\ 0<=h+t)/\
  (0<=g-8*h \/0<=-t \/0<=h-t \/0<=t-4*h)/\
  (0<=g-8*h \/0<=h*d \/0<=h-t \/0<=t-5*h):=by
 have hx:0<=h:=by omega
 have Qm (a:ℤ) (ha:a<=u):h*a<=t:=ord ▸ mul_le_mul_of_nonneg_left ha hx
 have small (a:ℤ) (ha:u<=a):t<=h*a:=ord ▸ mul_le_mul_of_nonneg_left ha hx
 have pos (hd:0<=d):0<=h*d:=mul_nonneg hx hd
 rcases lt_trichotomy u 0 with a|a|a
 .have:=small (-1) (by omega)
  by_cases hd:0<=d
  .have:=pos hd;omega
  by_cases p:u<= -3
  .have:=small (-3) p;omega
  have p1:u= -1:=by omega
  rw[p1] at ord
  omega
 .have:=pos (by omega)
  rw[a] at ord
  omega
 have:=Qm 1 (by omega)
 by_cases p:u=1
 .rw[p] at ord;omega
 by_cases hd:0<=d
 .have:=pos hd
  rcases alt with eq|hi
  .have:=odd eq a
   have:=Qm 4 (by omega);omega
  omega
 have:=Qm 3 (by omega)
 rcases alt with eq|hi
 .have:=odd eq a
  have:=Qm 5 (by omega)
  by_cases Bst:u=5
  .rw[Bst] at ord;omega
  have:=Qm 9 (by omega);omega
 omega
theorem E11 {j l:ℕ} {i b v k r e w g a z u n d c x:ℤ}
 (lj:l+2=j) (hl:2<=l) (fr:Frame j l i b v k r e w g a z u n d)
 (node:g=0 ->(i=1\/v=1) ->e=0) (WW:g=0 ->r=1 ->w=1 ->k<=1)
 (KX:DmS ((2:ℤ)^l) g z u n d c x):
 FW6 i v k r e w g a c x ((2:ℤ)^l*d) ((2:ℤ)^l):=by
 let h:ℤ:=2^l
 have hp:4<=h:=pow_le_pow_right₀ (by decide:(1:ℤ)<=2) hl
 have hj:(2:ℤ)^j=4*h:=by rw[<-lj,pow_add];unfold h;ring
 have gd:4*h∣g:=hj ▸ fr.gd
 have zd:4*h∣z:=hj ▸ fr.zd
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,_,_,ord,lo,cs⟩:=fr
 change DmS h g z u n d c x at KX
 obtain ⟨cn,MO,dbl,cov,simple,odd,Wu⟩:=KX
 change h*u=z+k-r+w at ord
 have low:0<=h*d+h:=by
  have hh:=mul_le_mul_of_nonneg_left (show -1<=d by clear * - lo; omega) (show 0<=h by clear * - hp; omega)
  clear * - hh
  omega
 change FW6 i v k r e w g a c x (h*d) h
 refine ⟨⟨ii,vn,OB iv,en,OB eu,rn,OB ki,by clear * - so bn;omega,an,cn,zn.trans cov,low,OB er⟩,?_⟩
 simp only[cond_true] at cs
 rcases cs with ⟨gz,wi,ww,vh,_⟩|⟨gp,z0,ve,ways⟩
 .have no:r=1  ->w=1  ->False:=by
   intro rr we
   clear * - gz node WW hp rr we en eu er zd ord ii iv ki so bn vn
   have e1:e=1:=by omega
   have i0:i≠1:=fun i1=>by have:=node gz (.inl i1);omega
   have kl:=WW gz rr we
   have hm:h∣k:=by
    have dv:h∣z:=dvd_trans (dvd_mul_left _ 4) zd
    rw[show k=h*u-z by omega]
    exact dvd_sub (dvd_mul_right _ _) dv
   have:=Int.le_of_dvd (show 0<k by omega) hm
   omega
  obtain ⟨p,q,r0⟩:=K3 (t:=k-r+w) hp zn zd (OB ord) lo cov (simple gz)
  exact Or.inl ⟨OB gz,OB wi,OB ww,
    by clear * - vh iv ii;omega,by clear * - vh iv ii;omega,OB iv,by clear * - no;by_contra! nh;exact no (by omega) (by omega),
    by clear * - p;omega,OB q,OB r0⟩
 right
 have gl:=Int.le_of_dvd (show 0<g by clear * - gp;omega) gd
 have alt:g=4*h\/8*h<=g:=by
  clear * - hp gl gd
  by_cases eq:g=4*h
  .exact .inl eq
  have:=Int.le_of_dvd (show 0<g-4*h by omega) (dvd_sub gd (dvd_refl _))
  omega
 have two:0<=g-12*h \/0<=4*h-g \/0<=c-g:=by
  clear * - hp gl gd dbl alt
  by_cases eq:g=8*h
  .have:=dbl eq;omega
  rcases alt with q|q
  .omega
  have dv:4*h∣8*h:=⟨2,by ring⟩
  have:=Int.le_of_dvd (show 0<g-8*h by omega) (dvd_sub gd dv)
  omega
 obtain ⟨a18,a19,a20,a21,a22,a23⟩:=K2 (t:=k-r+w) hp gl alt (by clear * - z0 ord;omega) lo odd
 have a14:0<=e-v:=by clear * - iv ii ve en;omega
 have a15:0<=g-8*h\/0<=4*h-g:=OB alt
 have a16:0<=c-g+4*h:=OB MO
 have a13:0<=g-4*h:=OB gl
 rcases ways with ⟨ge,ge2,ge3,we,wi⟩|⟨ke,be,vl,un,np,mn⟩|⟨eq,up,Kw,av⟩
 .exact Or.inl ⟨a13,a14,a15,a16,two,
   by clear * - a18;omega,OB a19,OB a20,
   by clear * - a21;omega,OB a22,OB a23,
   by clear * - ge;omega,OB ge2,OB ge3,
   by clear * - we;omega,OB wi⟩
 .change g-h*d<=r+i at be
  have le:0<=h*d-g \/0<=r+i-h:=by
   clear * - gd be
   by_cases ok:0<g-h*d
   .have dv:h∣g-h*d:=dvd_sub (dvd_trans (dvd_mul_left _ 4) gd) (dvd_mul_right _ _)
    have:=Int.le_of_dvd ok dv
    omega
   omega
  have dn:=mul_nonneg (show 0<=h by clear * - hp; omega) (show 0<=d by clear * - un lo;omega)
  have step:0<=g-8*h \/(0<=h*d-2*h/\ (0<=h*d-6*h \/0<=3*h-a-2*g+w+r \/0<=6*h-2*g+r+i)):=by
   clear * - hp alt Wu un np mn
   rcases alt with eq|hi
   .obtain ⟨floor,BqO⟩:=Wu eq un np
    right
    have base:=mul_le_mul_of_nonneg_left floor (show 0<=h by clear * - hp; omega)
    refine ⟨by omega,?_⟩
    by_cases Avx:4<=n
    .have :=mul_le_mul_of_nonneg_left (BqO Avx) (show 0<=h by clear * - hp; omega)
     omega
    have lim:=mul_le_mul_of_nonneg_left (show n<=3 by omega) (show 0<=h by clear * - hp; omega)
    change a+2*g-w-r<=h*n \/2*g-r-i<=2*(h*n) at mn
    clear * - mn lim
    omega
   omega
  exact Or.inr (Or.inl ⟨a13,a14,a15,a16,two,
   by clear * - a18;omega,OB a19,OB a20,
   by clear * - a21;omega,OB a22,OB a23,
   by clear * - ke;omega,OB be,le,by clear * - vl iv ii;omega,
   dn,OB step,OB step⟩)
 .exact Or.inr (Or.inr ⟨a13,a14,a15,a16,two,
   by clear * - a18;omega,OB a19,OB a20,
   by clear * - a21;omega,OB a22,OB a23,
   by clear * - eq;omega,OB up,OB Kw,
   by clear * - av iv ii;omega⟩)
theorem SBT {kind:ZR} {s:lI} {j l:ℕ} (q:VY) (rate:q.AJK ((2:ℤ)^l)) (hl:2<=l) {db dp dt b u n D:ℤ}
  (pr:AIk kind s) (mv:ukf db dp dt kind s)
  (fj:l+2=j) (ft:Frame j l kind.lowAllowance b kind.threeCredit s.tE
    (2*s.Xq+s.RE) s.RE (s.Np-s.W4)
    s.Np s.leading s.kU u n D)
  {c x:ℤ} (AB3:DmS ((2:ℤ)^l) s.Np s.kU u n D c x)
  (node:s.Np=0  ->(kind.lowAllowance=1 \/kind.threeCredit=1)  ->s.RE=0)
  (WW:s.Np=0  ->2*s.Xq+s.RE=1  ->
    s.Np-s.W4=1  ->s.tE<=1)
  (Wu:0<s.Np  ->s.ABa<s.Np  ->
    0<s.leading+2*s.Np-(s.Np-s.W4)-
      (2*s.Xq+s.RE)  ->
    u=0/\ n-n%2<=D/\ min (s.leading+2*s.Np-(s.Np-s.W4)-
      (2*s.Xq+s.RE)) s.BQj<=(2:ℤ)^l*n):
  q.vZ db dp<=q.value kind.lowAllowance kind.threeCredit s.tE (2*s.Xq+s.RE)
  s.RE s.Np c x ((2:ℤ)^l*D):=by
 have ord:=ft.ord
 obtain ⟨hp,hd,hx,hc,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .simpa only[VY.vZ,mul_zero,add_zero] using cost (E11 fj hl ft node WW AB3)
 .obtain ⟨k,r,w,e⟩:=raw.RA pr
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
  unfold VY.vZ VY.value
  rw[raw.low,raw.three]
  have no:=raw.noG
  rw[if_neg (by omega:¬ 0<s.Np)]
  have AFp:=mul_nonneg hc AB3.cn
  have extra:=mul_nonneg hx (ft.zn.trans AB3.cov)
  linear_combination plus+AFp+extra-q.k*k-q.r*r-q.e*e-q.g*no
 have ss:=raw.normalize pr
 have WU:0<s.Np  ->s.kU=0:=by
  intro h
  exact pr.A3N.resolve_left (by omega)
 have so:=raw.so pr 0 (by cases kind<;>decide) (by simp)
 have cc:0<=kind.lowAllowance:=by cases kind<;>decide
 have fs:=EgW (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) ft.gd ft.zd
   pr.Awx pr.BFv WU pr.AmB
   (OB ord) ft.lo
 obtain ⟨fr,ns,sh⟩:=fs (by
   intro gp cg lf
   have hn:=Wu gp cg (OB lf)
   unfold lI.BQj at hn
   clear * - hn
   omega)
 have h:=cost (E11 fj hl fr ns sh AB3)
 have extra:=mul_nonneg hp (show 0<=dt-dt%2 by have:=raw.pos;omega)
 rw[raw.three]
 unfold VY.value at h ⊢
 unfold VY.vZ
 linear_combination h+extra
theorem SBU {kind:ZR} {s:lI} {j l:ℕ} (q:VY) (p:ℤ) (rate:q.Afq p ((2:ℤ)^l)) (hl:2<=l) {db dp dt b u n D:ℤ}
  (pr:AIk kind s) (mv:ukf db dp dt kind s)
  {NB:ℤ} (pos:0<=NB)
  (floor:8*(s.tE-2*db-dp)-4*(s.Np-s.W4+db)-34-31*kind.lowAllowance<=NB)
  (fj:l+2=j) (ft:Frame j l kind.lowAllowance b kind.threeCredit s.tE
    (2*s.Xq+s.RE) s.RE (s.Np-s.W4)
    s.Np s.leading s.kU u n D)
  {c x:ℤ} (AB3:DmS ((2:ℤ)^l) s.Np s.kU u n D c x)
  (node:s.Np=0  ->(kind.lowAllowance=1 \/kind.threeCredit=1)  ->s.RE=0)
  (WW:s.Np=0  ->2*s.Xq+s.RE=1  ->
    s.Np-s.W4=1  ->s.tE<=1)
  (Wu:0<s.Np  ->s.ABa<s.Np  ->
    0<s.leading+2*s.Np-(s.Np-s.W4)-
      (2*s.Xq+s.RE)  ->
    u=0/\ n-n%2<=D/\ min (s.leading+2*s.Np-(s.Np-s.W4)-
      (2*s.Xq+s.RE)) s.BQj<=(2:ℤ)^l*n):
  q.vZ db dp<=q.value kind.lowAllowance kind.threeCredit s.tE (2*s.Xq+s.RE)
  s.RE s.Np c x ((2:ℤ)^l*D)+p*NB:=by
 have ord:=ft.ord
 obtain ⟨hp,hpn,hd,hx,hc,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .simpa only[VY.vZ,mul_zero,add_zero] using cost (E11 fj hl ft node WW AB3) NB pos (by simpa using floor)
 .obtain ⟨k,r,w,e⟩:=raw.RA pr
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
  unfold VY.vZ VY.value
  rw[raw.low,raw.three]
  have no:=raw.noG
  rw[if_neg (by omega:¬ 0<s.Np)]
  have AFp:=mul_nonneg hc AB3.cn
  have extra:=mul_nonneg hx (ft.zn.trans AB3.cov)
  linear_combination mul_nonneg hpn pos+plus+AFp+extra-q.k*k-q.r*r-q.e*e-q.g*no
 have ss:=raw.normalize pr
 have WU:0<s.Np  ->s.kU=0:=by
  intro h
  exact pr.A3N.resolve_left (by omega)
 have so:=raw.so pr 0 (by cases kind<;>decide) (by simp)
 have cc:0<=kind.lowAllowance:=by cases kind<;>decide
 have fs:=EgW (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) ft.gd ft.zd
   pr.Awx pr.BFv WU pr.AmB
   (OB ord) ft.lo
 obtain ⟨fr,ns,sh⟩:=fs (by
   intro gp cg lf
   have hn:=Wu gp cg (OB lf)
   unfold lI.BQj at hn
   clear * - hn
   omega)
 have adj:0<=dt-dt%2:=by have:=raw.pos;omega
 have h:=cost (E11 fj hl fr ns sh AB3) (NB+4*(dt-dt%2)) (by omega) (OB floor)
 have extra:=mul_nonneg (sub_nonneg.mpr hp) adj
 rw[raw.three]
 unfold VY.value at h ⊢
 unfold VY.vZ
 linear_combination h+extra
end ProximityPrize.SubmissionBinaryLower.T60
