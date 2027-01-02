import ProximityPrize.SubmissionBinaryLower.ProjectU73
import ProximityPrize.SubmissionBinaryLower.Unit67
import ProximityPrize.SubmissionBinaryLower.JointMain67
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.DE.H71
open Polynomial Fq A67
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
set_option maxHeartbeats 1800000
private lemma ws{a b l:F[X]}{x:F}(f:(derivative l).eval x≠0)
 (g:(Polynomial.X-C x)^2∣a^64*l+b^64):
 a.eval x=0/\b.eval x=0:=by
 have c (u:F[X])(hu:(Polynomial.X-C x)^2∣u):u.eval x=0/\(derivative u).eval x=0:=by
  obtain⟨z,rfl⟩:=hu
  rw[pow_two]
  simp[derivative_mul]
 obtain⟨e,h⟩:=c _ g
 simp only[map_add,derivative_mul,u0E,zero_mul,zero_add,add_zero,eval_mul,eval_pow] at h
 have d:a.eval x=0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_right f)
 simp only[eval_add,eval_mul,eval_pow,d,zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] at e
 exact⟨d,eq_zero_of_pow_eq_zero e⟩
private lemma wy[IsAlgClosed F]{a b d f l M:F[X]}{m:ℕ}
 (A:a.natDegree<=m)(db:b.natDegree<=m)(B:d.natDegree<=m)(D:f.natDegree<=m)
 (p:a*f-b*d≠0)
 (h:∀x:F,a.eval x=0->b.eval x=0->d.eval x=0->f.eval x=0->False)
 (o:∀x:F,(derivative l).eval x≠0)
 (w:M≠0)(e:M∣a^64*l+b^64)(g:M∣d^64*l+f^64):
 M.natDegree<=2*m:=by
 classical
 have j (x:F):M.rootMultiplicity x<=1:=by
  by_contra! y
  have q:(Polynomial.X-C x)^2∣M:=(le_rootMultiplicity_iff w).mp oT
  obtain⟨za,zb⟩:=ws (o x) (dvd_trans q e)
  obtain⟨zd,zf⟩:=ws (o x) (dvd_trans q g)
  exact h x za zb zd zf
 have k:M∣a*f-b*d:=by
  apply(IsAlgClosed.splits _).dvd_of_roots_le_roots w
  apply Multiset.le_iff_count.mpr
  intro x
  rw[count_roots,count_roots]
  by_cases z:M.eval x=0
  ·have c {u:F[X]}(d:M∣u):u.eval x=0:=by
    obtain⟨r,rfl⟩:=d;rw[eval_mul,z,zero_mul]
   have v:(a*f-b*d).eval x=0:=by
    have s:=c e
    have t:=c g
    simp only[eval_add,eval_mul,eval_pow] at s t
    apply eq_zero_of_pow_eq_zero (n:=2^6)
    rw[eval_sub,eval_mul,eval_mul,sub_pow_char_pow _ _ 6,mul_pow,mul_pow]
    change a.eval x^64*f.eval x^64-b.eval x^64*d.eval x^64=0
    linear_combination (a.eval x)^64*t-(d.eval x)^64*s
   have G:=(rootMultiplicity_pos p).mpr (show (a*f-b*d).IsRoot x from v)
   have:=j x
   omega
  rw[rootMultiplicity_eq_zero z];simp
 exact(natDegree_le_of_dvd k p).trans ((natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans oT) (natDegree_mul_le.trans oT)))
private lemma wq{a b l:F[X]}(c:l.natDegree=32)(g:a^64*l+b^64≠0):
 64*a.natDegree<=(a^64*l+b^64).natDegree /\
 64*b.natDegree<=(a^64*l+b^64).natDegree/\(a^64*l+b^64).natDegree%32=0:=by
 have e:l≠0:=by intro z;rw[z,natDegree_zero] at c;omega
 by_cases z:a=0
 ·simp[z,natDegree_pow];omega
 have d:=natDegree_mul (pow_ne_zero 64 z) e
 rw[natDegree_pow,c] at d
 have f:=natDegree_pow b 64
 rcases lt_or_gt_of_ne (show (a^64*l).natDegree≠(b^64).natDegree by omega) with h|h
 ·rw[natDegree_add_eq_right_of_natDegree_lt h];omega
 rw[natDegree_add_eq_left_of_natDegree_lt h];omega
private lemma wB{l y a b d f:F[X]}(s:Shape l y)(δ:s.δ≠0)
 (m:a.natDegree=0)(db:b.natDegree=8):
 (y*(a^64*l+b^64)+(d^64*l+f^64)).natDegree≠520:=by
 let B:=(C s.γ*b^64+d^64)*l+f^64
 let R:=s.z*b^64+y*(a^64*l)
 have h:B.natDegree≠528:=by
  have e:Block (C s.γ*b^64+d^64):=
   Block.add ((show Block (b^64) from ⟨b,rfl⟩).sc _) ⟨d,rfl⟩
  obtain⟨t,eq⟩:=e
  unfold B
  rw[eq]
  by_cases z:t^64*l+f^64=0
  ·rw[z,natDegree_zero];decide
  have:=(wq s.dl z).2.2
  omega
 have o:R.natDegree<=520:=by
  apply le_trans (natDegree_add_le _ _)
  have v:(a^64*l).natDegree<=32:=natDegree_mul_le.trans (by rw[natDegree_pow,m,s.dl])
  exact max_le (natDegree_mul_le.trans (by rw[s.dz,natDegree_pow,db]))
   (natDegree_mul_le.trans (by rw[s.dy];omega))
 have j:s.t≠0:=by intro z;have:=s.dt;rw[z,natDegree_zero] at this;omega
 have k:b≠0:=by intro z;rw[z,natDegree_zero] at db;omega
 have n:(C s.δ*s.t*b^64).natDegree=528:=by
  rw[natDegree_mul (mul_ne_zero (C_ne_zero.mpr δ) j) (pow_ne_zero 64 k),
   natDegree_mul (C_ne_zero.mpr δ) j,natDegree_C,s.dt,natDegree_pow,db]
 have g:=aJ9 (show B.natDegree≠(C s.δ*s.t*b^64).natDegree by omega)
 have c:y*(a^64*l+b^64)+(d^64*l+f^64)=B+C s.δ*s.t*b^64+R:=by
  unfold B R
  linear_combination (b^64)*s.high
 rw[c,natDegree_add_eq_left_of_natDegree_lt oT]
 omega
set_option maxRecDepth 6000
private lemma wA(x:BF64)(n:ℕ):BF64.powTwoPow x n=x^(2^n):=by
 induction n generalizing x with
 | zero=>simp[BF64.powTwoPow]
 | succ n ih=>rw[BF64.powTwoPow,ih,<-_root_.sq,<-pow_mul,pow_succ']
private lemma wE(η:BF64 →+* F){b d:F}(j:b≠0)
 (k:∀ i:ℕ,4<=i->i<=5 ->
   b^65*η (Gg aph i)+(d*b^64)*η (Gg akR i)+d^65*η (Gg ueg i)=0):False:=by
 let t:=iU 1704914834340382160
 let Δ:=Gg akR 4*Gg ueg 5-Gg akR 5*Gg ueg 4
 have l:Δ≠0:=by decide+kernel
 have e:Gg aph 4*Gg ueg 5-Gg aph 5*Gg ueg 4+t*Δ=0:=by
  decide+kernel
 have g:Gg aph 4+t*Gg akR 4+t^65*Gg ueg 4≠0:=by
  have h:BF64.powTwoPow t 6=t^64:=wA t 6
  rw[show t^65=t^64*t from pow_succ _ _,<-h]
  decide+kernel
 have a:=k 4 le_rfl oQ
 have f:=k 5 oQ le_rfl
 have c:=congrArg η e
 simp only[map_add,map_sub,map_mul,map_zero] at c
 have v:d=η t*b:=by
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 64 j) ((map_ne_zero η).mpr l))
  rw[zero_mul]
  unfold Δ at *
  rw[map_sub,map_mul,map_mul] at c ⊢
  rw[show b^65=b^64*b from pow_succ _ _,show d^65=d^64*d from pow_succ _ _] at a f
  generalize b^64=b6 at a f ⊢
  generalize d^64=d6 at a f
  linear_combination η (Gg ueg 5)*a-η (Gg ueg 4)*f-b6*b*c
 rw[v,mul_pow] at a
 apply g
 apply η.injective
 simp only[map_add,map_mul,map_pow,map_zero]
 apply mul_left_cancel₀ (pow_ne_zero 65 j)
 rw[mul_zero]
 rw[show (η t*b)*b^64=η t*b^65 by rw[show b^65=b*b^64 from pow_succ' _ _];ring] at a
 generalize b^65=b65 at a ⊢
 linear_combination a
private lemma wC(η:BF64 →+* F){b d f:F[X]}(c:b≠0)
 (db:b.natDegree=0)(e:d.natDegree=0)(g:f.natDegree<=8)
 (j:b^65*linear η aph+(d*b^64)*linear η akR+d^65*linear η ueg+
  d*f^64+b^64*f=0):False:=by
 obtain⟨b,rfl⟩:∃u:F,b=C u:=⟨_,eq_C_of_natDegree_eq_zero db⟩
 obtain⟨d,rfl⟩:∃u:F,d=C u:=⟨_,eq_C_of_natDegree_eq_zero e⟩
 apply wE η (d:=d) (b:=b) (C_ne_zero.mp c)
 intro i n m
 have a:8<2^i/\2^i<64:=by interval_cases i<;>decide
 have z:(f^64).coeff (2^i)=0:=by
  by_contra l
  obtain⟨k,h,_⟩:=uiL f 6 _ l
  norm_num at h
  omega
 have q:=congrArg (fun p:F[X]=>p.coeff (2^i)) j
 simp only[<-map_pow,<-map_mul,coeff_add,coeff_C_mul,uek,z,
  coeff_eq_zero_of_natDegree_lt (g.trans_lt a.1),mul_zero,add_zero,coeff_zero] at q
 exact q
private lemma wt[IsAlgClosed F](η:BF64 →+* F)
 {e p a b d f:F[X]}{m:ℕ}
 (cp:IsCoprime e p)(B:e≠0)(top:489<=max p.natDegree e.natDegree)
 (dp:p.natDegree<=533)(de:e.natDegree<=533)(dm:m<=25)
 (da:a.natDegree<=m)(db:b.natDegree<=m)(dd:d.natDegree<=m)(df:f.natDegree<=m)
 (i:a≠0\/b≠0)
 (U:∀x:F,a.eval x=0->b.eval x=0->d.eval x=0->f.eval x=0->False)
 (j:(a*p+b*e)*linear η aph+(d*p+f*e)=0)
 (c:p*(a^64*linear η ueg+b^64)=
  e*(linear η akR*(a^64*linear η ueg+b^64)+(d^64*linear η ueg+f^64))):False:=by
 let l:=linear η ueg
 let y:=linear η akR
 let h:=linear η aph
 let N:=a^64*l+b^64
 let T:=d^64*l+f^64
 have dl:l.natDegree=32:=Kt η ueg 5 oQ (by decide+kernel)
 have dy:y.natDegree=32:=Kt η akR 5 oQ (by decide+kernel)
 have dh:h.natDegree=512:=bHJ η
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;lia
 obtain⟨ns,_,_,_,H⟩:=u5Y (unt η) 0 a b
 obtain⟨ts,_,_,_,_⟩:=u5Y (unt η) 0 d f
 simp only[zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] at ns ts H
 have W:N≠0:=by intro z;obtain⟨_,u,v⟩:=H z;exact i.elim (· u) (· v)
 have P:N.natDegree+8<=(y*N+T).natDegree:=gbd (unt η) ns ts W
 have wn:y*N+T≠0:=by intro z;rw[z,natDegree_zero] at P;lia
 change p*N=e*(y*N+T) at c
 change (a*p+b*e)*h+(d*p+f*e)=0 at j
 have I:p≠0:=left_ne_zero_of_mul (show p*N≠0 from c.symm ▸ mul_ne_zero B wn)
 have Q:=congrArg natDegree c
 rw[natDegree_mul I W,natDegree_mul B wn] at Q
 have wg:e.natDegree+8<=p.natDegree:=by lia
 have hp:489<=p.natDegree:=by lia
 have n {r s:F[X]}(ds:s.natDegree<=25)(e0:r*p+s*e=0):r=0/\s=0:=by
  have sz:s=0:=by
   by_contra sn
   have wc:p∣s:=cp.symm.dvd_of_dvd_mul_right ⟨-r,by linear_combination e0⟩
   have:=natDegree_le_of_dvd wc sn
   lia
  rw[sz,zero_mul,add_zero] at e0
  exact⟨(mul_eq_zero.mp e0).resolve_right I,sz⟩
 have k:a*p+b*e≠0:=by
  intro z
  obtain⟨za,zb⟩:=n (db.trans dm) z
  exact i.elim (· za) (· zb)
 have wb:a*f-b*d≠0:=by
  intro z
  rcases i with an|C
  ·have q:a*h+d=0:=by
    apply mul_right_cancel₀ k
    linear_combination a*j-e*z
   have G:=natDegree_mul an hn
   rw[eq_neg_of_add_eq_zero_left q,natDegree_neg] at G
   lia
  have q:b*h+f=0:=by
   apply mul_right_cancel₀ k
   linear_combination b*j+p*z
  have G:=natDegree_mul C hn
  rw[eq_neg_of_add_eq_zero_left q,natDegree_neg] at G
  lia
 have ed:e∣N:=cp.dvd_of_dvd_mul_left ⟨_,c⟩
 obtain⟨M,R⟩:=ed
 have mn:M≠0:=by intro z;apply W;rw[R,z,mul_zero]
 have mt:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ B
  rw[R] at c
  linear_combination -c
 have wd:∀x:F,(derivative l).eval x≠0:=by
  obtain⟨z,zn,H⟩:=u1v η
  intro x;unfold l;rw[H,eval_C];exact zn
 let u:=max (max a.natDegree b.natDegree) (max d.natDegree f.natDegree)
 have mm:M.natDegree<=2*u:=wy (m:=u)
  (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
  (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
  wb U wd mn ⟨e,R.trans (mul_comm _ _)⟩ ⟨p-y*e,mt.trans (mul_comm _ _)⟩
 have dn:N.natDegree=e.natDegree+M.natDegree:=by rw[R,natDegree_mul B mn]
 have dt:T.natDegree<=557+M.natDegree:=by
  have t:(y*e).natDegree<=557:=natDegree_mul_le.trans (by lia)
  have h:(p-y*e).natDegree<=557:=(natDegree_sub_le p (y*e)).trans (max_le (by lia) t)
  rw[mt];exact natDegree_mul_le.trans (Nat.add_le_add h le_rfl)
 have we:64*a.natDegree<=N.natDegree/\64*b.natDegree<=N.natDegree/\N.natDegree%32=0:=wq dl W
 have wf:64*d.natDegree<=T.natDegree/\64*f.natDegree<=T.natDegree/\T.natDegree%32=0:=by
  by_cases z:T=0
  ·have d0:d=0/\f=0:=by
    obtain⟨_,_,_,_,ez⟩:=u5Y (unt η) 0 d f
    simp only[zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] at ez
    exact(ez z).2
   simp[d0.1,d0.2,z]
  exact wq dl z
 have g:u<=8:=by
  clear*-mm dn dt wg dp we wf
  unfold u at *
  lia
 have D:=natDegree_mul k hn
 rw[eq_neg_of_add_eq_zero_left j,natDegree_neg] at D
 have wk:(d*p+f*e).natDegree<=541:=by
  apply le_trans (natDegree_add_le _ _)
  unfold u at g
  exact max_le (natDegree_mul_le.trans (by lia)) (natDegree_mul_le.trans (by lia))
 have o:(a*p+b*e).natDegree<=29:=by lia
 have wl:M.natDegree<=16:=by lia
 by_cases A:a=0
 ·have C:=i.resolve_left (not_not.mpr A)
  rw[A,zero_mul,zero_add,natDegree_mul C B] at o
  have wj:N.natDegree=64*b.natDegree:=by simp[N,A,natDegree_pow]
  have z:N.natDegree=0:=by lia
  have yd:(y*N).natDegree<=32:=natDegree_mul_le.trans (by lia)
  by_cases V:T.natDegree<=32
  ·have:=natDegree_add_le (y*N) T
   lia
  rw[natDegree_add_eq_right_of_natDegree_lt (show (y*N).natDegree<T.natDegree by lia)] at Q
  have be:b.natDegree=0/\e.natDegree=0:=by lia
  have wh:p.natDegree=512:=by lia
  have wa:d.natDegree=0:=by
   by_contra J
   have nd:d≠0:=by intro zz;apply J;rw[zz,natDegree_zero]
   have lf:(f*e).natDegree<=8:=natDegree_mul_le.trans (by unfold u at g;lia)
   have R:=natDegree_mul nd I
   rw[A,zero_mul,zero_add,natDegree_mul C B,
     natDegree_add_eq_left_of_natDegree_lt (show (f*e).natDegree<(d*p).natDegree by lia)] at D
   lia
  apply wC η (d:=d) (f:=f) C be.1 wa (by unfold u at g;omega)
  apply mul_left_cancel₀ B
  rw[mul_zero]
  unfold N T at c
  rw[A,zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] at c
  rw[A,zero_mul,zero_add] at j
  unfold l y at c
  unfold h at j
  rw[show b^65=b^64*b from pow_succ _ _,show d^65=d^64*d from pow_succ _ _]
  generalize b^64=b6 at c ⊢
  generalize d^64=d6 at c ⊢
  generalize f^64=f6 at c ⊢
  linear_combination b6*j-d*c
 have C:b≠0:=by
  intro z
  rw[z,zero_mul,add_zero,natDegree_mul A I] at o
  lia
 have wi:a.natDegree+p.natDegree=b.natDegree+e.natDegree:=by
  by_contra v
  have O:=aJ9 (show (a*p).natDegree≠(b*e).natDegree by
    rw[natDegree_mul A I,natDegree_mul C B];exact v)
  rw[natDegree_mul A I,natDegree_mul C B] at O
  lia
 have w:a.natDegree=0/\b.natDegree=8:=by unfold u at g;lia
 have nd:N.natDegree=512:=by
  have lt:(a^64*l).natDegree<=32:=natDegree_mul_le.trans (by rw[natDegree_pow,w.1,dl])
  have H:(b^64).natDegree=512:=by rw[natDegree_pow,w.2]
  unfold N
  rw[natDegree_add_eq_right_of_natDegree_lt (by lia),H]
 have S:(unt η).δ≠0:=(map_ne_zero η).mpr
    (show iU 13452271917889840253≠0 from by decide+kernel)
 have J:(y*N+T).natDegree≠520:=wB (d:=d) (f:=f) (unt η) S w.1 w.2
 lia
private lemma wm{m:ℕ}{a:F[X]}{x:F}(u:a.eval x=0)(d:a.natDegree<=m):
 ∃r:F[X],a=(Polynomial.X-C x)*r/\r.natDegree<=m-1/\(a≠0->0<m):=by
 obtain⟨r,e⟩:=dvd_iff_isRoot.mpr (show a.IsRoot x from u)
 refine⟨r,e,?_⟩
 by_cases b:r=0
 ·simp[b] at e
  simp[b,e]
 rw[e,natDegree_mul (X_sub_C_ne_zero x) b,natDegree_X_sub_C] at d
 exact⟨by omega,fun _=>by omega⟩
private lemma wv{R:Type*} [CommRing R]{r p e h A B D E:R}
 (h0:((r*A)*p+(r*B)*e)*h+((r*D)*p+(r*E)*e)=0):
 r*((A*p+B*e)*h+(D*p+E*e))=0:=by
 rw[<-h0];ring
private lemma wu{R:Type*} [CommRing R]{r p e l y A B D E:R}
 (h0:p*((r*A)^64*l+(r*B)^64)=e*(y*((r*A)^64*l+(r*B)^64)+((r*D)^64*l+(r*E)^64))):
 r^64*(p*(A^64*l+B^64))=r^64*(e*(y*(A^64*l+B^64)+(D^64*l+E^64))):=by
 rw[mul_pow,mul_pow,mul_pow,mul_pow] at h0
 generalize r^64=q at h0 ⊢
 generalize A^64=a6 at h0 ⊢
 generalize B^64=b6 at h0 ⊢
 generalize D^64=d6 at h0 ⊢
 generalize E^64=e6 at h0 ⊢
 calc q*(p*(a6*l+b6))
   = p*(q*a6*l+q*b6):=by ring
  _=e*(y*(q*a6*l+q*b6)+(q*d6*l+q*e6)):=h0
  _=q*(e*(y*(a6*l+b6)+(d6*l+e6))):=by ring
private lemma ww[IsAlgClosed F](η:BF64 →+* F)
 {e p a b d f:F[X]}{m:ℕ}
 (r:IsCoprime e p)(u:e≠0)(top:489<=max p.natDegree e.natDegree)
 (t:p.natDegree<=533)(s:e.natDegree<=533)(o:m<=25)
 (j:a.natDegree<=m)(db:b.natDegree<=m)(l:d.natDegree<=m)(n:f.natDegree<=m)
 (k:a≠0\/b≠0)
 (h:(a*p+b*e)*linear η aph+(d*p+f*e)=0)
 (g:p*(a^64*linear η ueg+b^64)=
  e*(linear η akR*(a^64*linear η ueg+b^64)+(d^64*linear η ueg+f^64))):False:=by
 induction m generalizing a b d f with
 | zero=>
  by_cases c:∀x:F,a.eval x=0->b.eval x=0->d.eval x=0->f.eval x=0->False
  ·exact wt η r u top t s o j db l n k c h g
  push Not at c
  obtain⟨x,za,zb,_,_,_⟩:=c
  obtain⟨_,_,_,ha⟩:=wm za j
  obtain⟨_,_,_,hb⟩:=wm zb db
  exact Nat.lt_irrefl 0 (k.elim ha hb)
 | succ m ih=>
  by_cases c:∀x:F,a.eval x=0->b.eval x=0->d.eval x=0->f.eval x=0->False
  ·exact wt η r u top t s o j db l n k c h g
  push Not at c
  obtain⟨x,za,zb,zd,zf,_⟩:=c
  obtain⟨A,ea,ua,_⟩:=wm za j
  obtain⟨B,eb,ub,_⟩:=wm zb db
  obtain⟨D,ed,ud,_⟩:=wm zd l
  obtain⟨E,ee,ue,_⟩:=wm zf n
  apply ih (Nat.le_of_succ_le o) ua ub ud ue
  ·exact k.imp (fun q z=>q (by rw[ea,z,mul_zero])) (fun q z=>q (by rw[eb,z,mul_zero]))
  ·apply mul_left_cancel₀ (X_sub_C_ne_zero x)
   rw[mul_zero]
   rw[ea,eb,ed,ee] at h
   exact wv h
  apply mul_left_cancel₀ (pow_ne_zero 64 (X_sub_C_ne_zero x))
  rw[ea,eb,ed,ee] at g
  exact wu g
lemma eka(η:BF64 →+* F)
 {e p a b d f:F[X]}
 (o:IsCoprime e p)(q:e≠0)(top:489<=max p.natDegree e.natDegree)
 (x:p.natDegree<=533)(v:e.natDegree<=533)
 (s:a.natDegree<=25)(db:b.natDegree<=25)(u:d.natDegree<=25)(w:f.natDegree<=25)
 (r:a≠0\/b≠0)
 (h:(a*p+b*e)*linear η aph+(d*p+f*e)=0)
 (g:p*(a^64*linear η ueg+b^64)=
  e*(linear η akR*(a^64*linear η ueg+b^64)+(d^64*linear η ueg+f^64))):False:=by
 let L:=AlgebraicClosure F
 let σ:=algebraMap F L
 let φ:F[X]→+*L[X]:=mapRingHom σ
 have j {a:F[X]}(n:a≠0):φ a≠0:=(Polynomial.map_ne_zero_iff σ.injective).mpr n
 have c (a:F[X]):(φ a).natDegree=a.natDegree:=natDegree_map σ
 have k (hs:List BF64):φ (linear η hs)=linear (σ.comp η) hs:=by
  unfold linear
  rw[bsz]
  have l:φ.comp (C.comp η)=C.comp (σ.comp η):=by ext t;simp[φ]
  rw[l];simp[φ]
 apply ww (m:=25) (a:=φ a) (b:=φ b) (d:=φ d) (f:=φ f)
   (σ.comp η) (o.map φ) (j q) (by rwa[c,c]) (by rwa[c]) (by rwa[c])
   le_rfl (by rwa[c]) (by rwa[c]) (by rwa[c]) (by rwa[c]) (r.imp j j)
 ·simpa only[map_add,map_mul,map_pow,map_zero,k] using congrArg φ h
 simpa only[map_add,map_mul,map_pow,k] using congrArg φ g
end
end ProximityPrize.SubmissionBinaryLower.DE.H71
end
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE.H71
open Polynomial Fq J65 A67
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open uoI
private lemma wp(i:ℕ)(p q:F[X]):
  residue 64 i (p*q^64)=residue 64 i p*q^64:=by
 ext n
 rw[coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 ·apply Finset.sum_congr rfl
  rintro⟨u,v⟩ mem
  have a:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^64).coeff v=0
  ·rw[z,mul_zero,mul_zero]
  obtain⟨k,hk,_⟩:=uiL q 6 v z
  norm_num at hk
  rw[coeff_residue,ite_eq_left (show u%64=i by lia)]
 symm
 apply Finset.sum_eq_zero
 rintro⟨u,v⟩ mem
 have a:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^64).coeff v=0
 ·rw[z,mul_zero]
 obtain⟨k,hk,_⟩:=uiL q 6 v z
 norm_num at hk
 rw[coeff_residue,ite_eq_right (show u%64≠i by lia),zero_mul]
private lemma wx[PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>
  obtain⟨a,ea⟩:=hp
  obtain⟨b,eb⟩:=hq
  exact⟨a+b,by rw[residue_add,ea,eb,show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c=>
  by_cases e:n%64=i
  ·have h:residue 64 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp[coeff_residue,e]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[6]) c
   have d:z^64=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 6
   refine⟨C z*Polynomial.X^(n/64),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/64*64=n by omega]
  refine⟨0,?_⟩
  rw[zero_pow (by decide:(64:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  ·subst j;simp[coeff_residue,e]
  simp[coeff_residue,coeff_monomial,k]
private lemma wo[PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64/\64*q.natDegree<=p.natDegree:=by
 obtain⟨q,e⟩:=wx i p
 refine⟨q,e,?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have a:(residue 64 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j b
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt b]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at a
 omega
private lemma wF{A B:F[X]}(b:A≠0\/B≠0):
 ∃ i:ℕ,residue 64 i A≠0\/residue 64 i B≠0:=by
 have a (x:F[X])(nx:x≠0):residue 64 (x.natDegree%64) x≠0:=by
  intro z
  have w:=congrArg (fun p:F[X]=>p.coeff x.natDegree) z
  simp only[coeff_residue,ite_true,coeff_zero] at w
  exact leadingCoeff_ne_zero.mpr nx w
 rcases b with h|h
 ·exact⟨_,Or.inl (a _ h)⟩
 exact⟨_,Or.inr (a _ h)⟩
private lemma wr{A B a b:F[X]}{i:ℕ}(p e:F[X])
 (c:residue 64 i A=Polynomial.X^i*a^64)
 (d:residue 64 i B=Polynomial.X^i*b^64):
 residue 64 i (A*p^64+B*e^64)=Polynomial.X^i*(a*p+b*e)^64:=by
 rw[residue_add,wp,wp,c,d]
 rw[show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2]
 ring
private lemma wz[PerfectRing F 2](η:BF64 →+* F)
 {A B D E p e:F[X]}
 (H:A.natDegree<=1663)(I:B.natDegree<=1663)
 (J:D.natDegree<=1663)(M:E.natDegree<=1663)
 (P:p.natDegree<=533)(O:e.natDegree<=533)(g:489<=max p.natDegree e.natDegree)
 (Q:e≠0)(C:IsCoprime (e^64) (p^64))
 (c:A*linear η ueg+B≠0)
 (s:(A*p^64+B*e^64)*(linear η aph)^64+(D*p^64+E*e^64)=0)
 (o:p*(A*linear η ueg+B)=
  e*(linear η akR*(A*linear η ueg+B)+(D*linear η ueg+E))):False:=by
 obtain⟨i,hi⟩:=wF (A:=A) (B:=B) (by by_contra! h;simp[h.1,h.2] at c)
 obtain⟨a,ea,da⟩:=wo i A
 obtain⟨b,eb,db⟩:=wo i B
 obtain⟨d,ed,dd⟩:=wo i D
 obtain⟨f,ef,df⟩:=wo i E
 let h:=linear η aph
 let y:=linear η akR
 let l:=linear η ueg
 have m:(a*p+b*e)*h+(d*p+f*e)=0:=by
  have q:=congrArg (residue 64 i) s
  have S:residue 64 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,wp,wr _ _ ea eb,wr _ _ ed ef,S,mul_assoc,<-mul_add] at q
  have v:=(mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
  apply eq_zero_of_pow_eq_zero (n:=2^6)
  rw[add_pow_char_pow _ _ 2,mul_pow]
  exact v
 have G:=congrArg (fun z:F[X]=>z^(2^6)) m
 rw[add_pow_char_pow _ _ 2,mul_pow,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,
   mul_pow,mul_pow,mul_pow,mul_pow,zero_pow (by decide:(2^6:ℕ)≠0),show (2^6:ℕ)=64 by decide] at G
 let N:=a^64*l+b^64
 let T:=d^64*l+f^64
 have w:12800<max (p^64).natDegree (e^64).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 have t:(A*l+B)*T=(D*l+E)*N:=by
  have r:=A73.eh4 (A:=0) (D:=0) (a:=0) (d:=0) C w (by simp) (H.trans oQ) (I.trans oQ) (by simp) (J.trans oQ) (M.trans oQ)
   (by simp) (show (a^64).natDegree<=6400 by rw[natDegree_pow];omega)
   (show (b^64).natDegree<=6400 by rw[natDegree_pow];omega)
   (by simp) (show (d^64).natDegree<=6400 by rw[natDegree_pow];omega)
   (show (f^64).natDegree<=6400 by rw[natDegree_pow];omega) (by
    unfold VT
    change (A*p^64+B*e^64)*h^64+(D*p^64+E*e^64)=0 at s
    linear_combination (e^64)^2*((A*p^64+B*e^64)*G-(a^64*p^64+b^64*e^64)*s)) l
  simpa only[VT,zero_mul,zero_add,one_pow,mul_one,N,T] using r
 have k:p*N=e*(y*N+T):=by
  change p*(A*l+B)=e*(y*(A*l+B)+(D*l+E)) at o
  apply mul_left_cancel₀ c
  change (A*l+B)*_=(A*l+B)*_
  linear_combination N*o-e*t
 have R:a≠0\/b≠0:=by
  rcases hi with u|v
  ·exact .inl (by intro x;apply u;simp[ea,x])
  exact .inr (by intro x;apply v;simp[eb,x])
 have j:IsCoprime e p:=(IsCoprime.pow_iff (by decide:0<(64:ℕ)) (by decide:0<(64:ℕ))).mp C
 exact eka η j Q g P O oT oT oT oT R m k
lemma iNG[PerfectRing F 2](η:BF64 →+* F)
 {A B D E p e u:F[X]}
 (s:e≠0)(j:IsCoprime (e^64) (p^64))
 (t:u=linear η ueg*e^64+p^64)
 (k:A.natDegree<=1599)(v:B.natDegree<=1599)
 (w:D.natDegree<=1599)(x:E.natDegree<=1599)
 (q:p.natDegree<=533)(n:e.natDegree<=533)(b:489<=max p.natDegree e.natDegree)
 (g:B≠0)
 (c:linear η ujv*(A*u+B*e^64)+(D*u+E*e^64)=0)
 (d:p*B=e*E):False:=by
 let y:=linear η akR
 let h:=linear η aph
 let l:=linear η ueg
 let V:=A*l+B
 let W:=D*l+E
 have G:y.natDegree<=32:=ujC η akR 5 oQ
 have z:l.natDegree<=32:=ujC η ueg 5 oQ
 have r:V.natDegree<=1631:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans oT) oT)
 have C:W.natDegree<=1631:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans oT) oT)
 have m:(D+A*y).natDegree<=1663:=(natDegree_add_le _ _).trans
  (max_le oT (natDegree_mul_le.trans oT))
 have o:(W+V*y).natDegree<=1663:=(natDegree_add_le _ _).trans
  (max_le oT (natDegree_mul_le.trans oT))
 have a:A*l+V=B:=by unfold V;rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 apply wz η (k.trans oQ) (r.trans oQ) m o q n b s j
 ·exact a.symm ▸ g
 ·rw[bdT η,t] at c
  change (y+h^64)*(A*(l*e^64+p^64)+B*e^64)+(D*(l*e^64+p^64)+E*e^64)=0 at c
  change (A*p^64+V*e^64)*h^64+((D+A*y)*p^64+(W+V*y)*e^64)=0
  unfold V W
  linear_combination c
 change p*(A*l+V)=e*(y*(A*l+V)+((D+A*y)*l+(W+V*y)))
 have f:(D+A*y)*l+(W+V*y)=E+B*y:=by
  unfold V W;ring_nf;simp[CharTwo.two_eq_zero]
 rw[a,f,mul_comm B y,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 exact d
end
end ProximityPrize.SubmissionBinaryLower.DE.H71
end
section
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K}{P D:ℕ}{h l p:K[X]}
open Fq J65 A67
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK ujv
local notation "loK" => linear ηK ueg
private lemma wD(f:Frame S 64 32768 hiK loK p)
 (Q:31296<=S.U.natDegree)(P:S.U.natDegree<=34175)
 (r:max S.e.natDegree p.natDegree<=533)
 {B:ℕ}(c:533+1599<=B)(N:¬Witness S B)
 (w:Fin 2->Bool->K[X])(g:∀j i,(w j i).natDegree<=1599)
 (h:(∑j:Fin 2,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(1-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ
 change (∑j:Fin 2,(w j true+hiK*w j false)*v^j.val*S.U^(1-j.val))=0 at h
 rw[Fin.sum_univ_two] at h
 change (w 0 true+hiK*w 0 false)*v^0*S.U^1+(w 1 true+hiK*w 1 false)*v^1*S.U^0=0 at h
 have n:S.U∣w 1 true+hiK*w 1 false:=by
  apply f.redU.dvd_of_dvd_mul_right
  refine⟨-(w 0 true+hiK*w 0 false),?_⟩
  change _*v=_
  linear_combination h
 have k:p*w 1 false=S.e*w 1 true:=by
  let a:=w 1 true
  let b:=w 1 false
  have s:=g 1 true
  have t:=g 1 false
  change a.natDegree<=1599 at s
  change b.natDegree<=1599 at t
  change S.U∣a+hiK*b at n
  have h:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have l:S.e*a-p*b=0:=by
   by_contra o
   apply N
   apply f.witness
   refine⟨1,by decide,_,o,?_,?_⟩
   ·rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans r) s).trans c))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans r) t).trans c))))
   intro R _ _ σ x y nil G H _
   rw[pow_one] at nil
   rw[nil,add_zero,h]
   obtain⟨z,hz⟩:=n
   rw[hz]
   change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
   rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,G,H,zero_mul,zero_mul,mul_zero,sub_zero]
  exact(sub_eq_zero.mp l).symm
 have d:hiK*(w 0 false*S.U+w 1 false*v)+(w 0 true*S.U+w 1 true*v)=0:=by
  linear_combination h
 have top:S.U.natDegree=max (64*S.e.natDegree+32) (64*p.natDegree):=f.top
 have D:IsCoprime (S.e^64) (p^64):=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have z:w 1 false=0:=by
  by_contra O
  have u:=f.eu
  rw[f.len] at u
  unfold v at d
  rw[f.len] at d
  exact H71.iNG ηK f.en D u (g 0 false) (g 1 false) (g 0 true) (g 1 true)
   oT oT oT O d k
 have C:w 1 true=0:=by
  rw[z,mul_zero] at k
  exact(mul_eq_zero.mp k.symm).resolve_left f.en
 have q:hiK*w 0 false+w 0 true=0:=by
  apply mul_right_cancel₀ f.un
  rw[z,C] at d
  linear_combination d
 have A:w 0 false=0:=by
  by_contra o
  have I:(hiK).natDegree=32768:=Kt ηK ujv 15 oQ (by decide+kernel)
  have M:hiK≠0:=by intro zero;rw[zero,natDegree_zero] at I;omega
  have m:=natDegree_mul M o
  rw[eq_neg_of_add_eq_zero_left q,natDegree_neg] at m
  have:=g 0 true
  omega
 rw[A,mul_zero,zero_add] at q
 intro j i
 fin_cases j<;>cases i
 ·exact A
 ·exact q
 ·exact z
 ·exact C
lemma Frame.jei(f:Frame S 64 32768 hiK loK p)
 (lo:31296<=S.U.natDegree)(F:S.U.natDegree<=34175)
 (k n c r B:ℕ)(N:k<=1599)(O:n=1)(M:c<=533)
 (d:max S.e.natDegree p.natDegree<=c)
 (a:533+1599<=B)(m:0<r)(wa:r<=64)
 (high:32768+k+n*S.U.natDegree<(B+1)*r)
 (b:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have T:(hiK).natDegree=32768:=Kt ηK ujv 15 oQ (by decide+kernel)
 by_contra o
 have G:GQ S 1 0 c (1:K[X]):=by
  refine⟨OX S.e,(aev S.e).trans ((le_max_left _ _).trans d),?_⟩
  intro R _ _ σ x y nil h Q V
  rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 have J:GQ S 1 0 c hiK:=by
  refine⟨OX S.e*C hiK-OX p,?_,?_⟩
  ·apply(natDegree_sub_le _ _).trans
   apply le_trans _ d
   apply max_le_max _ (aev p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (aev S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil h Q V
  rw[f.ej,eval₂_add,eval₂_mul] at h
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,ajZ,ats]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination h
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have D:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool×Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1*Polynomial.X^i.2.val
 let R (z:Fin (n+1)×I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1)×I):GQ S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:GQ S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact G;exact J
  have p1:GQ S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1)×I):(R z).natDegree<=32768+k+n*S.U.natDegree:=by
  have s:(pick (1:K[X]) hiK z.2.1).natDegree<=32768:=by unfold pick;split;simp;exact T.le
  have A:(H z.2).natDegree<=32768+k:=natDegree_mul_le.trans
    (Nat.add_le_add s (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply(Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add A ((Nat.add_le_add (Nat.mul_le_mul_left _ D) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have l (u:Fin (n+1)×I->K)(ne:u≠0):(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1))(i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have P (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool×Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have q:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[P] at q
  subst n
  have z:=wD f lo F (d.trans M) a o w
   (fun _ _=>(arF _).trans N) q
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1)×I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using b
 obtain⟨g,gn,dg,hg⟩:=atq S R 1 (n*S.ℓ) (c+k) r _ pk top l (by rwa[f.len]) nc
 exact o (f.witness ⟨r,m,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.DE
section WideLayers71
set_option maxHeartbeats 580000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K}{P D:ℕ}{p:K[X]}
open Fq
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK ujv
local notation "loK" => linear ηK ueg
lemma Frame.fyq(f:Frame S 64 32768 hiK loK p)
  (a:S.U.Separable)(r:17248<=S.U.natDegree)(q:S.U.natDegree<=65536):
  ∃ M:ℕ,Witness S M/\576*M<=2097152+265*S.U.natDegree:=by
 have j:(hiK).natDegree=32768:=Kt ηK ujv 15 oQ (by decide+kernel)
 have top:S.U.natDegree=max (64*S.e.natDegree+32) (64*p.natDegree):=f.top
 let c:=S.U.natDegree/64
 have g:max S.e.natDegree p.natDegree<=c:=by unfold c;omega
 have m:269<=c/\64*c<=S.U.natDegree/\S.U.natDegree<64*c+64:=by unfold c;omega
 let M:=if S.U.natDegree<=34175 then (32768+S.U.natDegree+3*c)/3 else 32768+c
 have l:Witness S M:=by
  unfold M
  split
  case isFalse=>
   have n:=f.jd
   apply f.witness
   refine⟨1,by decide,S.J,f.jn,by omega,?_⟩
   intro R _ _ σ x y nil o _ _
   rw[pow_one] at nil
   rwa[nil,add_zero]
  by_cases h:31296<=S.U.natDegree
  ·exact f.jei h oT (3*c) 1 c 3 _ oT rfl oT g
    oT oQ oQ oT oT
  exact f.witness (f.u8T j 1 c (3*c) 3 _ g oT oT
    oQ oQ oT oT)
 let k:=49*c/43
 let N:=(32768+k+45*S.U.natDegree)/49
 have b:=f.ujm a j l c k 45 49 N g
   (by unfold M k;split<;>omega) (by unfold N k;omega) oQ oQ
   (by unfold N;omega) (by unfold k;omega)
 let R:=(32768+2*c+30*S.U.natDegree)/40
 have d:=f.ujm a j b c (2*c) 30 40 R g
   (by unfold N k;omega) (by unfold R;omega) oQ oQ
   (by unfold R;omega) oT
 let T:=(32768+9*c+4*S.U.natDegree)/9
 have last:=f.ujm a j d c (9*c) 4 9 T g
   (by unfold R;omega) (by unfold T;omega) oQ oQ
   (by unfold T;omega) oT
 exact⟨T,last,by unfold T;omega⟩
end
end ProximityPrize.SubmissionBinaryLower.DE
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE
open Fq Polynomial ubl lY Fl ubQ jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
lemma iIs(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(n:J≠0)(k:e≠0)
  (l:A.tA B=J^(2^4))(j:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (b:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  65536<=(U.natDegree:ℤ)\/(U.natDegree:ℤ)<=17248 \/
    1088*Sw (A.tA B) U b<=2097152+529*(U.natDegree:ℤ):=by
 intro U
 obtain⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 4 J e n k l j num b ueg ujv 32768
  oQ (Kt emb ueg 5 oQ (by decide+kernel)) b9U
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top
 by_cases o:65536<=S.U.natDegree
 ·left;omega
 right
 by_cases r:S.U.natDegree<=17248
 ·left;omega
 right
 let c:=S.U.natDegree/64
 have h:max S.e.natDegree a.natDegree<=c:=by unfold c;omega
 have m:(linear emb ujv).natDegree=32768:=Kt emb ujv 15 oQ (by decide+kernel)
 obtain⟨M,hM,MS⟩:=f.fyq sep oT oT
 let N:=(32768+17*c+8*S.U.natDegree)/17
 have d:=f.ujm sep m hM c (17*c) 8 17 N h (by unfold c;omega)
   (by unfold N c;omega) oQ oQ (by unfold N;omega) oT
 have g:=bound N d
 unfold N c at g
 omega
lemma fJG(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(n:J≠0)(k:e≠0)
  (l:A.tA B=J^(2^4))(j:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (b:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  65536<=(U.natDegree:ℤ)\/(U.natDegree:ℤ)<17248 \/
    4096*Sw (A.tA B) U b<=2097152+2131*(U.natDegree:ℤ):=by
 intro U
 obtain⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 4 J e n k l j num b ueg ujv 32768
  oQ (Kt emb ueg 5 oQ (by decide+kernel)) b9U
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top
 by_cases o:65536<=S.U.natDegree
 ·left;omega
 right
 by_cases r:S.U.natDegree<17248
 ·left;omega
 right
 let c:=S.U.natDegree/64
 have h:max S.e.natDegree a.natDegree<=c:=by unfold c;omega
 have m:(linear emb ujv).natDegree=32768:=Kt emb ujv 15 oQ (by decide+kernel)
 obtain⟨M,hM,MS⟩:=f.fyq sep oT oT
 let N:=(32768+19*c+33*S.U.natDegree)/64
 have d:=f.ujm sep m hM c (19*c) 33 64 N h (by unfold c;omega)
   (by unfold N c;omega) oQ oQ (by unfold N;omega) oT
 have g:=bound N d
 unfold N c at g
 omega
lemma fPc(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(o:J≠0)(l:e≠0)
  (m:A.tA B=J^(2^4))(k:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (b:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  65536<=(U.natDegree:ℤ) \/
    320*Sw (A.tA B) U b<=2097152+133*(U.natDegree:ℤ) /\
     ((U.natDegree:ℤ)<17248 \/
       576*Sw (A.tA B) U b<=2097152+265*(U.natDegree:ℤ)):=by
 intro U
 obtain⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 4 J e o l m k num b ueg ujv 32768
  oQ (Kt emb ueg 5 oQ (by decide+kernel)) b9U
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top
 by_cases r:65536<=S.U.natDegree
 ·left;omega
 right
 have n:(linear emb ujv).natDegree=32768:=Kt emb ujv 15 oQ (by decide+kernel)
 by_cases h:17248<=S.U.natDegree
 ·obtain⟨M,hM,MS⟩:=f.fyq sep h oT
  have:=bound M hM
  omega
 let c:=S.U.natDegree/64
 let M:=(32768+5*c+2*S.U.natDegree)/5
 by_cases j:15776<=S.U.natDegree
 ·have d:=f.drT j oT (5*c) 2 c 5 M
    (by unfold c;omega) rfl (by unfold c;omega) (by unfold c;omega)
    oT oQ oQ oT oT
  have g:=bound _ d
  unfold M c at g
  omega
 have d:=f.u0e n c (5*c) 2 5 M
   (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
   oQ oQ oT oT
 have g:=bound _ d
 unfold M c at g
 omega
lemma uA2f(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(j:J≠0)(f:e≠0)
  (g:A.tA B=J^(2^4))(d:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (a:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  65536<=(U.natDegree:ℤ) \/
    320*Sw (A.tA B) U a<=2097152+133*(U.natDegree:ℤ) /\
     ((U.natDegree:ℤ)<=17248 \/
       576*Sw (A.tA B) U a<=2097152+265*(U.natDegree:ℤ)):=by
 intro U
 rcases fPc A B J e j f g d num a with h|⟨c,k|b⟩
 ·exact Or.inl h
 ·exact Or.inr ⟨c,Or.inl (le_of_lt k)⟩
 ·exact Or.inr ⟨c,Or.inr b⟩
lemma k25(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(g:J≠0)(c:e≠0)
  (d:A.tA B=J^(2^4))(b:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (a:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  32767<=(U.natDegree:ℤ) \/
    320*Sw (A.tA B) U a<=2097152+133*(U.natDegree:ℤ) /\
     ((U.natDegree:ℤ)<=17248 \/
       576*Sw (A.tA B) U a<=2097152+265*(U.natDegree:ℤ)):=by
 intro U
 rcases uA2f A B J e g c d b num a with f|h
 ·exact .inl ((by decide:(32767:ℤ)<=65536).trans f)
 exact .inr h
end ProximityPrize.SubmissionBinaryLower.DE
end
end WideLayers71
end
section
set_option maxHeartbeats 1200000
namespace ugh
