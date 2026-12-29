import ProximityPrize.SubmissionBinaryLower.ProjectU73
import ProximityPrize.SubmissionBinaryLower.Unit67
import ProximityPrize.SubmissionBinaryLower.JQuart65
import ProximityPrize.SubmissionBinaryLower.JointMain67
import ProximityPrize.SubmissionBinaryLower.CapsBilling65
import ProximityPrize.SubmissionBinaryLower.TAsymJet70
import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.FlatPoint74
import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.ThinSite69
set_option Elab.async false
set_option linter.all false
noncomputable section
section
section
namespace ProximityPrize.SubmissionBinaryLower.ucG.H71
open Polynomial ucw A67
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
set_option maxHeartbeats 1800000
private theorem twice {a b l:F[X]} {x:F} (dl:(derivative l).eval x≠0)
 (dv:(Polynomial.X-C x)^2∣a^64*l+b^64):
 a.eval x=0 /\ b.eval x=0:=by
 have roots (u:F[X]) (hu:(Polynomial.X-C x)^2∣u) : u.eval x=0 /\ (derivative u).eval x=0:=by
  obtain ⟨z,rfl⟩:=hu
  rw[pow_two]
  simp[derivative_mul]
 obtain ⟨e,h⟩:=roots _ dv
 simp only[map_add,derivative_mul,u0E,zero_mul,zero_add,add_zero,eval_mul,eval_pow] at h
 have az:a.eval x=0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_right dl)
 simp only[eval_add,eval_mul,eval_pow,az,zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] at e
 exact ⟨az,eq_zero_of_pow_eq_zero e⟩
private theorem height [IsAlgClosed F] {a b d f l M:F[X]} {m:ℕ}
 (da:a.natDegree<=m) (db:b.natDegree<=m) (dd:d.natDegree<=m) (df:f.natDegree<=m)
 (dn:a*f-b*d≠0)
 (prim:∀x:F,a.eval x=0->b.eval x=0->d.eval x=0->f.eval x=0->False)
 (dl:∀x:F,(derivative l).eval x≠0)
 (mn:M≠0) (inN:M∣a^64*l+b^64) (inT:M∣d^64*l+f^64):
 M.natDegree<=2*m:=by
 classical
 have cap (x:F):M.rootMultiplicity x<=1:=by
  by_contra! bad
  have dv:(Polynomial.X-C x)^2∣M:=(le_rootMultiplicity_iff mn).mp (by omega)
  obtain ⟨za,zb⟩:=twice (dl x) (dvd_trans dv inN)
  obtain ⟨zd,zf⟩:=twice (dl x) (dvd_trans dv inT)
  exact prim x za zb zd zf
 have sub:M∣a*f-b*d:=by
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots mn
  apply Multiset.le_iff_count.mpr
  intro x
  rw[count_roots,count_roots]
  by_cases z:M.eval x=0
  ·have vanish {u:F[X]} (d:M∣u):u.eval x=0:=by
    obtain ⟨r,rfl⟩:=d;rw[eval_mul,z,zero_mul]
   have v:(a*f-b*d).eval x=0:=by
    have s:=vanish inN
    have t:=vanish inT
    simp only[eval_add,eval_mul,eval_pow] at s t
    apply eq_zero_of_pow_eq_zero (n:=2^6)
    rw[eval_sub,eval_mul,eval_mul,sub_pow_char_pow _ _ 6,mul_pow,mul_pow]
    change a.eval x ^64*f.eval x ^64 - b.eval x ^64*d.eval x ^64=0
    linear_combination (a.eval x)^64*t-(d.eval x)^64*s
   have pd:=(rootMultiplicity_pos dn).mpr (show (a*f-b*d).IsRoot x from v)
   have:=cap x
   omega
  rw[rootMultiplicity_eq_zero z];simp
 exact (natDegree_le_of_dvd sub dn).trans ((natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))))
private theorem linDeg {a b l:F[X]} (dl:l.natDegree=32) (nn:a^64*l+b^64≠0):
 64*a.natDegree<=(a^64*l+b^64).natDegree /\
 64*b.natDegree<=(a^64*l+b^64).natDegree /\ (a^64*l+b^64).natDegree%32=0:=by
 have ln:l≠0:=by intro z;rw[z,natDegree_zero] at dl;omega
 by_cases z:a=0
 ·simp [z,natDegree_pow];omega
 have a1:=natDegree_mul (pow_ne_zero 64 z) ln
 rw[natDegree_pow,dl] at a1
 have b1:=natDegree_pow b 64
 rcases lt_or_gt_of_ne (show (a^64*l).natDegree≠(b^64).natDegree by omega) with h|h
 ·rw[natDegree_add_eq_right_of_natDegree_lt h];omega
 rw[natDegree_add_eq_left_of_natDegree_lt h];omega
private theorem uCHu {l y a b d f:F[X]} (s:Shape l y) (δ:s.δ≠0)
 (da:a.natDegree=0) (db:b.natDegree=8) :
 (y*(a^64*l+b^64)+(d^64*l+f^64)).natDegree≠520:=by
 let B:=(C s.γ*b^64+d^64)*l+f^64
 let R:=s.z*b^64+y*(a^64*l)
 have rare:B.natDegree≠528:=by
  have pow:Block (C s.γ*b^64+d^64):=
   Block.add ((show Block (b^64) from ⟨b,rfl⟩).sc _) ⟨d,rfl⟩
  obtain ⟨t,eq⟩:=pow
  unfold B
  rw[eq]
  by_cases z:t^64*l+f^64=0
  ·rw[z,natDegree_zero];decide
  have:= (linDeg s.dl z).2.2
  omega
 have low:R.natDegree<=520:=by
  apply le_trans (natDegree_add_le _ _)
  have v:(a^64*l).natDegree<=32:=natDegree_mul_le.trans (by rw[natDegree_pow,da,s.dl])
  exact max_le (natDegree_mul_le.trans (by rw[s.dz,natDegree_pow,db]))
   (natDegree_mul_le.trans (by rw[s.dy];omega))
 have tn:s.t≠0:=by intro z;have:=s.dt;rw[z,natDegree_zero] at this;omega
 have bn:b≠0:=by intro z;rw[z,natDegree_zero] at db;omega
 have deg:(C s.δ*s.t*b^64).natDegree=528:=by
  rw[natDegree_mul (mul_ne_zero (C_ne_zero.mpr δ) tn) (pow_ne_zero 64 bn),
   natDegree_mul (C_ne_zero.mpr δ) tn,natDegree_C,s.dt,natDegree_pow,db]
 have core:=dom67 (show B.natDegree≠(C s.δ*s.t*b^64).natDegree by omega)
 have iden:y*(a^64*l+b^64)+(d^64*l+f^64)=B+C s.δ*s.t*b^64+R:=by
  unfold B R
  linear_combination (b^64)*s.high
 rw[iden,natDegree_add_eq_left_of_natDegree_lt (by omega)]
 omega
set_option maxRecDepth 6000
private theorem uC8c (x:BF64) (n:ℕ):BF64.powTwoPow x n=x^(2^n):=by
 induction n generalizing x with
 | zero=>simp [BF64.powTwoPow]
 | succ n ih=>rw[BF64.powTwoPow,ih,<-_root_.sq,<-pow_mul,pow_succ']
private theorem uDy8 (η:BF64 →+* F) {b d:F} (bn:b≠0)
 (eq:∀ i : ℕ, 4 <= i -> i <= 5 ->
   b^65*η (atIndex rowH i)+(d*b^64)*η (atIndex rowY i)+d^65*η (atIndex ueg i)=0):False:=by
 let t:=elt 0x17a91302412705d0
 let Δ:=atIndex rowY 4*atIndex ueg 5-atIndex rowY 5*atIndex ueg 4
 have ng:Δ≠0:=by decide +kernel
 have cross:atIndex rowH 4*atIndex ueg 5-atIndex rowH 5*atIndex ueg 4+t*Δ=0:=by
  decide +kernel
 have bad:atIndex rowH 4+t*atIndex rowY 4+t^65*atIndex ueg 4≠0:=by
  have h:BF64.powTwoPow t 6=t^64:=uC8c t 6
  rw[show t^65=t^64*t from pow_succ _ _,<-h]
  decide +kernel
 have r4:=eq 4 le_rfl (by decide)
 have r5:=eq 5 (by decide) le_rfl
 have c:=congrArg η cross
 simp only[map_add,map_sub,map_mul,map_zero] at c
 have v:d=η t*b:=by
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 64 bn) ((map_ne_zero η).mpr ng))
  rw[zero_mul]
  unfold Δ at *
  rw[map_sub,map_mul,map_mul] at c ⊢
  linear_combination η (atIndex ueg 5)*r4-η (atIndex ueg 4)*r5-b^65*c
 rw[v,mul_pow] at r4
 apply bad
 apply η.injective
 simp only[map_add,map_mul,map_pow,map_zero]
 apply mul_left_cancel₀ (pow_ne_zero 65 bn)
 rw[mul_zero]
 linear_combination r4
private theorem uCS7 (η:BF64 →+* F) {b d f:F[X]} (bn:b≠0)
 (db:b.natDegree=0) (dd:d.natDegree=0) (df:f.natDegree<=8)
 (eq:b^65*linear η rowH+(d*b^64)*linear η rowY+d^65*linear η ueg+
  d*f^64+b^64*f=0):False:=by
 obtain ⟨b,rfl⟩:∃u:F,b=C u:=⟨_,eq_C_of_natDegree_eq_zero db⟩
 obtain ⟨d,rfl⟩:∃u:F,d=C u:=⟨_,eq_C_of_natDegree_eq_zero dd⟩
 apply uDy8 η (d:=d) (b:=b) (C_ne_zero.mp bn)
 intro i lo hi
 have mid:8<2^i/\2^i<64:=by interval_cases i <;> decide
 have z:(f^64).coeff (2^i)=0:=by
  by_contra ne
  obtain ⟨k,h,_⟩:=uiL f 6 _ ne
  norm_num at h
  omega
 have q:=congrArg (fun p:F[X]=>p.coeff (2^i)) eq
 simp only[<-map_pow,<-map_mul,coeff_add,coeff_C_mul,uek,z,
  coeff_eq_zero_of_natDegree_lt (df.trans_lt mid.1),mul_zero,add_zero,coeff_zero] at q
 exact q
private theorem core [IsAlgClosed F] (η:BF64 →+* F)
 {e p a b d f:F[X]} {m:ℕ}
 (cp:IsCoprime e p) (en:e≠0) (top:489<=max p.natDegree e.natDegree)
 (dp:p.natDegree<=533) (de:e.natDegree<=533) (dm:m<=25)
 (da:a.natDegree<=m) (db:b.natDegree<=m) (dd:d.natDegree<=m) (df:f.natDegree<=m)
 (nz:a≠0\/b≠0)
 (prim:∀x:F,a.eval x=0->b.eval x=0->d.eval x=0->f.eval x=0->False)
 (low:(a*p+b*e)*linear η rowH+(d*p+f*e)=0)
 (high:p*(a^64*linear η ueg+b^64)=
  e*(linear η rowY*(a^64*linear η ueg+b^64)+(d^64*linear η ueg+f^64))):False:=by
 let l:=linear η ueg
 let y:=linear η rowY
 let h:=linear η rowH
 let N:=a^64*l+b^64
 let T:=d^64*l+f^64
 have dl:l.natDegree=32:=udv η ueg 5 (by decide) (by decide +kernel)
 have dy:y.natDegree=32:=udv η rowY 5 (by decide) (by decide +kernel)
 have dh:h.natDegree=512:=degH67 η
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 obtain ⟨ns,_,_,_,eq⟩:=u5Y (unt η) 0 a b
 obtain ⟨ts,_,_,_,_⟩:=u5Y (unt η) 0 d f
 simp only[zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] at ns ts eq
 have nn:N≠0:=by intro z;obtain ⟨_,u,v⟩:=eq z;exact nz.elim (· u) (· v)
 have grow:N.natDegree+8<=(y*N+T).natDegree:=rise67 (unt η) ns ts nn
 have wn:y*N+T≠0:=by intro z;rw[z,natDegree_zero] at grow;omega
 change p*N=e*(y*N+T) at high
 change (a*p+b*e)*h+(d*p+f*e)=0 at low
 have pn:p≠0:=left_ne_zero_of_mul (show p*N≠0 from high.symm ▸ mul_ne_zero en wn)
 have hdp:=congrArg natDegree high
 rw[natDegree_mul pn nn,natDegree_mul en wn] at hdp
 have gap:e.natDegree+8<=p.natDegree:=by omega
 have hp:489<=p.natDegree:=by omega
 have openrow {r s:F[X]} (ds:s.natDegree<=25) (e0:r*p+s*e=0):r=0/\s=0:=by
  have sz:s=0:=by
   by_contra sn
   have div:p∣s:=cp.symm.dvd_of_dvd_mul_right ⟨-r,by linear_combination e0⟩
   have:=natDegree_le_of_dvd div sn
   omega
  rw[sz,zero_mul,add_zero] at e0
  exact ⟨(mul_eq_zero.mp e0).resolve_right pn,sz⟩
 have live:a*p+b*e≠0:=by
  intro z
  obtain ⟨za,zb⟩:=openrow (db.trans dm) z
  exact nz.elim (· za) (· zb)
 have det:a*f-b*d≠0:=by
  intro z
  rcases nz with an|bn
  ·have q:a*h+d=0:=by
    apply mul_right_cancel₀ live
    linear_combination a*low-e*z
   have dd':=natDegree_mul an hn
   rw[eq_neg_of_add_eq_zero_left q,natDegree_neg] at dd'
   omega
  have q:b*h+f=0:=by
   apply mul_right_cancel₀ live
   linear_combination b*low+p*z
  have dd':=natDegree_mul bn hn
  rw[eq_neg_of_add_eq_zero_left q,natDegree_neg] at dd'
  omega
 have ed:e∣N:=cp.dvd_of_dvd_mul_left ⟨_,high⟩
 obtain ⟨M,mx⟩:=ed
 have mn:M≠0:=by intro z;apply nn;rw[mx,z,mul_zero]
 have mt:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ en
  rw[mx] at high
  linear_combination -high
 have dl':∀x:F,(derivative l).eval x≠0:=by
  obtain ⟨z,zn,eq⟩:=u1v η
  intro x;unfold l;rw[eq,eval_C];exact zn
 let u:=max (max a.natDegree b.natDegree) (max d.natDegree f.natDegree)
 have mm:M.natDegree<=2*u:=height (m:=u) (by unfold u;omega) (by unfold u;omega)
  (by unfold u;omega) (by unfold u;omega) det prim dl' mn ⟨e,mx.trans (mul_comm _ _)⟩
   ⟨p-y*e,mt.trans (mul_comm _ _)⟩
 have dn:N.natDegree=e.natDegree+M.natDegree:=by rw[mx,natDegree_mul en mn]
 have dt:T.natDegree<=557+M.natDegree:=by
  have t:(y*e).natDegree<=557:=natDegree_mul_le.trans (by omega)
  have h:(p-y*e).natDegree<=557:=(natDegree_sub_le p (y*e)).trans (max_le (by omega) t)
  rw[mt];exact natDegree_mul_le.trans (Nat.add_le_add h le_rfl)
 have dn1:64*a.natDegree<=N.natDegree /\ 64*b.natDegree<=N.natDegree /\ N.natDegree%32=0:=linDeg dl nn
 have dt1:64*d.natDegree<=T.natDegree /\ 64*f.natDegree<=T.natDegree /\ T.natDegree%32=0:=by
  by_cases z:T=0
  ·have d0:d=0 /\ f=0:=by
    obtain ⟨_,_,_,_,ez⟩:=u5Y (unt η) 0 d f
    simp only[zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] at ez
    exact (ez z).2
   simp [d0.1,d0.2,z]
  exact linDeg dl z
 have bound:u<=8:=by
  clear * - mm dn dt gap dp dn1 dt1
  unfold u at *
  omega
 have lead:=natDegree_mul live hn
 rw[eq_neg_of_add_eq_zero_left low,natDegree_neg] at lead
 have lim: (d*p+f*e).natDegree<=541:=by
  apply le_trans (natDegree_add_le _ _)
  unfold u at bound
  exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))
 have small:(a*p+b*e).natDegree<=29:=by omega
 have mm':M.natDegree<=16:=by omega
 by_cases az:a=0
 ·have bn:=nz.resolve_left (not_not.mpr az)
  rw[az,zero_mul,zero_add,natDegree_mul bn en] at small
  have dn':N.natDegree=64*b.natDegree:=by simp[N,az,natDegree_pow]
  have z:N.natDegree=0:=by omega
  have yd:(y*N).natDegree<=32:=natDegree_mul_le.trans (by omega)
  by_cases hsmall:T.natDegree<=32
  ·have:=natDegree_add_le (y*N) T
   omega
  rw[natDegree_add_eq_right_of_natDegree_lt (show (y*N).natDegree<T.natDegree by omega)] at hdp
  have be:b.natDegree=0/\e.natDegree=0:=by omega
  have pdeg:p.natDegree=512:=by omega
  have dd0:d.natDegree=0:=by
   by_contra bad
   have nd:d≠0:=by intro zz;apply bad;rw[zz,natDegree_zero]
   have lf:(f*e).natDegree<=8:=natDegree_mul_le.trans (by unfold u at bound;omega)
   have mx:=natDegree_mul nd pn
   rw[az,zero_mul,zero_add,natDegree_mul bn en,
     natDegree_add_eq_left_of_natDegree_lt (show (f*e).natDegree<(d*p).natDegree by omega)] at lead
   omega
  apply uCS7 η (d:=d) (f:=f) bn be.1 dd0 (by unfold u at bound;omega)
  apply mul_left_cancel₀ en
  rw[mul_zero]
  unfold N T at high
  rw[az,zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] at high
  rw[az,zero_mul,zero_add] at low
  unfold l y at high
  unfold h at low
  linear_combination b^64*low-d*high
 have bn:b≠0:=by
  intro z
  rw[z,zero_mul,add_zero,natDegree_mul az pn] at small
  omega
 have same:a.natDegree+p.natDegree=b.natDegree+e.natDegree:=by
  by_contra v
  have both:=dom67 (show (a*p).natDegree≠(b*e).natDegree by
    rw[natDegree_mul az pn,natDegree_mul bn en];exact v)
  rw[natDegree_mul az pn,natDegree_mul bn en] at both
  omega
 have abs:a.natDegree=0 /\ b.natDegree=8:=by unfold u at bound;omega
 have nd:N.natDegree=512:=by
  have lt:(a^64*l).natDegree<=32:=natDegree_mul_le.trans (by rw[natDegree_pow,abs.1,dl])
  have eq:(b^64).natDegree=512:=by rw[natDegree_pow,abs.2]
  unfold N
  rw[natDegree_add_eq_right_of_natDegree_lt (by omega),eq]
 have nzδ:(unt η).δ≠0:=(map_ne_zero η).mpr
    (show elt 0xbab012093fc9647d≠0 from by decide +kernel)
 have bad:(y*N+T).natDegree≠520:=uCHu (d:=d) (f:=f) (unt η) nzδ abs.1 abs.2
 omega
private theorem unU {m:ℕ} {a:F[X]} {x:F} (u:a.eval x=0) (d:a.natDegree<=m):
 ∃r:F[X],a=(Polynomial.X-C x)*r /\ r.natDegree<=m-1 /\ (a≠0->0<m):=by
 obtain ⟨r,e⟩:=dvd_iff_isRoot.mpr (show a.IsRoot x from u)
 refine ⟨r,e,?_⟩
 by_cases zr:r=0
 ·simp [zr] at e
  simp [zr,e]
 rw[e,natDegree_mul (X_sub_C_ne_zero x) zr,natDegree_X_sub_C] at d
 exact ⟨by omega,fun _=>by omega⟩
private theorem minimal [IsAlgClosed F] (η:BF64 →+* F)
 {e p a b d f:F[X]} {m:ℕ}
 (cp:IsCoprime e p) (en:e≠0) (top:489<=max p.natDegree e.natDegree)
 (dp:p.natDegree<=533) (de:e.natDegree<=533) (dm:m<=25)
 (da:a.natDegree<=m) (db:b.natDegree<=m) (dd:d.natDegree<=m) (df:f.natDegree<=m)
 (nz:a≠0\/b≠0)
 (low:(a*p+b*e)*linear η rowH+(d*p+f*e)=0)
 (high:p*(a^64*linear η ueg+b^64)=
  e*(linear η rowY*(a^64*linear η ueg+b^64)+(d^64*linear η ueg+f^64))):False:=by
 induction m using Nat.strong_induction_on generalizing a b d f with
 | ind m ih=>
  by_cases prim:∀x:F,a.eval x=0->b.eval x=0->d.eval x=0->f.eval x=0->False
  ·exact core η cp en top dp de dm da db dd df nz prim low high
  push Not at prim
  obtain ⟨x,za,zb,zd,zf,_⟩:=prim
  obtain ⟨A,ea,ua,ha⟩:=unU za da
  obtain ⟨B,eb,ub,hb⟩:=unU zb db
  obtain ⟨D,ed,ud,_⟩:=unU zd dd
  obtain ⟨E,ee,ue,_⟩:=unU zf df
  have pos:0<m:=nz.elim ha hb
  apply ih (m-1) (by omega) (by omega) ua ub ud ue
  ·exact nz.imp (fun q z=>q (by rw[ea,z,mul_zero])) (fun q z=>q (by rw[eb,z,mul_zero]))
  ·apply mul_left_cancel₀ (X_sub_C_ne_zero x)
   rw[ea,eb,ed,ee] at low
   linear_combination low
  apply mul_left_cancel₀ (pow_ne_zero 64 (X_sub_C_ne_zero x))
  rw[ea,eb,ed,ee] at high
  simp only[mul_pow] at high
  linear_combination high
theorem reject (η:BF64 →+* F)
 {e p a b d f:F[X]}
 (cp:IsCoprime e p) (en:e≠0) (top:489<=max p.natDegree e.natDegree)
 (dp:p.natDegree<=533) (de:e.natDegree<=533)
 (da:a.natDegree<=25) (db:b.natDegree<=25) (dd:d.natDegree<=25) (df:f.natDegree<=25)
 (nz:a≠0\/b≠0)
 (low:(a*p+b*e)*linear η rowH+(d*p+f*e)=0)
 (high:p*(a^64*linear η ueg+b^64)=
  e*(linear η rowY*(a^64*linear η ueg+b^64)+(d^64*linear η ueg+f^64))):False:=by
 let L:=AlgebraicClosure F
 let σ:=algebraMap F L
 let φ:F[X]→+*L[X]:=mapRingHom σ
 have nn {a:F[X]} (n:a≠0):φ a≠0:=(Polynomial.map_ne_zero_iff σ.injective).mpr n
 have hd (a:F[X]):(φ a).natDegree=a.natDegree:=natDegree_map σ
 have hl (hs:List BF64):φ (linear η hs)=linear (σ.comp η) hs:=by
  unfold linear
  rw[leval_map]
  have cm:φ.comp (C.comp η)=C.comp (σ.comp η):=by ext t;simp[φ]
  rw[cm];simp[φ]
 apply minimal (m:=25) (a:=φ a) (b:=φ b) (d:=φ d) (f:=φ f)
   (σ.comp η) (cp.map φ) (nn en) (by rwa[hd,hd]) (by rwa[hd]) (by rwa[hd])
   le_rfl (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (nz.imp nn nn)
 ·simpa only[map_add,map_mul,map_pow,map_zero,hl] using congrArg φ low
 simpa only[map_add,map_mul,map_pow,hl] using congrArg φ high
end
end ProximityPrize.SubmissionBinaryLower.ucG.H71
end
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.H71
open Polynomial ucw J65 A67
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open uoI
private theorem filterMul (i:ℕ) (p q:F[X]):
  residue 64 i (p*q^64)=residue 64 i p*q^64:=by
 ext n
 rw[coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 ·apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem
  have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^64).coeff v=0
  ·rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=uiL q 6 v z
  norm_num at hk
  rw[coeff_residue,ite_eq_left (show u%64=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro ⟨u,v⟩ mem
 have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^64).coeff v=0
 ·rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=uiL q 6 v z
 norm_num at hk
 rw[coeff_residue,ite_eq_right (show u%64≠i by omega),zero_mul]
private theorem rootAux [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp
  obtain ⟨b,eb⟩:=hq
  exact ⟨a+b,by rw[residue_add,ea,eb,show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases eq:n%64=i
  ·have h:residue 64 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp[coeff_residue,eq]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[6]) c
   have d:z^64=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 6
   refine ⟨C z*Polynomial.X^(n/64),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/64*64=n by omega]
  refine ⟨0,?_⟩
  rw[zero_pow (by decide:(64:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  ·subst j;simp[coeff_residue,eq]
  simp[coeff_residue,coeff_monomial,k]
private theorem root [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64/\64*q.natDegree<=p.natDegree:=by
 obtain ⟨q,e⟩:=rootAux i p
 refine ⟨q,e,?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have bound:(residue 64 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at bound
 omega
private theorem uvW {A B:F[X]} (nz:A≠0\/B≠0):
 ∃ i:ℕ,residue 64 i A≠0\/residue 64 i B≠0:=by
 have aux (x:F[X]) (nx:x≠0):residue 64 (x.natDegree%64) x≠0:=by
  intro z
  have w:=congrArg (fun p:F[X]=>p.coeff x.natDegree) z
  simp only[coeff_residue,ite_true,coeff_zero] at w
  exact leadingCoeff_ne_zero.mpr nx w
 rcases nz with h|h
 ·exact ⟨_,Or.inl (aux _ h)⟩
 exact ⟨_,Or.inr (aux _ h)⟩
private theorem project {A B a b:F[X]} {i:ℕ} (p e:F[X])
 (ea:residue 64 i A=Polynomial.X^i*a^64)
 (eb:residue 64 i B=Polynomial.X^i*b^64):
 residue 64 i (A*p^64+B*e^64)=Polynomial.X^i*(a*p+b*e)^64:=by
 rw[residue_add,filterMul,filterMul,ea,eb]
 rw[show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2]
 ring
private theorem minor [PerfectRing F 2] (η:BF64 →+* F)
 {A B D E p e:F[X]}
 (dA:A.natDegree<=1663) (dB:B.natDegree<=1663)
 (dD:D.natDegree<=1663) (dE:E.natDegree<=1663)
 (dp:p.natDegree<=533) (de:e.natDegree<=533) (large:489<=max p.natDegree e.natDegree)
 (en:e≠0) (cp:IsCoprime (e^64) (p^64))
 (live:A*linear η ueg+B≠0)
 (eq:(A*p^64+B*e^64)*(linear η rowH)^64+(D*p^64+E*e^64)=0)
 (mix:p*(A*linear η ueg+B)=
  e*(linear η rowY*(A*linear η ueg+B)+(D*linear η ueg+E))):False:=by
 obtain ⟨i,hi⟩:=uvW (A:=A) (B:=B) (by by_contra! h;simp [h.1,h.2] at live)
 obtain ⟨a,ea,da⟩:=root i A
 obtain ⟨b,eb,db⟩:=root i B
 obtain ⟨d,ed,dd⟩:=root i D
 obtain ⟨f,ef,df⟩:=root i E
 let h:=linear η rowH
 let y:=linear η rowY
 let l:=linear η ueg
 have low:(a*p+b*e)*h+(d*p+f*e)=0:=by
  have q:=congrArg (residue 64 i) eq
  have rz:residue 64 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,filterMul,project _ _ ea eb,project _ _ ed ef,rz,mul_assoc,<-mul_add] at q
  have v:=(mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
  apply eq_zero_of_pow_eq_zero (n:=2^6)
  rw[add_pow_char_pow _ _ 2,mul_pow]
  exact v
 have up:=congrArg (fun z:F[X]=>z^(2^6)) low
 rw[add_pow_char_pow _ _ 2,mul_pow,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,
   mul_pow,mul_pow,mul_pow,mul_pow,zero_pow (by decide:(2^6:ℕ)≠0),show (2^6:ℕ)=64 by decide] at up
 let N:=a^64*l+b^64
 let T:=d^64*l+f^64
 have top:12800<max (p^64).natDegree (e^64).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 have rel:(A*l+B)*T=(D*l+E)*N:=by
  have rel0:=A73.uAXP (A:=0) (D:=0) (a:=0) (d:=0) cp top (by simp) (dA.trans (by decide)) (dB.trans (by decide)) (by simp) (dD.trans (by decide)) (dE.trans (by decide))
   (by simp) (show (a^64).natDegree<=6400 by rw[natDegree_pow];omega)
   (show (b^64).natDegree<=6400 by rw[natDegree_pow];omega)
   (by simp) (show (d^64).natDegree<=6400 by rw[natDegree_pow];omega)
   (show (f^64).natDegree<=6400 by rw[natDegree_pow];omega) (by
    unfold form65
    change (A*p^64+B*e^64)*h^64+(D*p^64+E*e^64)=0 at eq
    linear_combination (e^64)^2*((A*p^64+B*e^64)*up-(a^64*p^64+b^64*e^64)*eq)) l
  simpa only[form65,zero_mul,zero_add,one_pow,mul_one,N,T] using rel0
 have link:p*N=e*(y*N+T):=by
  change p*(A*l+B)=e*(y*(A*l+B)+(D*l+E)) at mix
  apply mul_left_cancel₀ live
  change (A*l+B)*_=(A*l+B)*_
  linear_combination N*mix-e*rel
 have nn:a≠0\/b≠0:=by
  rcases hi with u|v
  ·exact .inl (by intro zz;apply u;simp [ea,zz])
  exact .inr (by intro zz;apply v;simp [eb,zz])
 have small:IsCoprime e p:=(IsCoprime.pow_iff (by decide:0<(64:ℕ)) (by decide:0<(64:ℕ))).mp cp
 exact reject η small en large dp de (by omega) (by omega) (by omega) (by omega) nn low link
theorem obstruct [PerfectRing F 2] (η:BF64 →+* F)
 {A B D E p e u:F[X]}
 (en:e≠0) (cp:IsCoprime (e^64) (p^64))
 (eu:u=linear η ueg*e^64+p^64)
 (dA:A.natDegree<=1599) (dB:B.natDegree<=1599)
 (dD:D.natDegree<=1599) (dE:E.natDegree<=1599)
 (dp:p.natDegree<=533) (de:e.natDegree<=533) (large:489<=max p.natDegree e.natDegree)
 (cn:B≠0)
 (eq:linear η ujv*(A*u+B*e^64)+(D*u+E*e^64)=0)
 (mix:p*B=e*E):False:=by
 let y:=linear η rowY
 let h:=linear η rowH
 let l:=linear η ueg
 let V:=A*l+B
 let W:=D*l+E
 have dy:y.natDegree<=32:=ujC η rowY 5 (by decide)
 have dl:l.natDegree<=32:=ujC η ueg 5 (by decide)
 have dv:V.natDegree<=1631:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 have dw:W.natDegree<=1631:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 have dd:(D+A*y).natDegree<=1663:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have dg:(W+V*y).natDegree<=1663:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have ident:A*l+V=B:=by unfold V;rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 apply minor η (dA.trans (by decide)) (dv.trans (by decide)) dd dg dp de large en cp
 ·exact ident.symm ▸ cn
 ·rw[high67 η,eu] at eq
  change (y+h^64)*(A*(l*e^64+p^64)+B*e^64)+(D*(l*e^64+p^64)+E*e^64)=0 at eq
  change (A*p^64+V*e^64)*h^64+((D+A*y)*p^64+(W+V*y)*e^64)=0
  unfold V W
  linear_combination eq
 change p*(A*l+V)=e*(y*(A*l+V)+((D+A*y)*l+(W+V*y)))
 have sub:(D+A*y)*l+(W+V*y)=E+B*y:=by
  unfold V W;ring_nf;simp[CharTwo.two_eq_zero]
 rw[ident,sub,mul_comm B y,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 exact mix
end
end ProximityPrize.SubmissionBinaryLower.ucG.H71
end
section
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K} {P D:ℕ} {h l p:K[X]}
open ucw J65 A67
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK ujv
local notation "loK" => linear ηK ueg
private theorem uD0w (f:Frame S 64 32768 hiK loK p)
 (lo:31296<=S.U.natDegree) (hi:S.U.natDegree<=34175)
 (cc:max S.e.natDegree p.natDegree<=533)
 {B:ℕ} (cheap:533+1599<=B) (no:¬Witness S B)
 (w:Fin 2->Bool->K[X]) (dw:∀j i,(w j i).natDegree<=1599)
 (eq:(∑j:Fin 2,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(1-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ
 change (∑j:Fin 2,(w j true+hiK*w j false)*v^j.val*S.U^(1-j.val))=0 at eq
 rw[Fin.sum_univ_two] at eq
 change (w 0 true+hiK*w 0 false)*v^0*S.U^1+(w 1 true+hiK*w 1 false)*v^1*S.U^0=0 at eq
 have div:S.U∣w 1 true+hiK*w 1 false:=by
  apply f.redU.dvd_of_dvd_mul_right
  refine ⟨-(w 0 true+hiK*w 0 false),?_⟩
  change _*v=_
  linear_combination eq
 have mix:p*w 1 false=S.e*w 1 true:=by
  let a:=w 1 true
  let b:=w 1 false
  have da:=dw 1 true
  have db:=dw 1 false
  change a.natDegree<=1599 at da
  change b.natDegree<=1599 at db
  change S.U∣a+hiK*b at div
  have eq:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have short:S.e*a-p*b=0:=by
   by_contra ne
   apply no
   apply f.witness
   refine ⟨1,by decide,_,ne,?_,?_⟩
   ·rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans cc) da).trans cheap))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans cc) db).trans cheap))))
   intro R _ _ σ x y nil hJ hU _
   rw[pow_one] at nil
   rw[nil,add_zero,eq]
   obtain ⟨z,hz⟩:=div
   rw[hz]
   change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
   rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,hJ,hU,zero_mul,zero_mul,mul_zero,sub_zero]
  exact (sub_eq_zero.mp short).symm
 have rel:hiK*(w 0 false*S.U+w 1 false*v)+(w 0 true*S.U+w 1 true*v)=0:=by
  linear_combination eq
 have top:S.U.natDegree=max (64*S.e.natDegree+32) (64*p.natDegree):=f.top
 have cp:IsCoprime (S.e^64) (p^64):=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have z:w 1 false=0:=by
  by_contra nz
  have u:=f.eu
  rw[f.len] at u
  unfold v at rel
  rw[f.len] at rel
  exact H71.obstruct ηK f.en cp u (dw 0 false) (dw 1 false) (dw 0 true) (dw 1 true)
   (by omega) (by omega) (by omega) nz rel mix
 have zz:w 1 true=0:=by
  rw[z,mul_zero] at mix
  exact (mul_eq_zero.mp mix.symm).resolve_left f.en
 have q:hiK*w 0 false+w 0 true=0:=by
  apply mul_right_cancel₀ f.un
  rw[z,zz] at rel
  linear_combination rel
 have z0:w 0 false=0:=by
  by_contra ne
  have hd:(hiK).natDegree=32768:=udv ηK ujv 15 (by decide) (by decide +kernel)
  have hn:hiK≠0:=by intro zero;rw[zero,natDegree_zero] at hd;omega
  have diff:=natDegree_mul hn ne
  rw[eq_neg_of_add_eq_zero_left q,natDegree_neg] at diff
  have:=dw 0 true
  omega
 rw[z0,mul_zero,zero_add] at q
 intro j i
 fin_cases j <;> cases i
 ·exact z0
 ·exact q
 ·exact z
 ·exact zz
theorem Frame.wide71 (f:Frame S 64 32768 hiK loK p)
 (lo:31296<=S.U.natDegree) (hi:S.U.natDegree<=34175)
 (k n c r B:ℕ) (ek:k<=1599) (ene:n=1) (ec:c<=533)
 (cc:max S.e.natDegree p.natDegree<=c)
 (cheap:533+1599<=B) (pos:0<r) (low:r<=64)
 (high:32768+k+n*S.U.natDegree<(B+1)*r)
 (count:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have hd:(hiK).natDegree=32768:=udv ηK ujv 15 (by decide) (by decide +kernel)
 by_contra no
 have e0:Packed S 1 0 c (1:K[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c hiK:=by
  refine ⟨here S.e*C hiK-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool × Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1 * Polynomial.X^i.2.val
 let R (z:Fin (n+1) × I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:Packed S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact e0;exact e1
  have p1:Packed S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:= (p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree<=32768+k+n*S.U.natDegree:=by
  have d0:(pick (1:K[X]) hiK z.2.1).natDegree<=32768:=by unfold pick;split;simp;exact hd.le
  have d1:(H z.2).natDegree<=32768+k:=natDegree_mul_le.trans
    (Nat.add_le_add d0 (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add d1 ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have inj (u:Fin (n+1) × I->K) (ne:u≠0) :(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1)) (i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have eq (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool × Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have u0:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[eq] at u0
  subst n
  have z:=uD0w f lo hi (cc.trans ec) cheap no w
   (fun _ _=>(row_deg _).trans ek) u0
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using count
 obtain ⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top inj (by rwa[f.len]) nc
 exact no (f.witness ⟨r,pos,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.ucG
section WideLayers71
set_option maxHeartbeats 580000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K} {P D:ℕ} {p:K[X]}
open ucw
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK ujv
local notation "loK" => linear ηK ueg
theorem Frame.uD0I (f:Frame S 64 32768 hiK loK p)
  (sep:S.U.Separable) (lo:17248<=S.U.natDegree) (hi:S.U.natDegree<=36000):
  ∃ M:ℕ, Witness S M /\ 576*M<=2097152+265*S.U.natDegree:=by
 have hd:(hiK).natDegree=32768:=udv ηK ujv 15 (by decide) (by decide +kernel)
 have top:S.U.natDegree=max (64*S.e.natDegree+32) (64*p.natDegree):=f.top
 let c:=S.U.natDegree/64
 have cc:max S.e.natDegree p.natDegree<=c:=by unfold c;omega
 have cl:269<=c /\ 64*c<=S.U.natDegree /\ S.U.natDegree<64*c+64:=by unfold c;omega
 let M:=if S.U.natDegree<=34175 then (32768+S.U.natDegree+3*c)/3 else 32768+c
 have ini:Witness S M:=by
  unfold M
  split
  case isFalse =>
   have dj:=f.jd
   apply f.witness
   refine ⟨1,by decide,S.J,f.jn,by omega,?_⟩
   intro R _ _ σ x y nil hJ _ _
   rw[pow_one] at nil
   rwa[nil,add_zero]
  by_cases h:31296<=S.U.natDegree
  ·exact f.wide71 h (by omega) (3*c) 1 c 3 _ (by omega) rfl (by omega) cc
    (by omega) (by decide) (by decide) (by omega) (by omega)
  exact f.witness (f.u8T hd 1 c (3*c) 3 _ cc (by omega) (by omega)
    (by decide) (by decide) (by omega) (by omega))
 let k:=49*c/43
 let N:=(32768+k+45*S.U.natDegree)/49
 have step1:=f.ujm sep hd ini c k 45 49 N cc
   (by unfold M k;split<;>omega) (by unfold N k;omega) (by decide) (by decide)
   (by unfold N;omega) (by unfold k;omega)
 let R:=(32768+2*c+30*S.U.natDegree)/40
 have step2:=f.ujm sep hd step1 c (2*c) 30 40 R cc
   (by unfold N k;omega) (by unfold R;omega) (by decide) (by decide)
   (by unfold R;omega) (by omega)
 let T:=(32768+9*c+4*S.U.natDegree)/9
 have last:=f.ujm sep hd step2 c (9*c) 4 9 T cc
   (by unfold R;omega) (by unfold T;omega) (by decide) (by decide)
   (by unfold T;omega) (by omega)
 exact ⟨T,last,by unfold T;omega⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
theorem uA2fStrict (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^4)) (ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  36000<=(U.natDegree:ℤ) \/
    320*Mass (A.secondG B) U sites<=2097152+133*(U.natDegree:ℤ) /\
     ((U.natDegree:ℤ)<17248 \/
       576*Mass (A.secondG B) U sites<=2097152+265*(U.natDegree:ℤ)):=by
 intro U
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 4 J e jn en gd ed num sites ueg ujv 32768
  (by decide) (udv emb ueg 5 (by decide) (by decide +kernel)) uAPo
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top
 by_cases hi:36000<=S.U.natDegree
 ·left;omega
 right
 have hd:(linear emb ujv).natDegree=32768:=udv emb ujv 15 (by decide) (by decide +kernel)
 by_cases wide:17248<=S.U.natDegree
 ·obtain ⟨M,hM,price⟩:=f.uD0I sep wide (by omega)
  have:=bound M hM
  omega
 let c:=S.U.natDegree/64
 let M:=(32768+5*c+2*S.U.natDegree)/5
 by_cases mid:15776<=S.U.natDegree
 ·have cut:=f.uATS mid (by omega) (5*c) 2 c 5 M
    (by unfold c;omega) rfl (by unfold c;omega) (by unfold c;omega)
    (by omega) (by decide) (by decide) (by omega) (by omega)
  have pay:=bound _ cut
  unfold M c at pay
  omega
 have cut:=f.u0e hd c (5*c) 2 5 M
   (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
   (by decide) (by decide) (by omega) (by omega)
 have pay:=bound _ cut
 unfold M c at pay
 omega
theorem uA2f (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^4)) (ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  36000<=(U.natDegree:ℤ) \/
    320*Mass (A.secondG B) U sites<=2097152+133*(U.natDegree:ℤ) /\
     ((U.natDegree:ℤ)<=17248 \/
       576*Mass (A.secondG B) U sites<=2097152+265*(U.natDegree:ℤ)):=by
 intro U
 rcases uA2fStrict A B J e jn en gd ed num sites with hi|⟨lo,sm|price⟩
 ·exact Or.inl hi
 ·exact Or.inr ⟨lo,Or.inl (le_of_lt sm)⟩
 ·exact Or.inr ⟨lo,Or.inr price⟩
theorem uA2e (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^4)) (ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  32767<=(U.natDegree:ℤ) \/
    320*Mass (A.secondG B) U sites<=2097152+133*(U.natDegree:ℤ) /\
     ((U.natDegree:ℤ)<=17248 \/
       576*Mass (A.secondG B) U sites<=2097152+265*(U.natDegree:ℤ)):=by
 intro U
 rcases uA2f A B J e jn en gd ed num sites with hi|lo
 ·exact .inl ((by decide:(32767:ℤ)<=36000).trans hi)
 exact .inr lo
end ProximityPrize.SubmissionBinaryLower.ucG
end
end WideLayers71
end
section
set_option maxHeartbeats 1200000
namespace ugh
end ugh
end
end
section
section UnitLayer67
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.A73
open Polynomial ucw J65
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private theorem gap67 {h x y:F[X]} (dh:h.natDegree=65536) (dy:y.natDegree<=45000)
 (eq:h*x+y=0):x=0/\y=0:=by
 have zx:x=0:=by
  by_contra nz
  have nh:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
  have el:h*x= -y:=eq_neg_of_add_eq_zero_left eq
  have dd:=natDegree_mul nh nz
  rw[el,natDegree_neg] at dd
  omega
 exact ⟨zx,by simpa[zx] using eq⟩
private theorem pair67 {a b u v:F[X]} (un:u≠0) (cp:IsCoprime u v)
 (du:6010<u.natDegree) (db:b.natDegree<=6010) (e:a*u+b*v=0):a=0/\b=0:=by
 have dv:u∣b:=cp.dvd_of_dvd_mul_right ⟨-a,by linear_combination e⟩
 have z:b=0:=by
  by_contra bn
  exact (not_le.mpr du) ((natDegree_le_of_dvd dv bn).trans db)
 rw[z,zero_mul,add_zero] at e
 exact ⟨(mul_eq_zero.mp e).resolve_right un,z⟩
private theorem uAm1 {A B C₀ D E G p e u:F[X]} [PerfectRing F 2] (η:BF64 →+* F) (block:uz1 ((algebraMap F (AlgebraicClosure F)).comp η))
 (en:e≠0) (cp:IsCoprime (e^32) (p^32))
 (top:12800<max (p^32).natDegree (e^32).natDegree)
 (eu:u=linear η low3*e^32+p^32)
 (dA:A.natDegree<=6010) (dB:B.natDegree<=6010) (dC:C₀.natDegree<=6010)
 (dD:D.natDegree<=6010) (dE:E.natDegree<=6010) (dG:G.natDegree<=6010)
 (nz:A≠0\/B≠0\/(C₀≠0/\e.natDegree<=500)) (dp:p.natDegree<=1202) (de67:e.natDegree<=1202) (safe:e.natDegree<=600\/e.natDegree+54<=p.natDegree) (large:896<=max p.natDegree e.natDegree) (cn:C₀≠0)
 (eq:linear η high3*form65 A B C₀ u (e^32)+form65 D E G u (e^32)=0)
 (mix:p*C₀=e*G):False:=by
 let y:=linear η rowY
 let h:=linear η rowH
 let l:=linear η low3
 have dy:y.natDegree<=16:=ujC η rowY 4 (by decide)
 have dl:l.natDegree<=16:=ujC η low3 4 (by decide)
 let V:=A*l^2+B*l+C₀
 let W:=D*l^2+E*l+G
 have bound (a b c:F[X]) (da:a.natDegree<=6010) (db:b.natDegree<=6010) (dc:c.natDegree<=6010):
    (a*l^2+b*l+c).natDegree<=6042:=by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by omega)
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  apply natDegree_mul_le.trans;omega
 have dv:V.natDegree<=6042:=bound A B C₀ dA dB dC
 have dw:W.natDegree<=6042:=bound D E G dD dE dG
 have dd:(D+A*y).natDegree<=6042:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have de:(E+B*y).natDegree<=6042:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have dg:(W+V*y).natDegree<=6058:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have ident:form65 A B V l 1=C₀:=by
  unfold form65 V
  ring_nf
  simp [CharTwo.two_eq_zero]
 apply uAiS η block (by exact dA.trans (by decide)) (by exact dB.trans (by decide))
  dv dd de dg (by by_cases za:A=0 <;> by_cases zb:B=0 <;> simp [V,za,zb] at nz ⊢ <;> tauto) dp de67 safe large en cp top
 ·exact ident.symm ▸ cn
 ·rw[high67 η] at eq
  change (y+h^32)*form65 A B C₀ u (e^32)+form65 D E G u (e^32)=0 at eq
  change u=l*e^32+p^32 at eu
  rw[eu] at eq
  change form65 A B V (p^32) (e^32)*h^32+form65 (D+A*y) (E+B*y) (W+V*y) (p^32) (e^32)=0
  unfold form65 at *
  rw[CharTwo.add_sq] at eq
  unfold W V
  linear_combination eq
 ·change p*form65 A B V l 1=e*(y*form65 A B V l 1+form65 (D+A*y) (E+B*y) (W+V*y) l 1)
  rw[ident]
  unfold form65 V W
  linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) mix
theorem uAbE [PerfectRing F 2] (η:BF64 →+* F) (block:uz1 ((algebraMap F (AlgebraicClosure F)).comp η)) {S:Source F} {p A B C₀ D E G:F[X]}
 (f:Frame S 32 65536 (linear η high3) (linear η low3) p)
 (lo:28672<=S.U.natDegree) (hi:S.U.natDegree<=38464) (den:S.e.natDegree<=1202)
 (safe:S.e.natDegree<=600\/S.e.natDegree+54<=p.natDegree)
 (dA:A.natDegree<=6010) (dB:B.natDegree<=6010) (dC:C₀.natDegree<=6010)
 (dD:D.natDegree<=6010) (dE:E.natDegree<=6010) (dG:G.natDegree<=6010)
 (eq:linear η high3*form65 A B C₀ S.U (S.e^S.ℓ)+form65 D E G S.U (S.e^S.ℓ)=0)
 (mix:p*C₀=S.e*G):
 A=0/\B=0/\C₀=0/\D=0/\E=0/\G=0:=by
 let h:=linear η high3
 let u:=S.U
 let v:=S.e^S.ℓ
 have vn:v≠0:=pow_ne_zero _ f.en
 have dv:v.natDegree=32*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 have dh:h.natDegree=65536:=udv η high3 16 (by decide) (by decide +kernel)
 change h*form65 A B C₀ u v+form65 D E G u v=0 at eq
 by_cases z:C₀=0
 ·have zg:G=0:=by rw[z,mul_zero] at mix;exact (mul_eq_zero.mp mix.symm).resolve_left f.en
  have rel:h*(A*u+B*v)+(D*u+E*v)=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un)
   unfold form65 at eq
   rw[z,zg] at eq
   linear_combination eq
  have cap:(D*u+E*v).natDegree<=45000:=by
   apply (natDegree_add_le _ _).trans
   apply max_le <;> apply natDegree_mul_le.trans <;> unfold u at * <;> omega
  obtain ⟨wa,wd⟩:=gap67 dh cap rel
  obtain ⟨za,zb⟩:=pair67 f.un f.redU (by omega) dB wa
  obtain ⟨zd,ze⟩:=pair67 f.un f.redU (by omega) dE wd
  exact ⟨za,zb,z,zd,ze,zg⟩
 have nz:A≠0\/B≠0\/(C₀≠0/\S.e.natDegree<=500):=by
  by_cases sm:S.e.natDegree<=500
  ·exact .inr (.inr ⟨z,sm⟩)
  suffices A≠0\/B≠0 from by tauto
  by_contra! nz
  unfold form65 at eq
  rw[nz.1,nz.2] at eq
  have rel:D*u^2+((h*C₀+G)*v+E*u)*v=0:=by linear_combination eq
  have cut:6010<v.natDegree:=by omega
  obtain ⟨w,zd⟩:=pair67 vn f.redU.symm.pow_right cut dD
   (show ((h*C₀+G)*v+E*u)*v+D*u^2=0 by rw[add_comm];exact rel)
  obtain ⟨r,_⟩:=pair67 vn f.redU.symm cut dE w
  exact z (gap67 dh (dG.trans (by decide)) r).1
 exfalso
 have cp:IsCoprime (S.e^32) (p^32):=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have top:12800<max (p^32).natDegree (S.e^32).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 apply uAm1 (u:=S.U) η block f.en cp top (by simpa only[f.len] using f.eu)
  dA dB dC dD dE dG nz (by omega) den safe (by omega) z _ mix
 unfold v at eq
 rwa[f.len] at eq
end
end ProximityPrize.SubmissionBinaryLower.ucG.A73
end EarlierProof
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K} {P D:ℕ} {h l p:K[X]}
open ucw J65 A73
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK high3
local notation "loK" => linear ηK low3
private theorem uAnM (block:uz1 ((jK).comp ηK)) (f:Frame S 32 65536 hiK loK p)
 (lo:28672<=S.U.natDegree) (hi:S.U.natDegree<=38464) (den:S.e.natDegree<=1202)
 (safe:S.e.natDegree<=600\/S.e.natDegree+54<=p.natDegree)
 (cc:max S.e.natDegree p.natDegree<=1202)
 {B:ℕ} (cheap:1202+6010<=B) (no:¬Witness S B)
 (w:Fin 3->Bool->K[X]) (dw:∀j i,(w j i).natDegree<=6010)
 (eq:(∑j:Fin 3,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(2-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ
 change (∑j:Fin 3,(w j true+hiK*w j false)*v^j.val*S.U^(2-j.val))=0 at eq
 rw[Fin.sum_univ_three] at eq
 change (w 0 true+hiK*w 0 false)*v^0*S.U^2+
  (w 1 true+hiK*w 1 false)*v^1*S.U^1+(w 2 true+hiK*w 2 false)*v^2*S.U^0=0 at eq
 have div:S.U∣w 2 true+hiK*w 2 false:=by
  apply (f.redU.pow_right (n:=2)).dvd_of_dvd_mul_right
  refine ⟨-((w 0 true+hiK*w 0 false)*S.U+(w 1 true+hiK*w 1 false)*v),?_⟩
  change _*v^2=_
  linear_combination eq
 have mix:p*w 2 false=S.e*w 2 true:=by
  let a:=w 2 true
  let b:=w 2 false
  have da:=dw 2 true
  have db:=dw 2 false
  change a.natDegree<=6010 at da
  change b.natDegree<=6010 at db
  change S.U∣a+hiK*b at div
  have eq:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have short:S.e*a-p*b=0:=by
   by_contra ne
   apply no
   apply f.witness
   refine ⟨1,by decide,_,ne,?_,?_⟩
   ·rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans cc) da).trans cheap))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans cc) db).trans cheap))))
   intro R _ _ σ x y nil hJ hU _
   rw[pow_one] at nil
   rw[nil,add_zero,eq]
   obtain ⟨z,hz⟩:=div
   rw[hz]
   change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
   rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,hJ,hU,zero_mul,zero_mul,mul_zero,sub_zero]
  exact (sub_eq_zero.mp short).symm
 have rel:hiK*form65 (w 0 false) (w 1 false) (w 2 false) S.U v+
   form65 (w 0 true) (w 1 true) (w 2 true) S.U v=0:=by
  unfold form65
  linear_combination eq
 obtain ⟨z0,z1,z2,z3,z4,z5⟩:=uAbE ηK block f lo hi den safe (dw 0 false) (dw 1 false) (dw 2 false)
   (dw 0 true) (dw 1 true) (dw 2 true) rel mix
 intro j i
 fin_cases j <;> cases i
 ·exact z0
 ·exact z3
 ·exact z1
 ·exact z4
 ·exact z2
 ·exact z5
theorem Frame.uCDd (block:uz1 ((jK).comp ηK)) (f:Frame S 32 65536 hiK loK p)
 (lo:28672<=S.U.natDegree) (hi:S.U.natDegree<=38464) (den:S.e.natDegree<=1202)
 (safe:S.e.natDegree<=600\/S.e.natDegree+54<=p.natDegree)
 (k n c r B:ℕ) (ek:k<=6010) (ene:n=2) (ec:c<=1202)
 (cc:max S.e.natDegree p.natDegree<=c)
 (cheap:1202+6010<=B) (pos:0<r) (low:r<=32)
 (high:65536+k+n*S.U.natDegree<(B+1)*r)
 (count:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have hd:(hiK).natDegree=65536:=udv ηK high3 16 (by decide) (by decide +kernel)
 by_contra no
 have e0:Packed S 1 0 c (1:K[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c hiK:=by
  refine ⟨here S.e*C hiK-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool × Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1 * Polynomial.X^i.2.val
 let R (z:Fin (n+1) × I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:Packed S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact e0;exact e1
  have p1:Packed S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:= (p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree<=65536+k+n*S.U.natDegree:=by
  have d0:(pick (1:K[X]) hiK z.2.1).natDegree<=65536:=by unfold pick;split;simp;exact hd.le
  have d1:(H z.2).natDegree<=65536+k:=natDegree_mul_le.trans
    (Nat.add_le_add d0 (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add d1 ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have inj (u:Fin (n+1) × I->K) (ne:u≠0) :(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1)) (i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have eq (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool × Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have u0:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[eq] at u0
  subst n
  have z:=uAnM block f lo hi den safe (cc.trans ec) cheap no w
   (fun _ _=>(row_deg _).trans ek) u0
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using count
 obtain ⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top inj (by rwa[f.len]) nc
 exact no (f.witness ⟨r,pos,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.ucG
end UnitLayer67
end
section
section
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
theorem uCRW (small:A73.uz1 ((algebraMap K L).comp emb)) (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^3)) (ed:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  let m:=Mass (A.secondG B) U sites
  m<=(U.natDegree:ℤ) /\
  (U.natDegree<=28672 \/ 38464<=U.natDegree \/ U.natDegree<=4*B.den.natDegree+1728 \/
    (28672<=U.natDegree /\ U.natDegree<=38464 /\ 4*B.den.natDegree+1728<=U.natDegree /\
      5*m<=71546+2*(U.natDegree:ℤ))):=by
 intro U m
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 3 J e jn en gd ed num sites low3 high3 65536
  (by decide) (udv emb low3 4 (by decide) (by decide +kernel)) split3
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 have t:S.U.natDegree=max (32*S.e.natDegree+16) (32*a.natDegree):=f.top
 change B.den.natDegree=8*S.e.natDegree at dz
 have sm:=bound _ (f.witness (f.direct S.U.natDegree le_rfl))
 refine ⟨by rw[<-dy];exact sm,?_⟩
 by_cases lo:U.natDegree<=28672
 ·exact .inl lo
 by_cases hi:38464<=U.natDegree
 ·exact .inr (.inl hi)
 by_cases big:U.natDegree<=4*B.den.natDegree+1728
 ·exact .inr (.inr (.inl big))
 let q0:=(71546+2*S.U.natDegree)/5
 have safe:S.e.natDegree<=600\/S.e.natDegree+54<=a.natDegree:=by
  right
  omega
 have cert:=Frame.uCDd small f (by omega) (by omega) (by omega) safe
   6010 2 1202 5 q0 (by decide) rfl le_rfl (by omega)
   (by unfold q0;omega) (by decide) (by decide) (by unfold q0;omega) (by decide)
 have v:=bound _ cert
 refine .inr (.inr (.inr ⟨by omega,by omega,by omega,?_⟩))
 unfold m
 unfold q0 at v
 omega
end ProximityPrize.SubmissionBinaryLower.ucG
end
end
section
set_option maxHeartbeats 1100000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open scoped BigOperators Classical
noncomputable section
namespace uAny
variable {F:Type} [Field F] [CharP F 2]
def jet (p:F[X]) : F[X][X] := taylor Polynomial.X (p.map C)
theorem jet_coeff (p:F[X]) (i:ℕ) :
    (jet p).coeff i = hasseDeriv i p := by
 rw[jet,taylor_coeff,hasseDeriv_map,eval_map,eval₂_C_X]
theorem jet_zero (p:F[X]) : (jet p).coeff 0 = p := by
 rw[jet_coeff,hasseDeriv_zero];rfl
def line (l a:F[X]) : F[X][X] := l.map C * jet a
theorem line_eval {K:Type} [Field K] (ι:F →+* K) (x:K) (l a:F[X]) (i:ℕ) :
    (((line l a).coeff i).map ι).eval x =
      ((l.map ι) * taylor x (a.map ι)).coeff i := by
 let f : F[X] →+* K := eval₂RingHom ι x
 have cf:f.comp C=ι:=by ext y;simp[f]
 rw[eval_map]
 change f ((line l a).coeff i)=_
 rw[<-coeff_map,line,jet,Polynomial.map_mul,map_taylor,Polynomial.map_map,
     Polynomial.map_map,cf,show f Polynomial.X=x by simp[f]]
private theorem line_ne {K:Type} [Field K] (ι:F →+* K) (x:K) (l a:F[X])
    (az:a≠0) (l0:l.coeff 0=0) (l1:l.coeff 1≠0) :
    ((line l a).coeff (1+rootMultiplicity x (a.map ι)) |>.map ι).eval x ≠ 0 := by
 have c1:(l.map ι).coeff 1≠0:=by rw[coeff_map];exact (map_ne_zero_iff ι ι.injective).mpr l1
 have ln:l.map ι≠0:=by intro h;rw[h,coeff_zero] at c1;contradiction
 have d:(l.map ι).natTrailingDegree=1:=by
  have p:=natTrailingDegree_le_of_ne_zero c1
  have q:=natTrailingDegree_ne_zero.mpr ⟨ln,by rw[coeff_map,l0,map_zero]⟩
  omega
 have tn:taylor x (a.map ι)≠0:=fun e=>Polynomial.map_ne_zero (f:=ι) az ((taylor_eq_zero _ _).mp e)
 rw[line_eval,rootMultiplicity_eq_natTrailingDegree,<-taylor_apply,<-d,<-natTrailingDegree_mul ln tn]
 exact coeff_natTrailingDegree_ne_zero.mpr (mul_ne_zero ln tn)
theorem order_pow {K:Type} [Field K] (x:K) (p:K[X]) (hn:p≠0) (n:ℕ) :
    rootMultiplicity x (p^n)=n*rootMultiplicity x p:=by
 induction n with
 | zero=>simp
 | succ i ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero i hn) hn),ih,Nat.succ_mul]
theorem uBk8 {K:Type} [Field K] (x:K) (p:K[X]) (dn:p.derivative≠0) :
    rootMultiplicity x p <= rootMultiplicity x p.derivative + 1:=by
 generalize h:rootMultiplicity x p=n
 cases n with
 | zero=>omega
 | succ n=>
  have dv:(Polynomial.X-C x)^(n+1)∣p := h ▸ pow_rootMultiplicity_dvd p x
  obtain ⟨q,e⟩:=dv
  suffices n<=rootMultiplicity x p.derivative by omega
  apply (le_rootMultiplicity_iff dn).mpr
  rw[e,derivative_mul,derivative_pow,Nat.add_sub_cancel,pow_succ]
  apply dvd_add
  ·exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  ·exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
theorem charge (l a u:F[X]) (az:a≠0) (wn:u.derivative≠0) (dv:a∣u)
    (l0:l.coeff 0=0) (l1:l.coeff 1≠0)
    (sm:∀ i:ℕ, i<=31 -> a∣u.derivative*(line l a).coeff i) :
    30*a.natDegree <= 31*u.derivative.natDegree:=by
 let K:=AlgebraicClosure F
 let ι:F →+* K:=algebraMap F K
 let A:=a.map ι
 let W:=u.derivative.map ι
 have an:A≠0:=Polynomial.map_ne_zero az
 have nw:W≠0:=Polynomial.map_ne_zero wn
 have un:u≠0:=by intro h;rw[h,map_zero] at wn;contradiction
 have cmp (x:K) : 30*rootMultiplicity x A <= 31*rootMultiplicity x W:=by
  by_cases smal:rootMultiplicity x A<=30
  ·let i:=1+rootMultiplicity x A
   let b:=((line l a).coeff i).map ι
   have be:b.eval x≠0:=line_ne ι x l a az l0 l1
   have bn:b≠0:=by intro z;rw[z,eval_zero] at be;contradiction
   have dd:A ∣ W*b:=by
    have h:=Polynomial.map_dvd ι (sm i (by unfold i;omega))
    rw[Polynomial.map_mul] at h;exact h
   have le:=rootMultiplicity_le_rootMultiplicity_of_dvd (mul_ne_zero nw bn) dd x
   rw[rootMultiplicity_mul (mul_ne_zero nw bn),rootMultiplicity_eq_zero (show ¬b.IsRoot x from be)] at le
   omega
  have le:rootMultiplicity x A <= rootMultiplicity x (u.map ι):=
    rootMultiplicity_le_rootMultiplicity_of_dvd (Polynomial.map_ne_zero un) (Polynomial.map_dvd ι dv) x
  have bound:=uBk8 x (u.map ι) (by rw[derivative_map];exact nw)
  rw[derivative_map] at bound
  change _ <= rootMultiplicity x W+1 at bound
  omega
 have div:A^30∣W^31:=by
  rw[(IsAlgClosed.splits _).dvd_iff_roots_le_roots (pow_ne_zero 30 an) (pow_ne_zero 31 nw),Multiset.le_iff_count]
  intro x
  rw[count_roots,count_roots,order_pow x A an,order_pow x W nw]
  exact cmp x
 have le:=natDegree_le_of_dvd div (pow_ne_zero 31 nw)
 unfold A W at le
 rwa[natDegree_pow,natDegree_pow,natDegree_map,natDegree_map] at le
theorem jet_mul (p q:F[X]) : jet (p*q)=jet p*jet q:=by
 rw[jet,Polynomial.map_mul,taylor_mul];rfl
theorem jet_add (p q:F[X]) : jet (p+q)=jet p+jet q:=by
 rw[jet,Polynomial.map_add,map_add];rfl
theorem jet_pow (p:F[X]) (n:ℕ) : jet (p^n)=(jet p)^n:=by
 rw[jet,Polynomial.map_pow,taylor_pow];rfl
theorem jet_lin {h:F[X]} (add:AddPoly h) : jet h=h.map C+C h:=by
 let φ:F →+* F[X][X] := C.comp C
 have hh:=add _ φ Polynomial.X (C Polynomial.X)
 have hx:h.eval₂ φ Polynomial.X = h.map C:=by
  rw[eval₂_eq_eval_map,show h.map φ=(h.map C).map C by rw[Polynomial.map_map],
     eval_map,eval₂_C_X]
 have hy:h.eval₂ φ (C Polynomial.X)=C h:=by
  rw[eval₂_eq_eval_map,show h.map φ=(h.map C).map C by rw[Polynomial.map_map],
     eval_map,eval₂_at_apply,eval_map,eval₂_C_X]
 rw[hx,hy,eval₂_eq_eval_map,show h.map φ=(h.map C).map C by rw[Polynomial.map_map],eval_map] at hh
 exact hh
theorem coeff1 {R:Type} [CommRing R] (u v:R[X]) :
    (u*v).coeff 1=u.coeff 0*v.coeff 1+u.coeff 1*v.coeff 0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>u.coeff i*v.coeff j) 1]
 simp [Finset.sum_range_succ]
theorem lin_zero {h:F[X]} (add:AddPoly h) : h.coeff 0=0:=by
 have t:=congrArg (fun p:F[X][X]=>p.coeff 0) (jet_lin add)
 simp only[jet_zero,coeff_add,coeff_map,coeff_C_zero] at t
 exact C_injective (add_right_cancel (t.symm.trans (zero_add _).symm) |>.trans (map_zero C).symm)
def beam (J e B:F[X]) : F[X][X] := (C e*jet J-C J*jet e)*jet B
theorem beam_one (J e B:F[X]) :
    (beam J e B).coeff 1=(J*e).derivative*B:=by
 rw[beam,coeff1,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul,
   jet_zero,jet_zero,jet_zero,jet_coeff J,jet_coeff e,hasseDeriv_one,derivative_mul]
 linear_combination -(J*e.derivative*B)*CharTwo.two_eq_zero (R:=F[X])
theorem line_one (l A:F[X]) (l0:l.coeff 0=0) :
    (line l A).coeff 1=C (l.coeff 1)*A:=by
 rw[line,coeff1,coeff_map,coeff_map,l0,map_zero,zero_mul,zero_add,jet_zero]
def Small (p:F[X][X]) (n:ℕ) : Prop := ∀ i, (p.coeff i).natDegree <= n
theorem Small.jetS (p:F[X]) : Small (jet p) p.natDegree:=by
 intro i
 rw[jet_coeff]
 exact (natDegree_hasseDeriv_le _ _).trans (Nat.sub_le _ _)
theorem Small.row (p:F[X]) : Small (p.map C) 0:=by
 intro i;rw[coeff_map,natDegree_C]
theorem Small.fixed (p:F[X]) : Small (C p) p.natDegree:=by
 intro i;rw[coeff_C];split <;> simp
theorem Small.mul {p q:F[X][X]} {a b:ℕ} (h:Small p a) (k:Small q b) : Small (p*q) (a+b):=by
 intro i
 rw[coeff_mul]
 apply natDegree_sum_le_of_forall_le
 intro j _
 exact natDegree_mul_le.trans (Nat.add_le_add (h _) (k _))
theorem Small.plus {p q:F[X][X]} {a b c:ℕ} (h:Small p a) (k:Small q b)
    (ha:a<=c) (hb:b<=c) : Small (p+q) c:=by
 intro i
 rw[coeff_add]
 exact (natDegree_add_le _ _).trans (max_le ((h _).trans ha) ((k _).trans hb))
theorem Small.minus {p q:F[X][X]} {a b c:ℕ} (h:Small p a) (k:Small q b)
    (ha:a<=c) (hb:b<=c) : Small (p-q) c:=by
 intro i
 rw[coeff_sub]
 exact (natDegree_sub_le _ _).trans (max_le ((h _).trans ha) ((k _).trans hb))
theorem uApm (J e B h p:F[X]) (eq:J=h*e+p) (add:AddPoly h) :
    Small (beam J e B) (e.natDegree+max e.natDegree p.natDegree+B.natDegree):=by
 have quot:C e*jet J-C J*jet e =
    (C e*h.map C*jet e + C e*jet p) - C p*jet e:=by
  rw[eq,jet_add,jet_mul,jet_lin add,map_add,map_mul];ring
 rw[beam,quot]
 apply Small.mul _ (Small.jetS B)
 apply Small.minus _ ((Small.fixed p).mul (Small.jetS e)) le_rfl (by omega)
 exact (((Small.fixed e).mul (Small.row h)).mul (Small.jetS e)).plus
  ((Small.fixed e).mul (Small.jetS p)) (by omega) (by omega)
theorem uCS1 (l A:F[X]) : Small (line l A) A.natDegree:=by
 simpa [line] using (Small.row l).mul (Small.jetS A)
theorem jet_freeze (p:F[X]) :
    ∃ q:F[X][X], jet (p^32)=C (p^32)+Polynomial.X^32*q:=by
 have dv:Polynomial.X ∣ jet p - C p:=by rw[X_dvd_iff,coeff_sub,jet_zero,coeff_C_zero,sub_self]
 obtain ⟨q,eq⟩:=dv
 refine ⟨q^32,?_⟩
 rw[jet_pow,sub_eq_iff_eq_add.mp eq,show (32:ℕ)=2^5 by decide,
    add_pow_char_pow _ _ 2,mul_pow,map_pow,add_comm]
theorem jet_fiber (e p U l:F[X]) (uu:U=l*e^32+p^32) (add:AddPoly l) :
    ∃ q:F[X][X], jet U=C U+l.map C*C (e^32)+Polynomial.X^32*q:=by
 obtain ⟨a,ha⟩:=jet_freeze e
 obtain ⟨b,hb⟩:=jet_freeze p
 refine ⟨jet l*a+b,?_⟩
 rw[uu,jet_add,jet_mul,ha,hb,jet_lin add,map_add,map_mul];ring
theorem residue (e J U l p G A B:F[X]) (jj:J=G*A) (gg:U=G*B)
    (uu:U=l*e^32+p^32) (add:AddPoly l) (i:ℕ) (hi:i<32) :
    G∣(beam J e B).coeff i - e^33*(line l A).coeff i:=by
 obtain ⟨q,eq⟩:=jet_fiber e p U l uu add
 have step:jet J*jet B=jet U*jet A:=by rw[gg,jj,jet_mul,jet_mul];ring
 let t:=C e*C B*jet A - C A*jet e*jet B
 have mod:beam J e B-C (e^33)*line l A =
     C G*t + Polynomial.X^32*(C e*q*jet A):=by
  unfold t beam line
  rw[sub_mul,mul_assoc (C e),step,eq,gg,jj,map_mul,map_mul,map_pow,map_pow]
  ring
 have h:=congrArg (fun v:F[X][X]=>v.coeff i) mod
 simp only[coeff_sub,coeff_C_mul,coeff_add,coeff_X_pow_mul',if_neg (not_le_of_gt hi),add_zero] at h
 exact ⟨_,h⟩
theorem uDbI (G v w:F[X]) (gn:G≠0) (dv:G∣v-w)
    (le:v.natDegree<G.natDegree) (lt:w.natDegree<G.natDegree) : v=w:=by
 apply sub_eq_zero.mp
 by_contra h
 have ge:=natDegree_le_of_dvd dv h
 exact (not_le.mpr ((natDegree_sub_le _ _).trans_lt (max_lt le lt))) ge
private theorem cross76 (J e U h l p G A B:F[X]) (jj:J=G*A) (gg:U=G*B)
    (uu:U=l*e^32+p^32) (add:AddPoly l) (eq:J=h*e+p) (high:AddPoly h)
    (gn:G≠0) (an:A≠0) (ab:IsCoprime A B) (wn:(J*e).derivative≠0) (l1:l.coeff 1≠0)
    (cost:e.natDegree+max e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree) :
    ∀ i:ℕ, i<32 ->
    (beam J e B).coeff i*(line l A).coeff 1=(beam J e B).coeff 1*(line l A).coeff i:=by
 intro i hi
 let R:=beam J e B
 let L:=line l A
 have res (k:ℕ) (hk:k<32) : G∣R.coeff k-e^33*L.coeff k:=residue e J U l p G A B jj gg uu add k hk
 have dv:G∣R.coeff i*L.coeff 1 - R.coeff 1*L.coeff i:=by
  have t:=dvd_sub (dvd_mul_of_dvd_left (res i (by omega)) (L.coeff 1))
    (dvd_mul_of_dvd_left (res 1 (by decide)) (L.coeff i))
  convert t using 1
  ring
 have top (k m:ℕ):(R.coeff k*L.coeff m).natDegree<G.natDegree:=
  natDegree_mul_le.trans_lt ((Nat.add_le_add (uApm J e B h p eq high k) (uCS1 l A m)).trans_lt cost)
 exact uDbI _ _ _ gn dv (top i 1) (top 1 i)
theorem common (J e U h l p G A B:F[X]) (jj:J=G*A) (gg:U=G*B)
    (uu:U=l*e^32+p^32) (add:AddPoly l) (eq:J=h*e+p) (high:AddPoly h)
    (gn:G≠0) (an:A≠0) (ab:IsCoprime A B) (wn:(J*e).derivative≠0) (l1:l.coeff 1≠0)
    (cost:e.natDegree+max e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree) :
    30*A.natDegree <= 31*(J*e).derivative.natDegree:=by
 have l0:=lin_zero add
 refine charge l A (J*e) an wn (dvd_mul_of_dvd_left (by rw[jj];exact dvd_mul_left _ _) _) l0 l1 ?_
 intro i hi
 have ex:=cross76 J e U h l p G A B jj gg uu add eq high gn an ab wn l1 cost i (by omega)
 rw[line_one l A l0,beam_one] at ex
 apply ab.dvd_of_dvd_mul_left
 rw[<-mul_assoc,mul_comm B,<-ex]
 exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
theorem uDdY (J U:F[X]) (jn:J≠0) :
    ∃ G A B m n:F[X],G≠0 /\ J=G*A /\ U=G*B /\ IsCoprime A B /\ G=J*m+U*n:=by
 let G:=EuclideanDomain.gcd J U
 obtain ⟨A,ha⟩:=EuclideanDomain.gcd_dvd_left J U
 obtain ⟨B,hb⟩:=EuclideanDomain.gcd_dvd_right J U
 change J=G*A at ha
 change U=G*B at hb
 have gn:G≠0:=by intro z;rw[ha,z,zero_mul] at jn;contradiction
 let m:=EuclideanDomain.gcdA J U
 let n:=EuclideanDomain.gcdB J U
 have eq:G=J*m+U*n:=EuclideanDomain.gcd_eq_gcd_ab _ _
 refine ⟨G,A,B,m,n,gn,ha,hb,⟨m,n,?_⟩,eq⟩
 apply mul_left_cancel₀ gn
 rw[ha,hb] at eq
 linear_combination -eq
set_option maxHeartbeats 2200000
set_option maxRecDepth 6200
private def Still75 (p : F[X]) : Prop :=
 ∀ i : ℕ, 0 < i -> i < 32 -> (jet p).coeff i = 0
private theorem bin75 (F : Type) [Field F] [CharP F 2] (d : ℕ) :
    (d.choose (d%32) : F) = 1 := by
 let x0 : F[X] := Polynomial.X
 have ht : (x0+1)^32 = x0^32+1 := by
  rw[show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2,one_pow]
 have dv : x0^32 ∣ (x0+1)^(32*(d/32))-1 := by
  rw[pow_mul,ht]
  have sq := sub_dvd_pow_sub_pow (x0^32+1) 1 (d/32)
  simpa using sq
 obtain ⟨r,hr⟩:=dv
 have eq : (x0+1)^d = (x0+1)^(d%32)+x0^32*(r*(x0+1)^(d%32)) := by
  calc
   _=(x0+1)^(32*(d/32)+d%32) := by rw[Nat.div_add_mod _ _]
   _=(x0+1)^(32*(d/32))*(x0+1)^(d%32) := pow_add _ _ _
   _=_ := by rw[sub_eq_iff_eq_add.mp hr];ring
 have ex:=congrArg (fun p : F[X] => p.coeff (d%32)) eq
 dsimp only[x0] at ex
 rw[coeff_X_add_one_pow,coeff_add,coeff_X_add_one_pow,Nat.choose_self,Nat.cast_one,
    coeff_X_pow_mul',if_neg (by omega),add_zero] at ex
 exact ex
private theorem Still75.mod32 {p:F[X]} (h:Still75 p) : p.natDegree%32=0 := by
 by_contra ne
 have hz:=h (p.natDegree%32) (by omega) (by omega)
 rw[jet_coeff] at hz
 have eq:=congrArg (fun q:F[X]=>q.coeff (p.natDegree-p.natDegree%32)) hz
 rw[hasseDeriv_coeff,show p.natDegree-p.natDegree%32+p.natDegree%32=p.natDegree by omega,
    bin75,one_mul,coeff_zero] at eq
 have hpn:p≠0:=by intro z;rw[z,natDegree_zero] at ne;contradiction
 exact leadingCoeff_ne_zero.mpr hpn eq
private theorem Still75.mul {p q:F[X]} (hp:Still75 p) (hq:Still75 q):Still75 (p*q):=by
 intro i hi lt
 rw[jet_mul,coeff_mul]
 apply Finset.sum_eq_zero
 rintro ⟨j,k⟩ hjk
 have eq : j+k=i := Finset.mem_antidiagonal.mp hjk
 change (jet p).coeff j*(jet q).coeff k=0
 rcases eq_zero_or_pos j with h|h
 ·rw[hq k (by omega) (by omega),mul_zero]
 rw[hp j h (by omega),zero_mul]
private theorem Still75.add {p q:F[X]} (hp:Still75 p) (hq:Still75 q):Still75 (p+q):=by
 intro i hi lt
 rw[jet_add,coeff_add,hp i hi lt,hq i hi lt,add_zero]
private theorem stillpow75 (p:F[X]): Still75 (p^32):=by
 intro i hi lt
 obtain ⟨q,hq⟩:=jet_freeze p
 rw[hq,coeff_add,coeff_X_pow_mul',if_neg (by omega),coeff_C,if_neg (by omega),add_zero]
private theorem still75_of_rel {A T : F[X]} (cop : IsCoprime A T)
    (rel : ∀ i:ℕ, 0 < i -> i<32 -> T*(jet A).coeff i=A*(jet T).coeff i) :
    Still75 A := by
 intro i lo hi
 by_cases h:A.natDegree < i
 ·rw[jet_coeff,hasseDeriv_eq_zero_of_lt_natDegree A i h]
 have d:A∣(jet A).coeff i:=cop.dvd_of_dvd_mul_left (by rw[rel i lo hi]; exact dvd_mul_right _ _)
 by_contra n
 have g:=natDegree_le_of_dvd d n
 rw[jet_coeff] at g
 have u:=natDegree_hasseDeriv_le A i
 omega
private theorem res76 {e J U l p G A B:F[X]} (jj:J=G*A) (gg:U=G*B)
    (uu:U=l*e^32+p^32) (add:AddPoly l) (gn:G≠0) (i:ℕ) (hi:i<32)
    : (beam J e B).coeff i-e^33*(line l A).coeff i=G*(beam A (e*B) 1).coeff i:=by
 obtain ⟨q,eq⟩:=jet_fiber e p U l uu add
 have step:jet J*jet B=jet U*jet A:=by rw[gg,jj,jet_mul,jet_mul];ring
 let t:=C (e*B)*jet A-C A*jet (e*B)
 have ht:beam J e B-C (e^33)*line l A =
     C G*t + Polynomial.X^32*(C e*q*jet A):=by
  unfold t beam line
  rw[sub_mul,mul_assoc (C e),step,eq,gg,jj,map_mul,map_mul,map_mul,jet_mul]
  simp only[map_pow]
  ring
 have h:=congrArg (fun v:F[X][X]=>v.coeff i) ht
 have th:t=beam A (e*B) 1:=by simp[beam,jet,t]
 rw[th] at h
 simpa only[coeff_sub,coeff_C_mul,coeff_add,coeff_X_pow_mul',if_neg (not_le_of_gt hi),add_zero] using h
private theorem residue75 {e J U l p G A B:F[X]} (jj:J=G*A) (gg:U=G*B)
    (uu:U=l*e^32+p^32) (add:AddPoly l) (gn:G≠0) (i:ℕ) (hi:i<32)
    (ex:(beam J e B).coeff i=e^33*(line l A).coeff i) :
    (e*B)*(jet A).coeff i=A*(jet (e*B)).coeff i := by
 have h:=res76 jj gg uu add gn i hi
 rw[ex,sub_self] at h
 have hz:= (mul_eq_zero.mp h.symm).resolve_left gn
 simp only[beam,show jet (1:F[X])=1 by simp[jet],mul_one,coeff_sub,coeff_C_mul] at hz
 exact sub_eq_zero.mp hz
private theorem dk76 {h:F[X]} (add:AddPoly h) : h.derivative.natDegree=0:=by
 have hh:=congrArg (fun t:F[X][X]=>t.coeff 1) (jet_lin add)
 simp only[jet_coeff,hasseDeriv_one,coeff_add,coeff_map,coeff_C,if_neg (by decide:(1:ℕ)≠0),add_zero] at hh
 rw[hh,natDegree_C]
private theorem sharper76 (J e h p:F[X]) (eq:J=h*e+p) (high:AddPoly h) (lt:e.natDegree<p.natDegree):
 (J*e).derivative.natDegree<e.natDegree+p.natDegree:=by
 have wd:(J*e).derivative=h.derivative*e^2+(p*e).derivative:=by
  rw[eq,add_mul,mul_assoc,<-pow_two,derivative_add,derivative_mul,derivative_pow]
  simp[CharTwo.two_eq_zero]
 rw[wd]
 refine natDegree_add_le _ _ |>.trans_lt (max_lt ?_ ?_)
 ·apply natDegree_mul_le.trans_lt
  rw[dk76 high,natDegree_pow];omega
 have dd:=natDegree_mul_le (p:=p) (q:=e)
 by_cases h0:(p*e).natDegree=0
 ·rw[derivative_of_natDegree_zero h0,natDegree_zero];omega
 have de:=natDegree_derivative_lt h0
 omega
private theorem full76 {S:Source F} {h l p G A B:F[X]} (f:Frame S 32 65536 h l p)
 (l1:l.coeff 1≠0) (jj:S.J=G*A) (gg:S.U=G*B)
 (ab:IsCoprime A B) (gn:G≠0) (an:A≠0) (bn:B≠0) (wn:(S.J*S.e).derivative≠0)
 (cost:S.e.natDegree+max S.e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree)
 (hi:S.U.natDegree+S.e.natDegree<=65350)
 (ch:30*A.natDegree <=31*(S.J*S.e).derivative.natDegree)
 (wd:(S.J*S.e).derivative.natDegree <= S.e.natDegree+max S.e.natDegree p.natDegree) :
 ∀ i:ℕ,i<32 -> (beam S.J S.e B).coeff i=S.e^33*(line l A).coeff i:=by
 have ud:S.U.natDegree=G.natDegree+B.natDegree:=by rw[gg,natDegree_mul gn bn]
 have jd:=f.jd
 rw[jj,natDegree_mul gn an] at jd
 have top:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 have uu:S.U=l*S.e^32+p^32:=by rw[f.eu,f.len]
 have cr:=cross76 _ _ _ _ _ _ _ _ _ jj gg uu f.low f.ej f.high gn an ab wn l1 cost
 have rs:=res76 jj gg uu f.low gn
 have l0:=lin_zero f.low
 have tc (i:ℕ) (hi:i<32) :
   (beam A (S.e*B) 1).coeff i*(line l A).coeff 1 =
   (beam A (S.e*B) 1).coeff 1*(line l A).coeff i:=by
  apply mul_left_cancel₀ gn
  rw[<-mul_assoc,<-mul_assoc,<-rs i hi,<-rs 1 (by decide),sub_mul,sub_mul,cr i hi]
  ring
 have tz:(A*(S.e*B)).derivative=0:=by
  by_contra nz
  have c:=charge l A (A*(S.e*B)) an nz (dvd_mul_right _ _) l0 l1 (by
   intro i lt
   have t:=tc i (by omega)
   rw[line_one _ _ l0,beam_one,mul_one] at t
   rw[<-t,mul_comm _ (C _ * A)]
   exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have d:=rs 1 (by decide)
  rw[beam_one,beam_one,mul_one,line_one _ _ l0] at d
  have sd:=natDegree_sub_le ((S.J*S.e).derivative*B) (S.e^33*(C (l.coeff 1)*A))
  rw[d,natDegree_mul gn nz] at sd
  have le:=natDegree_mul_le (p:=(S.J*S.e).derivative) (q:=B)
  have ce:=natDegree_mul_le (p:=S.e^33) (q:=C (l.coeff 1)*A)
  rw[natDegree_pow] at ce
  have cc:=natDegree_mul_le (p:=C (l.coeff 1)) (q:=A)
  rw[natDegree_C] at cc
  have lt:S.e.natDegree<p.natDegree:=by omega
  have dp:=sharper76 _ _ _ _ f.ej f.high lt
  have bo:S.e.natDegree<=1917:=by
   by_contra! h
   have pm:p.natDegree<=1982:=by omega
   omega
  by_cases hi:S.e.natDegree<1900
  ·omega
  have pm:p.natDegree<=1982:=by omega
  omega
 intro i lt
 have t:=tc i lt
 rw[beam_one,tz,zero_mul,zero_mul,line_one _ _ l0] at t
 have eq:=(mul_eq_zero.mp t).resolve_right (mul_ne_zero (C_ne_zero.mpr l1) an)
 have d:=rs i lt
 rw[eq,mul_zero] at d
 exact sub_eq_zero.mp d
private theorem jet32x76 (b c : F[X]) :
 (jet (b^32*c)).coeff 32 = b^32*(jet c).coeff 32 + (b.derivative)^32*c:=by
 obtain ⟨q,hq⟩:=jet_freeze b
 have co:(jet (b^32)).coeff 32=(b.derivative)^32:=by
  have hh:(jet b^(2^5)).coeff (1*2^5)=(jet b).coeff 1^(2^5):=by
   rw[<-map_iterateFrobenius_expand 2,coeff_map,coeff_expand_mul (by positivity),iterateFrobenius_def]
  rw[jet_pow]
  rw[jet_coeff,hasseDeriv_one] at hh
  exact hh
 rw[hq,coeff_add,coeff_X_pow_mul',coeff_C,if_neg (by decide),if_pos le_rfl,Nat.sub_self,zero_add] at co
 rw[jet_mul,hq,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,
  coeff_mul]
 simp [co,jet_zero]
private theorem absurd76 {H h e p J A B:F[X]} (high:AddPoly h) (ej:J=h*e+p)
 (dh:H.derivative.natDegree=0) (ee:e.natDegree=0) (db:B.natDegree=0) (an:A≠0)
 (en:e≠0) (pd:p.natDegree=2016) (da:A.natDegree=1024)
 (wd:(J*e).derivative.natDegree=1024)
 (sm:(H^32*(e*B)+p^32*A).natDegree=2016):False:=by
 have dp:p.derivative.natDegree=1024:=by
  have de:e.derivative=0:=derivative_of_natDegree_zero ee
  rw[ej,derivative_mul,de,mul_zero,add_zero,derivative_add,derivative_mul,
    de,mul_zero,add_zero] at wd
  have ne0:h.derivative*e+p.derivative≠0:=by intro z;rw[z,zero_mul,natDegree_zero] at wd;omega
  rw[natDegree_mul ne0 en,ee,add_zero] at wd
  have dx:=natDegree_mul_le (p:=h.derivative) (q:=e)
  rw[dk76 high,ee] at dx
  have ne:(h.derivative*e).natDegree≠p.derivative.natDegree:=by
   have g:=natDegree_add_le (h.derivative*e) (p.derivative)
   omega
  rw[A73.dom67 ne] at wd
  omega
 have eb:(e*B).natDegree=0:=by have:=natDegree_mul_le (p:=e) (q:=B);omega
 have zb:(jet (e*B)).coeff 32=0:=by rw[jet_coeff,hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega)]
 have bd:=Small.jetS (H^32*(e*B)+p^32*A) 32
 rw[sm,jet_add,coeff_add,jet32x76,jet32x76,zb,mul_zero,zero_add] at bd
 have h0:((H.derivative)^32*(e*B)).natDegree=0:=by
  have le:=natDegree_mul_le (p:=H.derivative^32) (q:=e*B)
  rw[natDegree_pow,dh,eb] at le
  omega
 have h1:((p.derivative)^32*A).natDegree=33792:=by
  have pn:p.derivative≠0:=by intro z;rw[z,natDegree_zero] at dp;omega
  rw[natDegree_mul (pow_ne_zero _ pn) an,natDegree_pow,dp,da]
 have h2:(p^32*(jet A).coeff 32).natDegree=0 \/ 64512<=(p^32*(jet A).coeff 32).natDegree:=by
  by_cases z:(jet A).coeff 32=0
  ·left;rw[z,mul_zero,natDegree_zero]
  have pn:p≠0:=by intro n;rw[n,natDegree_zero] at pd;omega
  right
  rw[natDegree_mul (pow_ne_zero _ pn) z,natDegree_pow,pd]
  omega
 have h3:=A73.dom67 (p:=p^32*(jet A).coeff 32) (q:=p.derivative^32*A) (by omega)
 rw[A73.dom67 (by omega),h3] at bd
 omega
private theorem impossible76 {S:Source F} {h l p G A B:F[X]} (f:Frame S 32 65536 h l p)
    (l1:l.coeff 1≠0) (dl:l.natDegree=16) (hs:∃y H:F[X], h=y+H^32 /\ y.natDegree=16 /\ H.derivative.natDegree=0)
    (jj:S.J=G*A) (gg:S.U=G*B) (ab:IsCoprime A B) (gn:G≠0) (an:A≠0) (bn:B≠0)
    (wn:(S.J*S.e).derivative≠0)
    (cost:S.e.natDegree+max S.e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree)
    (hi:S.U.natDegree+S.e.natDegree<=65350)
    (ch:30*A.natDegree <=31*(S.J*S.e).derivative.natDegree)
    (wd:(S.J*S.e).derivative.natDegree <= S.e.natDegree+max S.e.natDegree p.natDegree) : False := by
 have ud:S.U.natDegree=G.natDegree+B.natDegree:=by rw[gg,natDegree_mul gn bn]
 have jd:=f.jd
 rw[jj,natDegree_mul gn an] at jd
 have top:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 have uu:S.U=l*S.e^32+p^32:=by rw[f.eu,f.len]
 have ex:=full76 f l1 jj gg ab gn an bn wn cost hi ch wd
 have ex1:=ex 1 (by decide)
 rw[beam_one,line_one _ _ (lin_zero f.low)] at ex1
 have cop:IsCoprime B S.e :=
  (f.redU.of_isCoprime_of_dvd_left (show B∣S.U by rw[gg]; exact dvd_mul_left _ _)).of_isCoprime_of_dvd_right
    (by rw[f.len]; exact dvd_pow_self _ (by decide))
 have dv:B∣C (l.coeff 1):=by
  apply ab.symm.dvd_of_dvd_mul_right
  apply (show IsCoprime B (S.e^33) from cop.pow_right).dvd_of_dvd_mul_left
  rw[<-ex1]
  exact dvd_mul_left _ _
 have cn:C (l.coeff 1)≠0:=C_ne_zero.mpr l1
 have db:B.natDegree=0:=by
  have g:=natDegree_le_of_dvd dv cn
  rw[natDegree_C] at g
  omega
 have ac:IsCoprime A (S.e*B):=
   (f.red.of_isCoprime_of_dvd_left (show A∣S.J by rw[jj];exact dvd_mul_left _ _)).mul_right ab
 have rel (i:ℕ) (hi:i<32) := residue75 jj gg uu f.low gn i hi (ex i hi)
 have sa:=still75_of_rel ac (fun i _ hi=>rel i hi)
 have st:=still75_of_rel ac.symm (fun i _ hi=>(rel i hi).symm)
 have ma:=sa.mod32
 have mt:=st.mod32
 rw[natDegree_mul f.en bn] at mt
 have sep:=congrArg natDegree ex1
 rw[natDegree_mul wn bn,natDegree_mul (pow_ne_zero _ f.en) (mul_ne_zero cn an),natDegree_pow,natDegree_mul cn an,natDegree_C,db] at sep
 have ey:S.e.natDegree=0 \/ S.e.natDegree=32:=by omega
 obtain ⟨y,H,hh,dy,dh⟩:=hs
 have r:=((stillpow75 H).mul st).add ((stillpow75 p).mul sa)
 have md:=r.mod32
 have je:(y+H^32)*S.e*B+p*B=l*S.e^32*A+p^32*A:=by
  have t:S.J*B=S.U*A:=by rw[jj,gg];ring
  rw[f.ej,hh,uu,add_mul,add_mul _ _ A] at t
  exact t
 have de:H^32*(S.e*B)+p^32*A=p*B+(l*(S.e^32*A)+y*(S.e*B)):=by
  linear_combination je + (p^32*A-p*B-y*(S.e*B))*CharTwo.two_eq_zero (R:=F[X])
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at top;omega
 have ln:l≠0:=by intro z;rw[z,natDegree_zero] at dl;omega
 have yn:y≠0:=by intro z;rw[z,natDegree_zero] at dy;omega
 have lp:(l*(S.e^32*A)).natDegree=16+32*S.e.natDegree+A.natDegree:=by
  rw[natDegree_mul ln (mul_ne_zero (pow_ne_zero _ f.en) an),natDegree_mul (pow_ne_zero _ f.en) an,
   natDegree_pow,dl];omega
 have yp:(y*(S.e*B)).natDegree=16+S.e.natDegree:=by
  rw[natDegree_mul yn (mul_ne_zero f.en bn),natDegree_mul f.en bn,db,dy];omega
 have d0:(l*(S.e^32*A)+y*(S.e*B)).natDegree=16+32*S.e.natDegree+A.natDegree:=by
  rw[A73.dom67 (by omega),lp,yp];omega
 have d1:(p*B).natDegree=p.natDegree:=by rw[natDegree_mul pn bn,db,add_zero]
 have d2:(H^32*(S.e*B)+p^32*A).natDegree=max p.natDegree (16+32*S.e.natDegree+A.natDegree):=by
  rw[de,A73.dom67 (by omega),d1,d0]
 rw[d2] at md
 have ee:S.e.natDegree=0:=by omega
 exact absurd76 f.high f.ej dh ee db an f.en (by omega) (by omega) (by omega) (by omega)
theorem uBkn {S:Source F} {h l p:F[X]} (f:Frame S 32 65536 h l p)
    (wn:(S.J*S.e).derivative≠0) (l1:l.coeff 1≠0)
    (dl:l.natDegree=16) (hs:∃y H:F[X], h=y+H^32 /\ y.natDegree=16 /\ H.derivative.natDegree=0)
    (hi:S.U.natDegree+S.e.natDegree<=65350) : Cut S ((2097152+33*S.U.natDegree+96*S.e.natDegree)/96):=by
 obtain ⟨G,A,B,m,n,gn,jj,gg,ab,bez⟩:=uDdY S.J S.U f.jn
 have an:A≠0:=by intro z;exact f.jn (by rw[jj,z,mul_zero])
 have bn:B≠0:=by intro z;exact f.un (by rw[gg,z,mul_zero])
 have ud:S.U.natDegree=G.natDegree+B.natDegree:=by rw[gg,natDegree_mul gn bn]
 have jd:=f.jd
 rw[jj,natDegree_mul gn an] at jd
 have top:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 refine ⟨1,by decide,G,gn,?_,?_⟩
 ·by_contra hp
  have uu:S.U=l*S.e^32+p^32:=by rw[f.eu,f.len]
  have cost:S.e.natDegree+max S.e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree:=by omega
  have ch:=common S.J S.e S.U h l p G A B jj gg uu f.low f.ej f.high gn an ab wn l1 cost
  have wd:=uApm S.J S.e 1 h p f.ej f.high 1
  rw[beam_one,mul_one,natDegree_one,add_zero] at wd
  exact impossible76 f l1 dl hs jj gg ab gn an bn wn cost hi ch wd
 intro R _ _ σ x y nil hj hu _
 rw[pow_one] at nil
 rw[nil,add_zero,bez,map_add,map_mul,map_mul]
 change S.J.eval₂ σ x*_+S.U.eval₂ σ x*_=0
 rw[hj,hu,zero_mul,zero_mul,add_zero]
end uAny
end
end ProximityPrize.SubmissionBinaryLower.ucG
section
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
private theorem uC8q (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L)
  (lo hi:List BF64) (D0:ℕ) (hD:2^j*D0=524288)
  (ld:(linear emb lo).natDegree=2^(j+1))
  (split:Ndom=linear emb lo+(linear emb hi)^(2^(j+2))) :
  let U:=alphaY (C A.eta) B.num B.den
  ∃ (S:Source K) (a:K[X]),
   Frame S (2^(j+2)) D0 (linear emb hi) (linear emb lo) a /\
   S.J=J /\ S.e=e /\
   S.U.natDegree=U.natDegree/\B.den.natDegree=2^j*S.e.natDegree /\
   ∀ M:ℕ,Witness S M -> Mass (A.secondG B) U sites<=(M:ℤ):=by
 intro U
 let a:=J+linear emb hi*e
 let g:=A.gamma^4
 let V:=C g*U
 let S:Source K:=⟨e,J,V,2^(j+2)⟩
 have ys:U.Separable:=uic (c:=C A.eta) B.coprime
 have gn:g≠0:=pow_ne_zero _ A.gamma_ne
 have un:V≠0:=mul_ne_zero (C_ne_zero.mpr gn) ys.ne_zero
 have vd:V.natDegree=U.natDegree:=natDegree_C_mul gn
 have de:B.den.natDegree=2^j*e.natDegree:=by rw[ed,natDegree_pow]
 have jd:J.natDegree=e.natDegree+D0:=by
  apply Nat.eq_of_mul_eq_mul_left (show 0<(2:ℕ)^j by positivity)
  rw[num,Nat.mul_add,hD,de,Nat.add_comm]
 have red:IsCoprime J e:=by
  have rr:=A.u8l B
  rw[gd,ed] at rr
  exact (IsCoprime.pow_iff (by positivity) (by positivity)).mp rr
 have loc:V=Ndom*e^(2^(j+2))+J^(2^(j+2)):=by
  have loc:Ndom*B.den ^ 4=(C A.gamma)^4*U+(A.secondG B)^4:=B.locator
  rw[gd,ed,<- pow_mul,<- pow_mul,show (2:ℕ)^j*4=2^(j+2) by rw[pow_add];rfl] at loc
  unfold V g
  rw[map_pow]
  linear_combination -loc-J ^ (2 ^ (j+2))*CharTwo.two_eq_zero (R:=K[X])
 have redU:IsCoprime V (e^(2^(j+2))):=by
  have r:IsCoprime (J^(2^(j+2))) (e^(2^(j+2))):=red.pow
  obtain ⟨u,v,eq⟩:=r
  refine ⟨u,v-u*Ndom,?_⟩
  rw[loc]
  linear_combination eq
 have ej:J=linear emb hi*e+a:=by
  unfold a
  linear_combination -(linear emb hi*e)*CharTwo.two_eq_zero (R:=K[X])
 have eu:V=linear emb lo*e^(2^(j+2))+a^(2^(j+2)):=by
  unfold a
  rw[loc,split,add_pow_char_pow _ _ 2,mul_pow]
  ring
 have du:V.natDegree=max (2^(j+2)*e.natDegree+2^(j+2)/2) (2^(j+2)*a.natDegree):=by
  have dx:=A.u0d B j J e gd ed (linear emb lo) (linear emb hi) ld split
  rw[vd]
  change (alphaY (C A.eta) B.num B.den).natDegree=_
  rw[dx,de,show (2:ℕ)^(j+2)=2^j*4 by rw[pow_add];rfl,
   show (2:ℕ)^j*4/2=2*2^j by omega,show 2^j*4*e.natDegree=4*(2^j*e.natDegree) by ring,
   Nat.add_comm]
 have frame:Frame S (2^(j+2)) D0 (linear emb hi) (linear emb lo) a :=
  ⟨rfl,⟨j+2,rfl⟩,jn,en,un,red,redU,add_linear _ _,add_linear _ _,ej,eu,jd,du⟩
 refine ⟨S,a,frame,rfl,rfl,vd,de,?_⟩
 intro M hm
 rw[gd]
 exact frame.bound j U ys g rfl hm sites
theorem uCRR (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^3)) (ed:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (wn:(J*e).derivative≠0) (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  (8*65351<=8*U.natDegree+B.den.natDegree) \/
  96*Mass (A.secondG B) U sites <= 2097152+33*(U.natDegree:ℤ)+12*(B.den.natDegree:ℤ):=by
 intro U
 obtain ⟨S,a,f,sj,se,dy,dz,bound⟩:=uC8q A B 3 J e jn en gd ed num sites low3 high3 65536
  (by decide) (udv emb low3 4 (by decide) (by decide +kernel)) split3
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=8*S.e.natDegree at dz
 by_cases d:8*65351<=8*U.natDegree+B.den.natDegree
 ·exact .inl d
 right
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 have l1:(linear emb low3).coeff 1≠0:=by
  rw[show 1=(2:ℕ)^0 by decide,uek]
  exact (map_ne_zero_iff emb (emb).injective).mpr (by decide +kernel)
 have dn:(S.J*S.e).derivative≠0:=by rwa[sj,se]
 have cut:=uAny.uBkn f dn l1 (A73.unt emb).dl ⟨_,_,A73.high67 emb,(A73.unt emb).dy,by rw[A73.u0G,natDegree_C]⟩ (by omega)
 have le:=bound _ (f.witness cut)
 omega
end ProximityPrize.SubmissionBinaryLower.ucG
end
end
section
section ProofsZhPayFst73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
private abbrev WD:=Proof.step
private abbrev WS:=Proof.sum
private abbrev JA:=(nG 0x836c24)
private abbrev JB:=(nN 0x7f2039)
private abbrev JC:=(nI 0xc1ec10856)
private abbrev JD:=(jI 525706 0x43e171786a743fcc007090d3d)
private abbrev JE:=(nAs 0xc04303984e21d2406)
private abbrev JF:=(nI 0xc10c1e856)
private abbrev JG:=(nG 0x83688e)
private abbrev JH:=(nI 0xc10856c1e)
private abbrev JI:=(nI 0x856c1ec10)
private abbrev JJ:=(nCQ 0x1e0071ff12a7)
private abbrev JK:=(nI 0xc1e856c10)
private abbrev JL:=(nN 0x7f2039)
private abbrev JM:=(nG 0x840852)
private abbrev JN:=(nW 0x41c773f0a5)
private abbrev JO:=(nG 0x83e852)
private abbrev JP:=(nKX 0x8841d7f81a0820f)
private abbrev JQ:=(nG 0x82ec30)
private abbrev JR:=(nW 0x41c773f0a5)
private abbrev JS:=(nBl 0x2e0399d038187)
private abbrev JT:=(jI 2282514 0x58b85e3a633c4c3aad12f1c4bc1781b9225c112f1225c6225faafcb6700cdac4bc28ebdbb9fa501cef03703beb69582cf)
private abbrev JU:=(nDN 0x35ae17e370bfc2a59344bf1c4bf02e17e4897c112fc4897c6897faac03a28ebd88a542c4bf2a3af6646c0ea7d70bf053e8dae82cf)
private abbrev JV:=(nGA 0x14b4523f1958923671f0369d02338f019c7c6ce3f17a1481d0b01587e49f42c033a4c38df99c7b2f782428a47ce7434c8ad78f6984059f)
private abbrev JW:=(WD 59 (nAB 0xad70bf7d0096f002712f83d700be7e2f9fda8ebd138086b301d1d7ae37f06f1be7e01fef9ff999a08ae17ddfe7a087df3f02cf) (nAB 0xbb85d7e20153871a25e1aefc3ac181ac1e5ac18f583ebac1849c32a57fdc9c31aa61dc4fd9d603be12b86e17021f67ad834f))
private abbrev JX:=(WD 52 (WD 60 (nQz 0x16e172f880444bc1fa3b338f23907ce1f912e752cfba25e0b85c6fd1fc8ebd81af) (nF1 0x2ee17052bfe9f10095c2f87f4707f4701fa3e2fd1c3fd1f97f474dc83ee1ffb578e95ff3a70e7ae17dae73ab1d7b069f)) (WD 48 (WD 53 JS (nBV 0xbb85c16d5fa7c402512f02e17088970112f088970e25f148972625f15c83e1720fb97fb6afc31939e8979bfa3ab1d7b069f)) (WD 61 (nIC 0x203014340389ea8588027f) (nF1 0x2ee170528de9f100944bc02bbc2225c044bc2225c3897c5225c9897ce3fe946fcb907ce8979319386e0fab1d7b069f))))
private abbrev JY:=(WD 50 (WD 58 (nAp 0x57148f76985652ce2338e0671ecce3ea338e2946fa946e6ef0ee2fcb53c4671c4ce3ed837f6291d5837c6cebc0cfc1ac834f) (WD 52 (jI 1967378 0x2d70bade202d70b8444b808979912f9444b8444bb444b8ec23b8bf912f088970912f3b06f8ae173dc2fcec5d069f) (WD 48 (nD5 0xb5c2e370be5e2052e172112e044bd912fa889716d5f730045b57b8ff225e2225c4897bd9d7763fe057d70b84af) (nAz 0x57148e2c1bf36985652ce2338e0671ecce3ea338e2946f306b26946ee3fcce3c4671c4ce3c07ffd70c94b3bd9d784ef)))) (WD 44 (nHZ 0x4b8a475da6115837ca52ce119c7019c7999c7ca338e14a37296a79d28dc6ef0ee37e338e1338fbb06f86291cf675f98359069f) (WD 52 (nBU 0xbb85d7e202ff470912e044bcd12f948974c4be9720fb8df225c28979d28de6897ad12f0dc2e76d5f819f8ebd834f) (WD 48 (WD 53 (nBl 0x2e0399d038187) (nAp 0x57148e3c1ff36984a671e9148e4338e0671ecce3ea338e2e41f6380a2e41ee47c671c4ce3d58ffc76e1c0bf99c7aab5b84af)) (nBV 0x8b8a4786d4f26d30a5ce3c5a59c1671c0ce3c6671f959c70528ded4a37b91fb38e0e71e7bbc3d2b9ef2e71e0d9d7f306b3069f)))))
private abbrev JZ:=(WD 60 (WD 62 (WD 48 (nJ3 0x2ee17044affa7c401625f13f4748aa4fae1a8184aa4fb87f9ac1f1912e3a25e7b19bf7c4be2b9ce095f) (WD 63 (nAb 0x56b85f142825e206ac81948168a25e0225f944bc6897f5897851d7ba8ebd70be8359d225f80ff701254f7aac81918dae84ef) (jI 2098318 0x96291c0b53d2d309573de0c1bd8c1bce17b38f90ce3999c7be26fa2e7b9d9d7e753c81af))) (WD 51 (nKd 0xa0184f5771bf07165c3f9a8c095f) (WD 53 (nK 0x186a43341f1059431) (jI 2155790 0xbb85c1b85c9f10054e1c44e1da3b5c9720fb87f912e3a25e2a967f29c3835dfb31d7b069f)))) (WD 58 (nBV 0xbb85cbf1005095c5aefc1d60c06b078b5830f583e5d60c1270cd270c354c3b87fd9d61a57fc6897b370b8a12bb6cf5b069f) (WD 44 (nHZ 0x4b8a475da6115837ca52ce119c7019c788671c6ce3e519c70a51b94b53ce946e3778771ff338fbb06f86291cf675f98359069f) (WD 52 (nF1 0xbb85c1b85c9f1007b85c144bc1fd1c1225c044bc2225c3897c5225d3720fb8bfa83bd6946f7fe8e4b6aff31d7b069f) (WD 48 (nB3 0xb5c2e3b57e5e204912f05c2e4225c089790897344bea225c5b57dcc0116d5ee3fd12fdd9d7763fee44bf5fa384af) (nAp 0x57148e328df369852671e252ce2338e0671e4338e6ce3ea338e2946f306b26946ee3fd9c7c09ffd70b99c7cd9d79851384af))))))
private abbrev Ja:=(nW 0x41c773f0a5)
private abbrev Jb:=(nBV 0x2ee17052bfe9f100544bc344bc0739c2a0ec050778a83b0e83be5a0ecf720f85c83ee27efd19f549bae73ab1d7b3dc2e059f)
private abbrev Jc:=(nEB 0x5970b87263d27880a9b771044b8044bc4112e3225f2844ba5fa3cae41e1720f723f112f3a51bf66ddeb1d7a76d5f059f)
private abbrev Jd:=(WD 48 (WD 53 (nBl 0x2e0399d038187) (nF1 0x2ee17052bfe9f1005897c344bc0b85c2225c044bc2225c3897c5225d3720fb95fb6afc3193ae8978ae73ab1d7b069f)) (WD 61 (jI 398858 0x28240e02a0e82389fd6f1d2c) (nF1 0x2ee1705fd5e9f100544bc344bc0513f888970112f088970e25f148972745738ffa51bf2e41faa89feb1d7b3c64e059f)))
private abbrev Je:=(nW 0x41c773f0a5)
private abbrev Jf:=(nG 0xc3182e)
private abbrev Jg:=(nHZ 0x4b8a475da611651bc6671e1296708ce380ce3ccce3e519c70a51b94b53ce946e3778771bf19c7cb06f86291cf675f7835906df)
private abbrev Jh:=(WD 59 (nAB 0xad70bf7d0096f002712f83d700be7e2f9fda8ebd138086b301d1d7ae37f06f1be7e01fef9ff999a08ae17ddfe7a087df3f02cf) (nAB 0xbb85d7e20153871a25e1aefc3ac181ac1e5ac18f583ebac1849c32a57fdc9c31aa61dc4fd9d603be12b86e1701ff67ad836f))
private abbrev Ji:=(nDN 0x25a291f6b4c2afef3e6ce3c13df7919c70338f119c71e71f299c70ca372b83fef28dc7de1ce9ff907f14523c0ffa0d672b3af82cf)
private abbrev Jj:=(WD 52 (WD 60 (jI 2102670 0xa5c2f0257fc8788122e17c07e8f8b907ce1fc225e34aff8d4b3e75c2f98739e98ebd81fa3fa) (nF1 0x2ee17052bfe9f10095c2f87f4707f4701fa3e2fd1c3fd1f97f474dc83ee1ffb578e95ff3a70e7ae17dae73a71d7b06df)) (WD 48 (WD 53 (nBl 0x2e0399d038187) (nBV 0xbb85c16d5fa7c402512f02e17088970112f088970e25f148972625f15c83e1720fb97fb6afc31939e8979bfa3a71d7b06df)) (WD 61 (jI 398730 0x101141a00e27d482c89a) (jI 2286866 0x2ee170495ff4f8804a3ee015de1112e0225e1112e1c4be2912e5a3af6e37e4a37a40c73e019b3a3ee6b9ceac64e069f))))
private abbrev Jk:=(WD 50 (WD 58 (nAp 0x57148f76985652ce2338e0671ecce3ea338e2946fb837e2ef0ee37cb53c4671c4ce3ed837f6291d5837c6cebc0bfc1ac836f) (WD 52 (jI 1967378 0x2d70bade202d70b8444b808979912f9444b8444bb706f86c23b8df912f088970912f3b06f8ae173dc2fbec5d06df) (WD 48 (nD5 0xb5c2e370be5e2052e172112e044bd912fa889716d5f730045b57b8ff225e2225c4897bd9d7763fe057d70b84af) (nAz 0x57148e2c1bf36985652ce2338e0671ecce3ea338e2946f306b26946ee3fcce3c4671c4ce3c07ffd70c94b3bd9d784ef)))) (WD 44 (nHZ 0x4b8a475da6115837ca52ce119c7019c7999c7ca338e14a37296a79f06fc2ef0ee3fe338e1338fbb06f86291cf675f7835906df) (WD 52 (nBV 0xbb85cbf100bfd1c1225c044bc6897c5225cf720f85c83ee3fe44b828978e946f1a25e5a25e0dc2e3a57fef1d7b0c4be069f) (WD 48 (WD 53 (nBl 0x2e0399d038187) (nAB 0x56b85f195ffcbc40d625f22e17c912f044be644bfaa25e1475eea3af4ce0238df44bc312f95300631b5d02ff12f979cf04af)) (nAB 0x97148f1b53d369855ce3cb4b3859c70671e6671fab38e14a37cc1accd28dee47d9c70e71e01fff5c395cf7ae71e1b3af84ef)))))
private abbrev Jl:=(WD 60 (WD 22 (WD 62 (WD 48 (nJ3 0x2ee17044affa7c401625f13f4748aa4fae1a8184aa4fb87f9ac1f1912e3a25e7b19bf7c4be2b9ce095f) (WD 63 (nAb 0x56b85f142825e206ac81948168a25e0225f944bc6897f5897851d7ba8ebd70be8359d225f80ff701254f7aac81918dae84ef) (jI 2286734 0x8a8a4785a9e45a6154b9ef8c1bc8ea798e0de385e671f9338e3ce3cfaf59a173de6b3af827f))) (WD 51 (nKd 0x280613d471bf07165c3fb955069f) (WD 53 (nK 0x186a83e219a86282c) (jI 2151951 0xb2e17825c2f24f1022ce1c24e1d03907c1720fb89fd12e1e25e154b3ecce1c0f39cbc75ec176bb4)))) (WD 48 (WD 52 (jI 2155918 0x2dc2e2f88015c2ea3907ce1fc8970d12f0d4b3e8b85c2b85c04affae3af604fac37e8d6) (WD 53 (nBl 0x2e0399d038187) (jI 2098447 0x2b5c2f0caffa5e204a897e47e8f923af351d7861c04e1fe225e7225f2b730867b7ae897e539cf095f))) (WD 64 (jI 2098575 0x8b148e0170b25a6109cced6a59e460f90a9679c1f8ce39cce3cf7d724733b1399d8327ce018376) (jI 2151698 0x2cb85e14affa4f102ae7385fb700fdbe2fdb86fdbf2fedc188392953b1c41ce0ff71f3e25e7c4caebce777a1e059f)))) (WD 58 (nBV 0xbb85cbf1005095c5aefc1d60c06b078b5830f583e5d60c1270cd270c354c3b87fd9d61a57fc6897b370b8a12bb2cf5b06df) (WD 44 (nHZ 0x4b8a475da6115837ca52ce119c7019c788671c6ce3e519c70a51b94b53ce946e3778771ff338fbb06f86291cf675f7835906df) (WD 52 (nHc 0x2ee172fc402512f07f47048970112f088970e25f148974dc83ee2ff12f96946f7a25e0dc2e3b6afef1d7b06df) (WD 48 (nB3 0xb5c2e3b57e5e204912f05c2e4225c089790897344bea225c5b57dcc0116d5ee3fd12fdd9d7763fee44bf5fa384af) (nAB 0x5dc2e14e1d3e202512f0d77e1d60c0d60f2d60c7ac1f5d60c24e1977771b3d6cc9c338bfb3ac05fef1c6e89785a8f056f))))))
private abbrev Jm:=(nW 0x41c773f0a5)
private abbrev Jn:=(nHZ 0x4b8a475da611651bc6671e1296708ce380ce3ccce3e519c70a51b94b53ce946e3778771bf19c7cb06f86291cf675ef835907df)
private abbrev Jo:=(WD 59 (jI 263692 0x63222081258e77f030fc961896c) (nAB 0x2ee175f880544bc689786e170ed5e06d5f96d5e3dabfaed5e1225ca95ff760df8ac23dc5fdc2e03ff70b80bfb62edc257036f))
private abbrev Jp:=(nHj 0x22d148f5ad30a5fde7c6ce3c09efbc4671c0671e119c70f38f8a671c1946e2b83fe7946e1f7873a7ff20fe14523ee8359c5675f059f)
private abbrev Jq:=(nF1 0x2ee17052bfe9f10095c2f87f4707f4701fa3e2fd1c3fd1f97f474dc83ee1ffb578e95ffbae17dae73971d7b3a70e06df)
private abbrev Jr:=(nHc 0x2ee172fc402ee170512f0225f0912f0d12fe544bc344bcf60dfb87f912e3a25ecdc2e3a57fdf1d7b3e0de06df)
private abbrev Js:=(jI 2156050 0x2ee170370b89f1002a25e0d12f0689780897c1225e0d12fe2a25e3dc83e0b907dc4fe44ba58ebd86e738ffd1c3c073f6)
private abbrev Jt:=(jI 2151698 0xb2e17852bfe93c40ab9ce1225c0897848970c897e544b9ee41f0b907dc8fe25eec75ecfce72d70be7a6678625e069f)
private abbrev Ju:=(WD 42 (nBj 0xbb85c24affcf8805897c689782e171112e044bc444b8e25f2912eb475ede019b757eb7979a25e5739d66d5f83ef) (WD 32 JM (WD 32 (nKX 0x8841d7f81a0820f) (nDN 0x4b4523c5c1ff95a6156359f3671e09efbc8ce3819c788ce38f38f94ce38651ba506b33946e37d70dd7fb9cfeb5add2b3af840f))))
private abbrev Jv:=(nW 0x41c773f0a5)
private abbrev Jw:=(nGv 0x8effe439a)
private abbrev Jx:=(nCs 0x129a019c0874ba411882880ff)
private abbrev Jy:=(nBj 0x26e170dc2e83f47db75e2225fe444b8c8974a25fe287279b9ce3475edcdfa25e344bfd6019b033e9aaf8b231e6897f842f)
private abbrev Jz:=(nN7 0x50ac2404bd4438dc4723f236a862f)
private abbrev J0:=(nKd 0x90a60949421543a11c4fe47760b1f)
private abbrev J1:=(nKd 0x90a60949421dc2387fc969aa60b1f)
private abbrev J2:=(jI 533516 0x3406498097814ab1d8a6fbe97c097f058f)
private abbrev J3:=(nNd 0x187ee798495cde2dcb349dcf07dcf3392cf9c6e98002e98191dcf1a6e590fd31c6b0c7b3372c9c2fdea0c6837b51828400afd02ffc10ff73cc2df6f03ef)
private abbrev J4:=(jI 2016786 0x95c2f0657fc8559f121bc0a1ce8317e062fc01477a4ab3e0a9df8e63060a9dfb79fe1bcac4b8339cf36e3d1c37be)
private abbrev J5:=(jI 1416 0x18073bec99116)
private abbrev J6:=(nEW 0x2008442069b9ff8929a340)
private abbrev J7:=(nF0 0x498a470c523a1a2bcc3938719c77c13b8625fc2ad6e579c50c4bfb71f8ce384ce3c16fd193f2671e1552708df)
private abbrev J8:=(nFz 0x53148e3148f0d15ec3938e338e6338f704ee312fe2ad6eaf38a312fee7fcce3c5193c0cf99c78aa93846f)
private abbrev J9:=(jI 2552848 0x1524523e24523eb488045641319c7c39c7c6ce3c6ce3c04fdac39dd2fc6a2eae71f1cca8198c949d5d6497baf846f)
private abbrev JAA:=(nH6 0x10109428819ce7748aa500ae810f)
private abbrev JAB:=(WD 41 (nOY 0x220184640a2b4040323a3fa0a97a1e8085f) (WD 26 (WD 43 (WD 45 (nH8 0x22941783aff6a050934ea5040f) (jI 2831376 0xea6b36786b36794eb2106174803e1b2a101cf8501cf8c80e78c80e7ad18a6b75ff00f239a039f091e210849550c5259056f)) (nBj 0x525c2f8970bea02508b2e74e4e4712f8625f1f27203939f8b2e701fee2a8b9ff55253a510e8093f2729e4e571d7b834f)) (nGv 0x8effe439a)))
private abbrev JAC:=(nHp 0x126291c3148e51ac115d681157586671e1338f1aaeb02aeb5d75a076b0e6dafcf0380e7e7c9f8deeb9cd289aabac955d6040f)
private abbrev JAD:=(nF5 0x2339ed78e7b5ea1e7108b252176f2c26abe29aaf99355e64d57df112a314960b1d12f14963a7f4d57c4abad027e105a846f)
private abbrev JAE:=(WD 45 (jI 2286609 0x26e170dc2e8e73c844bfc912fe0897ff739e7475edb5ff84e073f00cdb9ac019f5da44bf8a25e1fd1ca44bf840f) (jI 2552849 0x424cf6bc4cf6bd7c2789223bd26aba66ab804d57f9223bde8256dd2feadadbbc0e0b9cf6cd57089aaf8a3987acd57040f))
private abbrev JAF:=(nG 0x85882c)
private abbrev JAG:=(WD 45 (nBV 0x9b85c1b85c501dc2e82c442a38d12f0512f0c89702151e4e82cf9aac96fb7b9fffe8e1ba0bc26561e85474a151e71d7b059f) (jI 2556944 0x21267b5e267b5eb12fe249a1f89aaf0cd578d355c69aaeb534cf50ed749530fb9bf9aaf1a3987aaaeb016fd04ad82cf))
private abbrev JAH:=(WD 45 (nAB 0x1370b86e17280ee2e82c88547344bc28978c897042a3d3a0b019f6fb7b9fffd1c6e82f132b03355b50a8f28547b8ebd834f) (jI 2557456 0x81267b5e099ed78b12fe092687c89aaf03355e0d355c1a6ab8b534cf3ca987dcdff355e0d1cc3c555d6021dae8e8256f4))
private abbrev JAI:=(nBH 0x69b85f8dc2fdd02d04ff053ce20a3b4144bf8a25fce25f03ce2d1a825bf47c76bc3bf47cfc613a3fd414047fce24f9c4b855d834f)
private abbrev JAJ:=(WD 47 (jI 525329 0x700cc869229282a22206a3a22e7fe54c09fa3a042f) (jI 2425748 0x2170ba97e02970b8044b826f0b148b4937840e93214a121cd842be86c704ef14a1239fd48b5a2e17009f37840225e09c71ccde1010f))
private abbrev JAK:=(nG 0x82c858)
private abbrev JAL:=(nG 0x8a88a4)
private abbrev JAM:=(nAL 0xc020041a36fff3442e40)
private abbrev JAN:=(nDT 0x64b8040305c08daffcd636c6)
private abbrev JAO:=(nEW 0x2008442069b9ffa909a340)
private abbrev JAP:=(nA0 0x153148f8c523ea11489a5bd4ce3c6671f899c7e79c780ce3fe696f45ac3996b0e5b5ff81c053f9c7adf364f2f8023f8449738f040f)
private abbrev JAQ:=(WD 45 (nEr 0x9b85c6e17852ce112f144bcc89701feea58bf46a8169bf46dafea935225c512f05bf1a8ba5b026d5858f) (nF5 0xe9acd9c6b36750d5d84347e09d976101cf14073cc80e701ff7ba28bb5362a35498416a6ed4db71f2039c501cf06be478805af))
private abbrev JAR:=(jI 1836304 0x5a8ee8ab3cccaf0512f0a25e051de5567869df2971e1914434efb7bf912f751dee437a6e1709df)
private abbrev JAS:=(nN7 0x50ac2404bd4438dc4723f236a862f)
private abbrev JAT:=(jI 394379 0x318805835074be737840601ff)
private abbrev JAU:=(jI 1160 0x180e77e5ba01ff)
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private theorem uDyK {i b v k r e w g a z u n D remU remA remT height c y:ℤ}
 (q0:0 <= i)
 (q1:0 <= i-b)
 (q2:0 <= b)
 (q4:0 <= 1-i-v)
 (q5:0 <= e)
 (q6:0 <= 1-e)
 (q7:0 <= r)
 (q8:0 <= k+i)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q12:u <= z+k-r+w/\z+k-r+w <= u)
 (q13:0 <= D+remU)
 (q15:0 <= 1-remU)
 (q16:0 <= k-a-2*g+2*w\/0 <= 2*k-r+2*w)
 (q17:0 <= g-1\/0 <= -g-1\/0 <= -r\/0 <= r-2\/0 <= -w\/0 <= w-2)
 (q20:0 <= 1-remA)
 (q21:0 <= remT)
 (q22:0 <= 1-remT)
 (q23:g <= 0/\0 <= g)
 (q24:0 <= r+i-w)
 (q26:0 <= -v\/0 <= r-2)
 (q29:0 <= D+k-r+w\/0 <= D-k+r-w)
 (q37:0 <= c)
 (q39:0 <= y+remT)
 (q41:0 <= -1-(5831375680*i-5620137451*v+2617931920*k+1993901250*r-700403130*e-1517298430*w-1272229840*g+357210430*a-357210430*(remA)+1293498120*D+331108450*c+1324433800*y))
 (extra42:0 <= (0)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(4))
 (extra43:0 <= (-2)-(r-e)\/0 <= (r-e)-(0))
 (extra44:0 <= (-4)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(0))
 (extra45:0 <= (-2)-(a-remA)\/0 <= (a-remA)-(0)):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D remU remA remT height c y)
  jNo
  (WD 25 (WD 26 (nN 0x3d5035) (WD 27 (WD 13 (jI 4600593 0xe29de2830fe44ef14187f122968b75ac5c9c649f62a95327bf53464dc1fca68c9b83f876d884c1f49abcb3baa54efc7deac99a87ede8d4d193707f70188fd1aa4b4157c4a5e5f76d884c1f037ce04f027d40d7) (nDZ 0x409d9a7892f087669e24b39c6fc1edf0f3a22276f187fbf977329ce974a2f09ce974a2f05607a9e3f107fbf977309ecf5371b3c65fecbe3082616171109ecf5371b1a84acd53d793fac0f53c7fb52ecf0367a)) (WD 21 (WD 20 (WD 28 (nI 0xc12c1e838) (WD 14 (nG 0x81cc24) (WD 14 (nG 0xc2581c) (WD 14 (jI 4330637 0x13bc5061e013bc506193d9ea6e3604bd4afcfb93bc5061f265191fb19e3f0aa54c9ec09de2830f03c5847a0d09a326e0f0a77e3ef554b8905afbe) (WD 14 (jI 4334607 0x105d9a7892f11d9a7892ddc6fc1edf1f67a9b8df20042e50747b3d4dc6dd05c712ab37b3d4dc6ce5e96be2b78fe3fdfcbb9ac0085ca0eee74ba517884c2c2e2374bb3c0d981cf) (WD 14 (jI 4330637 0x13bc5061e013bc50619268c9b83e04bd4afcfb93bc5061f2c1614d2f9e3f0aa54c9ec09de2830f03c5847a0d09a326e0f0a77e3ef554b8905afbe) (jI 4469775 0x8162ad91e9e23156c8f4d62f147ae78af64ede1f1cbd69dec78d2521804d197ad3bd8b9a7cf56cf10b0e618ca2cbd69dec5e5f8d4e9fc6b569290c026ec0bf0993f625b724ac81cf))))))) (jI 4334608 0x417669e24bc47669e24b771bf07b7c7d9ea6e3731fefe5dce20042e50721fefe5dcc5ecf5371b74171c4aac42616171117b3d4dc6ce84acd53d79bf00217283bb9d2e945e34bb3c0d9828f)) (WD 28 (nI 0xc12c1e838) (WD 20 (WD 14 (nG 0x81cc24) (WD 14 (jI 4334478 0x103b34f125e07669e24b81e5decebe673aebd5cbd9ea6e375ecf5371b32f4b5f159e3e3fdfcbb98673aebd5c52ecf03671ce974a2f0130b0b88d71bf07b7c077) (WD 14 (jI 4068495 0x4ef14187813bc506190f2ef67584bd4afcfbcef141878cd193707acd1937078e5191fb19e3f2a95327b09de2830f0f1611e8349a326e0f0352f439551e5decebe) (WD 14 (jI 4334479 0x207669e24bc0ecd3c496dc6fc1edf01e5decebe673aebd5cbd9ea6e36a976781b34f67a9b8d997a5af8acf1f1fefe5dcc339d75eaf5ce974a2f0130b0b88da5d9e06cc077) (WD 14 (jI 4068494 0x4ef14187813bc50619cbd4afcfbcef141878cd193707acd1937078f44816279e3f2a95327b09de2830f0f1611e8349a326e0f0352f439551e5decebe) (nIE 0xc13bc5061f813bc5061e47ac3b0b484bd4afcfe13bc5061fc53bf1f7aa10695c28989eb0ec2d254efc7dea9e5f2a95327bc458730c6549a326e0fdb28c8fd8fe)))))) (jI 4334479 0x207669e24bc0ecd3c496dc6fc1edf01e5decebe673aebd5cbd9ea6e36a976781b32130b0b8887b3d4dc6cd0959aa7a78f8ff7f2ee619cebaf57ae74ba5178a5d9e06cc0a7)))))) (WD 20 (jI 4330129 0x4ef14187813bc5061cf67a9b8d84bd4afcfa4d1937078154a993dc4d19370784d19370789c0a788f8154a993dc1c6861c38c5c9c649c65191fb1865191fb19e7d3814f11f009d3bf1f7aa053) (jI 4330385 0x9de2830f013bc5061a7b3d4dc6c12f52bf3e49a326e0f0154a993da268c9b83c13464dc1e13814f11f0154a993db62e4e324cd3bf1f7aa3682b3b391b4159d9c9e7e9c0a788fc0e3430e1c0a7)))
  ⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨⟨q4,q5⟩,⟨q6,q7⟩⟩⟩,⟨⟨q8,⟨q9,q10⟩⟩,⟨⟨q12,q13⟩,⟨q15,q16⟩⟩⟩⟩,⟨⟨⟨q17,⟨q20,q21⟩⟩,⟨⟨q22,q23⟩,⟨q24,q26⟩⟩⟩,⟨⟨⟨q29,q37⟩,⟨q39,q41⟩⟩,⟨⟨extra42,extra43⟩,⟨extra44,extra45⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDyL {i b v k r e w g a z u n D remU remA remT height c y:ℤ}
 (q0:0 <= i)
 (q2:0 <= b)
 (q4:0 <= 1-i-v)
 (q6:0 <= 1-e)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q13:0 <= D+remU)
 (q15:0 <= 1-remU)
 (q20:0 <= 1-remA)
 (q22:0 <= 1-remT)
 (q23:0 <= g-16)
 (q26:0 <= r-g)
 (q31:0 <= 2*r+i-w)
 (q37:0 <= c)
 (q39:0 <= y+remT)
 (q41:0 <= -1-(5831375680*i-5620137451*v+2617931920*k+1993901250*r-700403130*e-1517298430*w-1272229840*g+357210430*a-357210430*(remA)+1293498120*D+331108450*c+1324433800*y)):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D remU remA remT height c y)
  jNp
  (jI 4067728 0x2778a0c3c4ef1418618d5cd6b5e02b755891703c2d3bc5061e2a95327b4d193707a68c9b83c552a64f69c0a788f29bf4db98b73c66553814f11ef80158f9401)
  ⟨⟨⟨⟨q0,q2⟩,⟨q4,q6⟩⟩,⟨⟨q9,q10⟩,⟨q13,q15⟩⟩⟩,⟨⟨⟨q20,q22⟩,⟨q23,q26⟩⟩,⟨⟨q31,q37⟩,⟨q39,q41⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDyM {i b v k r e w g a z u n D remU remA remT height c y:ℤ}
 (q0:0 <= i)
 (q1:0 <= i-b)
 (q2:0 <= b)
 (q3:0 <= v)
 (q4:0 <= 1-i-v)
 (q5:0 <= e)
 (q6:0 <= 1-e)
 (q7:0 <= r)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q12:u <= z+k-r+w/\z+k-r+w <= u)
 (q20:0 <= 1-remA)
 (q22:0 <= 1-remT)
 (q23:0 <= g-16)
 (q25:0 <= -v\/0 <= e-1)
 (q26:k <= r-w/\r-w <= k)
 (q27:0 <= r+i+D-g)
 (q31:0 <= -v\/0 <= r-2)
 (q37:0 <= c)
 (q39:0 <= y+remT)
 (q41:0 <= -1-(5831375680*i-5620137451*v+2617931920*k+1993901250*r-700403130*e-1517298430*w-1272229840*g+357210430*a-357210430*(remA)+1293498120*D+331108450*c+1324433800*y))
 (extra42:0 <= (0)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(4))
 (extra43:0 <= (-2)-(r-e)\/0 <= (r-e)-(0))
 (extra45:0 <= (0)-(r-e)\/0 <= (r-e)-(2))
 (extra46:0 <= (-1)-(y)\/0 <= (y)-(0))
 (extra47:0 <= (-4)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(0))
 (extra48:0 <= (0)-(i)\/0 <= (i)-(1))
 (extra49:0 <= (0)-(w)\/0 <= (w)-(1))
 (extra50:0 <= (-1)-(k)\/0 <= (k)-(0))
 (uiW:0 <= (-2)-(a-remA)\/0 <= (a-remA)-(0))
 (ukR:0 <= (0)-(2*k-w)\/0 <= (2*k-w)-(1))
 (uey:0 <= (-1)-(k-w)\/0 <= (k-w)-(0))
 (extra54:0 <= (0)-(v)\/0 <= (v)-(1)):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D remU remA remT height c y)
  jNq
  (WD 21 (WD 22 (jI 774 0xcb3e1e4157) (WD 23 (WD 24 (WD 25 (jI 1541 0x30453d7ff2) (WD 26 (WD 27 (WD 17 (jI 4330126 0x4e053c47c09de2830d268c9b83e00a2439bd0aa54c9ec4e053c47c0aa54c9ec0470e7a84379e4decf5371b53814f11f09a326e0f58b938c93009d3bf1f7aa047) (jI 1030 0x189f379b822f)) (jI 263177 0x4942711e6fc32a682af)) (WD 28 (jI 398730 0x8020d41a00f2fd4400096) (jI 4461326 0x89de2830f209de2830d89a326e0fa00a2439bc952c2c90b20aa54c9ec0b4e045fb40aa54c9ec04f53bf1f7aaf3f9ecf5371b72ebb8111686161aa8762d38117ec157)))) (WD 29 (nI 0xc1683ac12) (jI 4203534 0x219d9a7892cf9d2e945ea079b2b4f118d5cd6b90c6ae6b5d3d9ea6e36e261617113f67a9b8d9ad8562c35e2f9fefe5dce7b34f125e6c8d03783118d5cd6b82af))) (WD 29 (nI 0xc1683ac12) (WD 30 (jI 4604942 0x585d9a7892fc47669e24bcdce974a2fd4079b2b4fc60b532407c831ab9ad7d1f67abce06df67abce04c736ee2ae5e1f8130b0b8888ff7f2ee7d991a06f0798635735af82af) (WD 14 (jI 4465933 0x409d9a7892f087669e24b19ce974a2f28079b2b4f0a0b5324071031ab9ad7a656df194f787f3d9ea6e3610ff7f2ee6b191a06f0630635735aedfb3d5e703c) (WD 31 (jI 4334478 0x184ef14187e09de2830f33464dc1f8537e9b73c81448737e2778a0c3f74efc7dea9537e9b73dd3bf1f7aa499e92e3d3c1f2340de0f10567462c82a95327bc0ef) (WD 32 (jI 4330765 0x93bc5061e109de2830c64d19370780419a55912005121cde12778a0c3ef0e7a8437bbffd3bf1f7aa13d9ea6e346154a993dac9518f105888334ab23c) (WD 27 (jI 4461838 0x89de2830f082778a0c3189a326e0f013814f11f2002890e6f089de2830f7a9df8fbd51cbaee04450cbaee044578ff0552a64f633d9ea6e367317271927127029e23fc) (jI 4067982 0x4ef1418784ef14186cd1937078a6fd36e68144873793bc5061e00fc5c9c64954dfa6dcd34684a6d717271924f0f5b2ccf7f154a993dac8d0378206f))))))))) (jI 4334224 0x41d9a7892f07669e24b5ce974a2f20b5324074079b2b4f47fbf97731d9a7892f07fbf97731ecf5371b0c8d037832d4235b8b4261617115ecf5371b4b6158b0d3d5bb34f125e057))
  ⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,q3⟩⟩,⟨⟨q4,q5⟩,⟨q6,q7⟩⟩⟩,⟨⟨⟨q9,q10⟩,⟨q12,q20⟩⟩,⟨⟨q22,q23⟩,⟨q25,q26⟩⟩⟩⟩,⟨⟨⟨⟨q27,q31⟩,⟨q37,q39⟩⟩,⟨⟨q41,extra42⟩,⟨extra43,extra45⟩⟩⟩,⟨⟨⟨extra46,extra47⟩,⟨extra48,extra49⟩⟩,⟨⟨extra50,uiW⟩,⟨ukR,⟨uey,extra54⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDyN {i b v k r e w g a z u n D remU remA remT height c y:ℤ}
 (q0:0 <= i)
 (q1:0 <= i-b)
 (q2:0 <= b)
 (q3:0 <= v)
 (q4:0 <= 1-i-v)
 (q5:0 <= e)
 (q6:0 <= 1-e)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q11:0 <= z)
 (q12:u <= z+k-r+w/\z+k-r+w <= u)
 (q13:0 <= D+remU)
 (q14:0 <= remU)
 (q15:0 <= 1-remU)
 (q19:0 <= remA)
 (q20:0 <= 1-remA)
 (q21:0 <= remT)
 (q22:0 <= 1-remT)
 (q23:0 <= g-16)
 (q24:z <= 0/\0 <= z)
 (q25:0 <= -v\/0 <= e-1)
 (q26:w <= 2*g+a-r/\2*g+a-r <= w)
 (q27:0 <= 2*r+i-4*v-w)
 (q28:0 <= 4*g+4*r-2*e+5*i+2-5*w)
 (q29:0 <= -v\/0 <= a-1)
 (q30:0 <= -v\/0 <= 1-a)
 (q31:0 <= height-16)
 (q32:0 <= -g\/0 <= g-height)
 (q33:0 <= height-g\/0 <= g-2*height)
 (q35:0 <= height-g\/0 <= g-3*height\/0 <= c-g)
 (q36:0 <= c)
 (q37:0 <= c-g+height)
 (q38:0 <= y+remT)
 (q39:0 <= height-g-1\/0 <= g-height-1\/0 <= height+1-e-u\/0 <= 2*y+2*e+2*u-3*height)
 (q40:0 <= -1-(5831375680*i-5620137451*v+2617931920*k+1993901250*r-700403130*e-1517298430*w-1272229840*g+357210430*a-357210430*(remA)+1293498120*D+331108450*c+1324433800*y))
 (extra41:0 <= (-2)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(0))
 (extra42:0 <= (0)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(4))
 (extra43:0 <= (-4)-(3*u-3*remU-4*g)\/0 <= (3*u-3*remU-4*g)-(-2))
 (extra44:0 <= (-4)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(0))
 (extra45:0 <= (0)-(i)\/0 <= (i)-(1))
 (extra46:0 <= (-4)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(-2))
 (extra47:0 <= (0)-(e)\/0 <= (e)-(1))
 (extra48:0 <= (-8)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(-4))
 (extra49:0 <= (-2)-(a-remA)\/0 <= (a-remA)-(0))
 (extra50:0 <= (-1)-(y)\/0 <= (y)-(0))
 (uiW:0 <= (0)-(a-remA)\/0 <= (a-remA)-(2))
 (ukR:0 <= (-6)-(3*u-3*remU-4*g)\/0 <= (3*u-3*remU-4*g)-(-4))
 (uey:0 <= (-1)-(D)\/0 <= (D)-(0))
 (extra54:0 <= (0)-(a)\/0 <= (a)-(1))
 (extra55:0 <= (0)-(r-k)\/0 <= (r-k)-(1))
 (extra56:0 <= (0)-(remT)\/0 <= (remT)-(1))
 (extra57:0 <= (-2)-(3*u-3*remU-4*g)\/0 <= (3*u-3*remU-4*g)-(0))
 (extra58:0 <= (0)-(remU)\/0 <= (remU)-(1))
 (extra59:0 <= (0)-(k-2*height)\/0 <= (k-2*height)-(1))
 (uig:0 <= (0)-(g-3*height)\/0 <= (g-3*height)-(16))
 (extra61:0 <= (-1)-(r-2*height)\/0 <= (r-2*height)-(0))
 (extra62:0 <= (0)-(3*u-3*remU-4*g)\/0 <= (3*u-3*remU-4*g)-(2))
 (extra63:0 <= (0)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(2))
 (extra64:0 <= (-1)-(2*k-w)\/0 <= (2*k-w)-(0))
 (extra65:0 <= (-12)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(-8))
 (extra66:0 <= (-1)-(k-2*height)\/0 <= (k-2*height)-(0))
 (extra67:0 <= (2)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(4))
 (extra68:0 <= (0)-(3*w-4*g)\/0 <= (3*w-4*g)-(1))
 (extra69:0 <= (0)-(v)\/0 <= (v)-(1))
 (uj4:0 <= (0)-(2*k-w)\/0 <= (2*k-w)-(1))
 (uju:0 <= (0)-(3*k-2*g)\/0 <= (3*k-2*g)-(1))
 (extra72:0 <= (-1)-(r-k)\/0 <= (r-k)-(0))
 (extra73:0 <= (-1)-(3*k-2*g)\/0 <= (3*k-2*g)-(0))
 (extra74:0 <= (4)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(6))
 (extra75:0 <= (0)-(D+u-g)\/0 <= (D+u-g)-(1))
 (extra76:0 <= (-1)-(D+u-g)\/0 <= (D+u-g)-(0))
 (extra77:0 <= (16)-(g)\/0 <= (g)-(32))
 (extra78:0 <= (0)-(D)\/0 <= (D)-(1))
 (extra79:0 <= (-2)-(D+u-g)\/0 <= (D+u-g)-(-1))
 (extra80:0 <= (-3)-(2*k-w)\/0 <= (2*k-w)-(-2))
 (extra81:0 <= (14)-(u-z-remU)\/0 <= (u-z-remU)-(16))
 (extra82:0 <= (6)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(8))
 (extra83:0 <= (12)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(16))
 (extra84:0 <= (12)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(14))
 (extra85:0 <= (32)-(g)\/0 <= (g)-(48))
 (extra87:0 <= (30)-(u-z-remU)\/0 <= (u-z-remU)-(32))
 (extra88:0 <= (10)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(12))
 (extra89:0 <= (8)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(10))
 (extra90:0 <= (-1)-(3*w-4*g)\/0 <= (3*w-4*g)-(0))
 (extra91:0 <= (0)-(3*r-2*g)\/0 <= (3*r-2*g)-(1))
 (extra92:0 <= (4)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(8)):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D remU remA remT height c y)
  jNr
  (WD 33 (WD 27 JA (nG 0x836842)) (WD 33 (WD 28 (nG 0x838842) (WD 29 JB (WD 29 (WD 35 (WD 36 (WD 37 (WD 38 (WD 39 (nBI 0x221714946048616c49dafc08aa046f) (WD 40 (nAq 0x462b28a85114144d11a451d9fc1904cf) (WD 41 (nCv 0x341c0cbb3faac08df) (WD 42 (nAq 0x462b28a85114144d11a451d7f96c046f) (WD 43 (jI 4596370 0x223b34f125e03b34f125809cc43f2d82d1d9a7892f0079887e5b05a39d2e945e8e74ba51783b34f125f073a5d28bc87978be42873a5d28b9d6ca44f47a5c09de2830f137e5000ec2913d1e9726b13f4d6404e04ef14186077) (WD 44 (WD 48 (nBY 0x104ea0fb4d7c01d9a7892e571b7e954c4ea0fb4d7d473a5d28bc473a5d28bc0ea0fb4d7d5f67abce04e9fae36fd2a998e74ba517803fdfcbb9809c0a788f83cabb77c182095d98df87ffb0ab80c813bc506181df) (nAq 0x2315945468289a2348a3a3f4409f92c046f)) (nIE 0x421d9a7892dc0ee6ae73973a5d28bc5ce974a2f37507da6bc8896d4cc117507da6bceafbb34f125e03fdfcbb98b6193da8e06ce965c985d00815db213bc506181df))))))) (WD 49 (WD 50 (nAU 0x21d1893abfc1b20408df) (nK 0x1c0cc32706909484c)) (WD 40 (WD 44 (jI 533643 0x4985221c46074e8fc48684026f) (WD 47 (WD 46 (nAq 0x44eb29291114174d11a451d3f95c050f) (nOV 0x45003f8235983a747c300a8147)) (jI 4334862 0x10a3b34f125c4353e2f2f01780add56c1fefe5dcda9de2830f86a568116f09f4f7a4b65e42b83bf4352b408b7ba1fb45229efe373a5d28bcaecd3c497f42778a0c3075f))) (WD 45 (WD 39 (jI 533131 0x4a005e508d721d0e2027882408f) (WD 41 (nKk 0x1043b34f125e007669e24b8412bb31bf801fefe5dcc4d0d2a51fe44aced9fcf003fdfcbb98873a5d28bc439d2e945e06869528ff6c5df74d3e9d1f16f2b2acfbc36bb0ebec8459b8c5fe431df3bfdf5013bc506181df) (nSb 0x1047669e24bc01d9a7892e4c43f2d82c47669e24bccc43f2d82c473a5d28bc473a5d28bc07669e24bc839d2e945c90f2f17c84439d2e945cea79489e8f4b9a6fca001d81489e8f4b84d627e9ac804ef14187c013bc506181df))) (jI 5006353 0xec694045adefc44a022d6f780ff1435e699fa20abc89ff2417b1e36db7f2f63c6db6f19249d106fe6908f472efdd2493a20df8c9d53760ff74924e8837eea7dcaf5f583fe8c55b23d3f118ab647a7e631f5ce700ec18ab647a783af))))) (WD 49 (WD 41 (jI 4728080 0x830ecd3c497840ecd3c4971412bb31bf80c0dab231681d41f69af8c0ff7f2ee670e74ba51794d0d2a51fe9c5df74d3eba3f8ea0fb4d7def0c54f0cb38268c9b83c209a326e0f0952b408b7d602778a0c3075f) (WD 51 (WD 24 (WD 40 (nAU 0x244c850675bfa21c091f) (WD 38 (nOG 0x20c7669e24bc20ecd3c497b5c6dfa553183fdfcbb99c73a5d28bc043d41a3e6221ea0d1f3083fdfcbb9be095d98dfdcefd71b7e954df2c81c73661225c5faa318a7895a0584268c9b83de04ef1418697d9eaf381061f) (WD 47 (nBl 0xac76fd6600127) (WD 52 (nOG 0x20c7669e24bc20ecd3c497307fbf977310cf709d3fa01fefe5dcd033dc274ff482576637f72ff37888c3af089416cb478d51c80377c639d2e945eb41cee2bd309282d968f8c2778a0c3e204ef1418697d9eaf381061f) (nK 0x1c22c342121095852))))) (nBm 0x4446414ebff990115b0)) (WD 40 (nAU 0x21c4991275bfa21c091f) (WD 24 (WD 53 (nNc 0x438f0053d) (WD 54 (nOG 0x20c7669e24bc20ecd3c497307fbf977310cf709d3f9151c80377c60ff7f2ee671ce974a2f00cf709d3fd2095d98dfdc9fcd751da1ec2a8e401bbe309a326e0f9a0e7715e984237eca1fce248fb031f77d9eaf381061f) (nBo 0x405633da6e3c058cf69b8e45fcfb196c41a9f1797c6a39006efc45fcfb196cd5af177a3c01a9f1797c951c80377d151c80377c626c0c037ce4f83b34f12590e74ba517ce2b6541bd81b628bf0f98d58c4007d938a05182818f))) (nBm 0x41c2464ecbf990115b0))))) (WD 38 (WD 55 (nFE 0xd0380cb97fd73ba) (WD 54 (nAd 0x424753f804f000123) (nDZ 0x20cecd3c497843b34f125c44fa5f58c80815ca0a3a1d41f69af8c3fdfcbb99ce74ba51794c13c6c5d85410714109e55beacb68541071410b97f82778a0c3495bdd7ce3a89a326e0f089a326e0f1846b3d29b08df))) (WD 43 JC (WD 40 (nBY 0x1047669e24bc01d9a7892e125e5118f48ea0fb4d7dc73a5d28bc0ea0fb4d7c84bd2d7c541fc242d91cbd064e873404bd2d7c54e8792f4b5f15a83fdfcbb990da1239c9884ef14187804d193707b813bc506181df) (WD 52 (nBo 0x405633da6e3c058cf69b8e45fcfb196c4d234acffc49108f9e3c45fcfb196cd5af177a3c0d234acffca095d98dfc06bff96fcca42062cde42095d98dfce6fab5e2ef47944d81806fc0c1614d2f888c231dffc03b34f12581df) (jI 656267 0x26e25ceae0e39de89c02f98040c11f))))))) (WD 56 (WD 40 (nKj 0x861d9a7892f103b34f125811f412bb31bf8097a5af8ad07507da6bea1ce974a2f103fdfcbb99873a5d28bcc39d2e945e23a83ed35f316f2b2acf9c36bb0ebed7177dd34faed7c82576637ee13814f11fd013bc506183af) (WD 20 (WD 51 (WD 45 (WD 53 (WD 39 JD (jI 4735889 0x1627669e24bf01d9a7892f011cfb3d5e7021e8327439a5d41f69afe9c04f018921e8327439a5c04f018924e74ba517e1d41f69afe75b890ace84b6b50a550ff621c4074df462efba69f51c8c1d96b702778a0c3c0ef)) (WD 54 (nOI 0x818ecd3c497820ecd3c496988a6c443c96229b110f21a59038e6c8639d2e945e0084e424bc842139092f28c12bb31bfb93fcbe785c9dc14b2071cd90c3d9ea6e34b09518f105243c5847a0c709de2830f7df67abce068) (nSa 0x409d9a7892f007669e24b390e399c5f087fbf97730ba83ed35f12007af313007fbf97730a007af31309ce974a2f03a83ed35f4ade56559f393f04ef141862021427096a1d01cb93e32916c52d6ffb3d5e7034))) (nDZ 0x20cecd3c497843b34f125bcd08bd6bf892f4b5f1591d41f69af94e74ba5178d2f4b5f1584e74ba5178ce74ba51785d41f69af9de917677dbb1fade56559f893814f11f08d08bd6bf582778a0c38fd9eaf381051f)) (WD 45 (WD 53 (jI 5141650 0x2984cf394c04fc033ce53013dc65ef458b2408064d40b34037e3d242bc623ff84c1fc88a640847fc037e3d242bccca623074fc223ff84c1fc85b70de96fd05b70de96fce67a828b8aebf8886ec204dfd0a78df8d4998e668e2ddfb1cee693f3781df) (WD 43 (jI 5010577 0x29859e729809f80cf394c04f71851a106320dbd5b2a23413c2963e7b8dfed14be5734f0a58f9ee219e729809c594c460e9f85fed14be579e0aee753de72bc33ce5301388eb4eb3f07733186fd88e4492da6a6ccc8a2632adf824f) (WD 54 (jI 4736400 0x40258cf69b8f0058cf69b8ce229b110f3191d24b7b9ca684299b37095af177a3c047492dee74b67fb756ece3fc0baed286e11f0d8ed4180d0853366e90bf9f632d882c6054b2630ecd3c497bef1b81b50b4) (jI 4605072 0x585d9a7892fc07669e24bdc801692b941f67abce0414ff40ad3c7a83ed35fcd4ff40ad3cdce974a2fc3a83ed35fe7ae8ac8ffce4f84ef14187913464dc1fa9a068e6bfa137f97965993bc5061f824f)))) (jI 4600975 0x284ecd3c497c03b34f125dc7f090b6440684299b349d41f69afdce74ba517c1d41f69afe52f4b5f15ce6789a326e0fa87fbf9773a047ffb9fd989de2830fb02778a0c3c497d625e5814f))) (WD 24 (WD 51 (WD 45 (WD 53 (WD 39 JD (nGT 0x584ecd3c497e01d9a7892f83ecf579c083d064e87345d41f69afe473a5d28bf07a0c9d0e689ce974a2fc4e74ba517e0ea0fb4d7f3b9ed429543fd443880e9be862efba69f489c0a788fec09de2830f83640d71c4814f)) (WD 54 (nOG 0x20c7669e24bc20ecd3c4973114d88879588a6c443c8d2c81c7364639d2e945e0109c849791084e424bcc6095d98dfdc9fcbe785c9dc29640e39b230f67a9b8d584a8c7882a43c5847a0ce13bc5061f77d9eaf381061f) (jI 4465810 0x827669e24bc03b34f125b883729fb710ff7f2ee627669e24bcc3fdfcbb989ce974a2f139d2e945e07669e24bc873a5d28ba0e74ba51715bcacab3e727c13bc5061e906e53f6f313bc5061f70f2f17c84ca3b8d119814f))) (nDZ 0x20cecd3c497843b34f125bcd08bd6bf892f4b5f1591d41f69af94e74ba5178d2f4b5f1584e74ba5178ce74ba51785d41f69af9de917677dbb1fade56559f893814f11f08d08bd6bf582778a0c34fd9eaf381061f)) (nIG 0x209d9a7892f00ecd3c496e438e6717c43fdfcbb98ba83ed35f30ff7f2ee6673a5d28bc1d41f69afcade56559f399e268c9b83e874072e4f989de2830f604ef141869f67abce04d003d7989814f)) (WD 45 (WD 39 (nEH 0x28f677bfc1d2b30) (jI 5141393 0xa62679ca6027e033ce53013c03f06c81ae38906dead9511a1238a0bebbcb3336f8f3fa32988c1d3f091c505f5de4ca623074fc994c460e9f86666df1e7f3b9ceba639a8fe135f5e0ee988b3affc7bf4444494beff81144c655bc0ef)) (jI 5137681 0x3b0c94045adefc212808b5bdef18bbee9a7d093a0cb60c480bd8f1b6dbc89249d106fe52423d1cbbf197b1e36db784908f472efc64847a3977e14924e8837f3c59d7fe3dfbb1f9caf5f583fc461868b59fc23ffd855c06b03156c8f4f075f))))) (jI 4605328 0xb05d9a7892fc03b34f125e72d055f12903ecf579c0804bf97afec3d41f69afe31fefe5dcf1b9d2e945f83a83ed35fc219e30e3a615afe18bdb2d552072559c7f93464dc1fcc9de2830fcc13bc5061fd))) (WD 38 (WD 57 (WD 37 (WD 41 (WD 39 (jI 525068 0x4010eb152982401fd92723d00ffe70c4257) (WD 42 (nCW 0x117528067a8894a89a4a391f00779144297) (WD 43 (nDa 0x211d9a7892f00ecd3c4960279887e5b0591d9a7892f6621f96c16473a5d28bc8e74ba51781d9a7892f41ce974a2e537e5000ec21e5e2f9090e74ba5173adca44f47a5c04ef14187a9ac4fd35965227a3d2f409de2830c0ef) (WD 44 (WD 48 (nFG 0x4367b6b85c601d9a7892c04f5c6dfa55327507da6bf659038e6cc8e74ba51783a83ed35fafb3d5e70274fae36fd2a9b9640e39b300ff7f2ee60efcf2592d7ffb0ab80928727a52b282576637f409de2830c0ef) (nAq 0x22749594c8a88d228e47e008fa3a8a904cf)) (nIE 0x421d9a7892dc0ee6ae73973a5d28bc5ce974a2f37507da6bc5b0c9ed470225b533045d41f69af3abeecd3c49780ff7f2ee677402057699b3a59726a13bc506181df))))) (WD 42 (WD 58 (WD 59 (jI 4604690 0x41ac67b4dc791633da6e3025dc6f10ea0daa918266fcadf26e86f62fe7d8cb6d5af177a3dab5e2ef478552304cdf91360601be6095d98dfc8d7ff2df9d90818b379304aecc6fee378e3080ccfb15b93bb3f06fc1d9a7892c1d7) (WD 39 JE (nGR 0x40ac67b4dc781633da6e3013c5fcfb196c8353e2f2f95227a3d2f22fe7d8cb655af177a3cab5e2ef47806a7c5e5f4a8e401bbe89c5028c14aa39006ef9c6e046fd943e047b758252759b0c43a3e566d8a2fc3f41d9a7892c0ef))) (nDd 0x42158a250c0e1cbfc829d10a9f)) (WD 24 (WD 43 (jI 4465554 0x109d9a7892f01d9a7892c04f621f96c164ecd3c497b621f96c164e74ba517939d2e945e0ecd3c497a1ce974a2f073a5d28b9adf26e86e753a913d1e9702778a0c3c4df94003baa44f47a5e82778a0c390f2f17c840c7) (WD 60 (nGR 0x40ac67b4dc781633da6e3013c5fcfb196c9a46959ff924423e78f22fe7d8cb655af177a3cab5e2ef478348d2b3ff504aecc6fee42062cde4412bb31bf9c5f1360601be04788c231dff86eb04a4eba8c231dfff58cc5a362c0ef) (WD 48 (jI 4600978 0x284ecd3c497c03b34f125e5974b974f44ecd3c497d4e74ba517c4e74ba517c0ecd3c497c864d896425064d8964246e4316ef84e1f83b34f125db2e972e9ea07fbf9773809de2830f84fd2e78ceaa9b1b46c8d4b326416d818f) (WD 54 (nKB 0x91321459c9fe2a5574c099f) (nDb 0x101ac67b4dc78458cf69b8e4e378875068adf26e86f18bf9f632d8d5af177a3c6ad78bbd1e0552304cdf12a918266f8e095d98dfc235ffcb7e6590818b3790c12bb31bfb91f8adc9dd9f941d9a7892d71360601bf31c610199f099f))))) (WD 45 (WD 39 (jI 525836 0x410a6284a190302d824e47f48e0116e30) (nDa 0x211d9a7892f00ecd3c4960279887e5b0591d9a7892f6621f96c16473a5d28bc8e74ba51781d9a7892f41ce974a2e90f2f17c84873a5d28b9d4e5227a3d2e82778a0c3c26fca001d99ac4fd35965227a3d2f409de2830c0ef)) (nDb 0x101ac67b4dc78458cf69b8e4e378875068adf26e86f2b8de21d41855af177a3c6ad78bbd1e0552304cdf12a918266f8e095d98dfc235ffcb7e6590818b3790c12bb31bfb91f8adc9dd9fde26c0c037da38c20333f107669e24b075f))))) (WD 39 (WD 49 (nAU 0x21c4991273bf1f54099f) (nKt 0x82b488c287708723d3c662082025f)) (WD 43 (nDa 0x211d9a7892f00ecd3c496027980322bc591ce974a2f23b34f125e4c01915e2d8e74ba51781ce974a2f41d9a7892e5a764bafac2134df09090ecd3c4973adca0293005dcc2cb7b6c909a326e0f251009d42f409de2830c0ef) (WD 47 (nP 0x384484ce05705b0bc84a) (nIE 0x417669e24bc07669e24b703b9ab9cd5d9a7892f97507da6bc5b0c9ed470225b533045d41f69af3a5ee74ba51798ff7f2ee677402057699b3a59726a13bc506181df))))) (WD 60 (WD 59 (WD 61 (WD 43 JC (nIJ 0x806b19ed371e08b19ed371a4ad78bbd1e19d118f8758925e5118f63ab5e2ef4786ad78bbd1e01d118f87588ad78bbd1e0c12bb31bf8f2103166f20c12bb31bfb89fc0ee534d1c11affe5bf3044d842968df17f3ec65b6c659a3290fa)) (jI 4604688 0x8358cf69b8f22c67b4dc604b8e4c9f6d1808eb19ed371ec5fcfb196dab5e2ef47b56bc5de8fa691a567fe6095d98dfd9d118f875b90818b379304aecc6fee27918463bff9552304cdf07bd00a28562c1d7)) (WD 43 (nBo 0x405633da6e3c058cf69b8e4f0d8ab7ac5633da6e3ccf0d8ab7ac55af177a3c55af177a3c1633da6e3ca095d98dfc64bca231ec642062cde42095d98dfce2fd6f93743780ecd3c4978af1edc52fe92211f3c7ebdaec93f581df) (WD 48 (nBo 0x405633da6e3c058cf69b8e4f0d8ab7ac5633da6e3d55af177a3c55af177a3c1633da6e3ca095d98dfc64bca231ec642062cde42095d98dfce2fd6f93743780ecd3c4978af1edc52fc1e1b156f5a0bf9f632debdaec93f581df) (jI 4605200 0x406b19ed371e11633da6e390e4c9f6d1a1633da6e3cead78bbd1e356bc5de8f3c12bb31bf8ce88c7c3ac72103166f2182576637f717f552304cdf2918463bffc47264fb68d22fe7d8cb7b4028a158b075f)))) (WD 20 (WD 42 (WD 61 (WD 54 (nOI 0x818ecd3c497820ecd3c49690e74ba517867da70384622e36fd2a9860ff7f2ee618e74ba5178639d2e945e01f69c0e118849cadc3467c12bb31bfb85fc3ee50625c179576ef832d39b5aa64d714f12b40badf67abce068) (nDb 0x101ac67b4dc78458cf69b8e4ad78bbd1e34323164e724df94003b8c5fcfb196c6ad78bbd1e356bc5de8f021918b27391bac1293ac2f2aeddf0676c81ae3890bcabb77c18c6bff96fcdc2fc1ae52926da0ecd3c49771661076f70a9f)) (jI 4330128 0x4a778a0c3e09de2830e0271159face401e9de2830fa2a95327ba9a326e0fa9a326e0fc07e13cde8922c505eabce663acc922c505eb00a285629c2cb598aa1502778a0c304f9551ee966053)) (WD 45 (WD 44 (WD 49 (nOG 0x20c7669e24bc20ecd3c497307fbf977310cf709d3f90de2230ebc60ff7f2ee631ce974a2f18e74ba5178067b84e9fd4f2aeddf06982576637f71bf2505b2d1f7aa39006efd42292c4dfe204ef1418717d9eaf381051f) (nNa 0x2a863923a1e3c704202af)) (WD 43 (jI 4601234 0x1413b34f125f007669e24ba5974b974f427669e24be365d2e5d3d09ce974a2f84e74ba517c07669e24be21936259090cfd2e78ce8864d89642437218b77c270fe0ecd3c4962536368d916aaed7972a804ef14187eb2cc9905b74) (WD 62 (jI 4334990 0x2087669e24b8b9d2e945e173a5d28bc6ea0fb4d785ce974a2f13a83ed35e1aa46099bce0fc18d5cd6b21db621306c7669e24bc03fdfcbb9b42778a0c34112da99834) (jI 4605201 0x81458cf69b8ecaa46099be4552304cdf3ab5e2ef478d5af177a3c0aa46099be682576637f1ab5e2ef478e42062cde4304aecc6fee1fe4bd2d7c5691030302ebcac67b4dc7845fcfb196d238c20333f107669e24b075f)))) (nOC 0x1a778a0c3c89de2830c097405deb54b367a996cc856bdaf4d405deb5494d193707b4d1937078367a996ce645374e5b0cbb4bb2b425155ac9645374e5b2e995c8db87e13bc506103bd56a2124a03789146ee74267))) (WD 24 (jI 4330384 0x8a778a0c3e04ef14187013c4567eb3969de2830f9154a993dca68c9b83e53464dc1f407e13cde84916282f6248b1417a601450ac5387c2778a0c345acc550a820e5547ba59b5e7331d640a7) (WD 42 (nDb 0x161bb34f125f847669e24be40e4848a6a3112da9983243cbc5f218c7fbf9773c6e74ba517e373a5d28bf00896d4cc199f67abce052fb3d5e702390818b37971bf3350fdbd1e82dcf1995e42778a0c3d24e281460a76c81ae389051f) (WD 63 (nBo 0x405633da6e3c058cf69b8e45fcfb196c41a9f1797c5489e8f4bc45fcfb196c55af177a3c55af177a3c01a9f1797c951c80377d151c80377c626c0c037ce07938a05182a9b628bf0ff011bf650fe03b34f125c375825275814f) (nKh 0x81bb34f125e08ecd3c496931c15ced61a76106a3e26295f7c9e18ff7f2ee61b9d2e945e1b9d2e945e0276106a3e34e347087e4e845eb5fe09a117ad7ee0ff7b28c75f711a40af17d109de2830c983729fb7c7102318b0e8))))))) (WD 51 (WD 52 (jI 4740242 0x170bb34f125fc07669e24bf01b15ddab9013f1b9583884f41a09acc7fbf9773e6e74ba517f009e834135885ff16425c1c04f018928e02780c491ab9768e339cbfe02780c49812159d096f09de2830fe478b08f41f509de2830f81df) (WD 37 (WD 20 (WD 45 (WD 47 (WD 64 (WD 48 (jI 524938 0x856ea25393900fe004e812808f) (WD 57 (WD 46 (nKh 0x81bb34f125e08ecd3c4969848e16bce58ff7f2ee61f833e948e1b9d2e945e0032c0edce1032c0edce1d6e4eecfe3e0565ccfa0d6e4eecfee0ff3595f456df16d3b862c329960001cf2778a0c3c53c5847a0cb09de2830fa) (WD 60 (nDb 0x101ac67b4dc78458cf69b8e41a86330a240f562555138bf9f632d8e80d6893346ad78bbd1e10f56255512c12bb31bf9e42062cde4304aecc6fee2fec8f2544637253705ead98ecd3c4978461f705da465a846b716b4a620f917075f) (WD 41 (nIK 0x2032c67b4dc7842c67b4dc723e6b186fa8cc079e40a280bf9f632d8e1f91734e232b5e2ef4780c079e40a26412bb31bf9d2103166f21412bb31bfb8bf82c67b4dc4a1d1fd9d8b8a532875145adf262eb47287669e24bc23daec93f5095f) (jI 525195 0x20ab86a14e4f2021d40887d5011f)))) (jI 525195 0x20aae106129c9e59005f8c80812f))) (jI 4736401 0x1009633da6e3c01633da6e3485fcfb196c206a7c5e5f10722299eec017f3ec65b0b15b2a0dec256bc5de8f001a9f1797d3870632a7f37ff2a39006efe44e3ab578601272b70d1846d8a2fc3e503b34f125a2f1b81b50b4)) (nBo 0x405633da6e3c058cf69b8e45fcfb196c41a9f1797c8722299eec05fcfb196c5bac1293ac81a9f1797c951c80377d151c80377c626c0c037ce87ab5e2ef47c138ead5e181272b70d189b628bf0fa83b34f125c138a05182814f)) (nEK 0x20cecd3c497843b34f125c8c70573b5b8c70573b58671a3843f8ce74ba517809d841a8f889d841a8f8d38d1c21f856a11adc594f6518ebe8538d1c21f8c6845eb5fba5fa0dca7edf689de2830f0906e53f6f782778a0c3075f)) (WD 24 (WD 45 (jI 4465554 0x109d9a7892f01d9a7892c04f621f96c164ecd3c497b621f96c164e74ba517939d2e945e0ecd3c497a1ce974a2f073a5d28b9adf26e86e74ba913d1e97c2778a0c3d2913d1e97a09de2830e43cbc5f21737e5000ec0a7) (nEK 0x20cecd3c497843b34f125c8c70573b5b8c70573b58671a3843f8ce74ba517809d841a8f889d841a8f8d38d1c21f856a11adc594f6518ebe8538d1c21f8c6845eb5fba5fa0dca7edf689de2830f0906e53f6f782778a0c3075f)) (WD 65 (WD 45 (nOJ 0x20158cf69b8f00b19ed371a4f0d8ab7ac2b19ed371e33c362adeb0ab5e2ef47855af177a3c0b19ed371e282576637f1c840c59bc82095d98dfce07ce7ede8b3e648847cf1e61d9a7892f12f1edc52f941d9a7892d125e5118f74) (jI 4605329 0x100ac67b4dc78058cf69b8d639327db46592f288c7b0ab5e2ef47807264fb68c504aecc6fe390818b3790412bb31bf9c0f92f4b5f15cc5fcfb196cc3b34f125e014120e4a309b0cce08b941d9a7892d0350c661474)) (WD 36 (WD 57 (WD 46 (nO 0x482110485ae27f0795456b0) (WD 50 (nNc 0x4186247d4) (nK 0x1c0c426212b0c9c1a))) (jI 4740498 0xb82ecd3c497f00ecd3c497d027140a30500ff7f2ee7c22bccc130318ff7f2ee7c3a852a87fb0b9d2e945fc02bccc13031350a550ff48d429543fd0dbcacab3fce37d015eaf34f22778a0c3f8080af579a6709de2830fa02ff8b212f4)) (jI 4604817 0x162ecd3c497e07669e24bc0470896d4cc1014130a89b47fbf9773cf507da6bf973a5d28bf6ea0fb4d7e027a0d04d5ba83ed35f9a1af34cfd3b5c9de2830fc13bc5061f8390ae0efda13bc5061f05799826040c7))))) (WD 36 (WD 66 (jI 4736273 0xb0cecd3c497e10ecd3c497c4fb3d5e702909f8dcac18c3fdfcbb9e37013c06248ce74ba517e00504c2a268814130a89a10ff7f2ee7bf177dd34fadefef4193a1cde890ace84b7220d2b851328d6c97cb8d609de2830f075f) (WD 57 (WD 45 (WD 48 (nKk 0x1043b34f125e007669e24b8412bb31bf832b6f8ca7c6569278856607fbf977330e74ba51784ad24f10adb177dd34fa703de18a9e197af0c54f0cb3616ff4d95c82778a0c3c0b3c9d7ca620f1611e835013bc506181df) (WD 49 (WD 41 (nBW 0x1422429cffc58383360a5f) (nK 0x1c22c292121095868)) (jI 4727697 0x421d9a7892f007669e24b011d04aecc6fe195b7c653e6569278856d95b7c653ec39d2e945e2569278857b177dd34fa73bbc3153c32d3c3153c32db0b7fa6caf02778a0c3c16793af94c83c5847a0e809de2830c0ef))) (WD 60 (nDb 0x101ac67b4dc78458cf69b8e41a86330a240f5625551486a18cc288680d6893346ad78bbd1e10f56255512c12bb31bf9e42062cde4304aecc6fee2fec8f2544631187dc17695929b82f56b47669e24bca5a846b716b4a620f917075f) (jI 5006610 0x3b0d2808b5bdf844a022d6f7bc4840c59bc89a01f4d933a2877e3edf395a01f4d93384119c43f118d211e8e5df804ff33eb45884ff33eb458d3a0cb60c4a53a0cb60c4b8bf84a022d6f728e24675ea3bbdfee1877778b50186f3308ea4e5b6b7091f))) (WD 20 (WD 45 (nII 0x1047669e24bc01d9a7892e571b7e954c4ea0fb4d7cd71b7e954cc73a5d28bc0ea0fb4d7d259038e6cd2095d98dfce37a095d98dfdaa39006efb04ef14187804d193707b813bc5061c3ecf579c0814f) (jI 4605201 0x80d633da6e3c22c67b4dc7b0b6338d873d6bc5de8f8d5af177a3c012a05a10e209502d0871ae36fd2a9a571b7e954c6e37887506e37e52ecf0366b1ce974a2f58bf9f632db4673aebd5e20ecd3c4971072424535051f)) (nK 0x1c2242560a30d0848)))) (WD 25 (nGQ 0x104ecd3c497807669e24b721c7338be21fefe5dcc5d41f69af92007af31300ff7f2ee62801ebcc4c4e74ba51783a83ed35f95bcacab3e733c08509c25f148b6296b01d01cb93ea09de2830cfecf579c0819f) (nGT 0x584ecd3c497e01d9a7892f83ecf579c083d064e87345d41f69afe4e02780c4900ff7f2ee78b809e031244e74ba517e0ea0fb4d7f9c5df74d3e9ccf12159d096f1c8c1d96b410e203a6faa09de2830f36a14aa1fe819f))))) (WD 43 JC (WD 62 (WD 20 (jI 4465807 0x413b34f125e01d9a7892e0e74ba51793a83ed35f739d2e945e0ea0fb4d7e72b6f8ca79c1f2a58592174268c9b83dc3fdfcbb9a09de2830f21e2c23d06a09de2830e04fc6e560814f) (WD 63 (nIH 0x1047669e24bc01d9a7892ecea0fb4d7dc73a5d28bc0ea0fb4d7e6095d98dfce07becf579c080f67a9b8dd04d193707b83fdfcbb9a04ef141879112e2fd51a813bc5061c1ce974a2f814f) (nIG 0x209d9a7892f00ecd3c4970de2230ebc03fdfcbb98ba83ed35f30ff7f2ee6673a5d28bc1d41f69af9ad4235b8b5959db3f9e703f041c0d9e809a326e0fa13464dc1f82778a0c3e013bc506181df))) (WD 45 (WD 67 (WD 39 (nOH 0x408ecd3c497801d9a7892d039d2e945e23a83ed35f38e74ba51780ea0fb4d7c47f090b6463f4193a1cd01fc242d919bef952c2c90bbc268c9b83ce0ff7f2ee63591f9f81b004ef14187883c5847a0ca04ef14187d) (jI 4465552 0x109d9a7892f01d9a7892c047642b42676152c2c90b97507da6bed52c2c90bb39d2e945e1d41f69afe956fab2da73f89a326e0fa89717ea8ed041c504302778a0c3d0f1611e83a09de2830c0ef)) (WD 56 (WD 36 (WD 57 (WD 48 (nCx 0x821d9a7892f003b34f125c2095d98dfc195b7c653e23a83ed35f70e74ba51780ea0fb4d7db177dd34fa713ca0838a087409a326e0f2656df194fa01fefe5dcd013bc5061e40f1611e835013bc506181df) (WD 44 (WD 52 (nNa 0x2a963a1e287341284023f) (nGS 0x20c3b34f125e103b34f125c504aecc6fe012f4b5f15907507da6be37862a78658c0ff7f2ee670e74ba517847507da6bedc5df74d3eb93f904aecc6fd2f0c54f0cb096793af94ca2de56559fb9198e734cda02778a0c3075f)) (WD 41 (jI 5137678 0x76284a022d6f7bc62efba69f424e832d831207888af5eef604fd7bea878c908f472efc64847a3977ee3fe30c345acff350c2085b038c141d399ff9c94045adefcba8bfd0967f703156c8f4f075f) (jI 5006225 0x764250116b7bc03f014130a89a0157913fe4c4847a3977e44fd7bea87b4847a3977ed2493a20dfca7ec763a5e17b1e36db79cde302fc264fd09faf7d50f694045adefd41a82def4f8302fc264fc0ff19d4e0ba0c55b23d3c0ef)))) (nGT 0x584ecd3c497e01d9a7892f83ecf579c083d064e87345d41f69afe6f4193a1cd339d2e945f83a83ed35fd1c04f0189258bbee9a7d0c5df74d3e9c7f43880e9bea89a326e0fd5a852a87fac2778a0c3f804ef1418781df)) (jI 4605072 0x585d9a7892fc07669e24bdc801692b941f67abce0414ff40ad3c7a83ed35fcd4ff40ad3cdce974a2fc3a83ed35fe7ae8ac8ffce6793464dc1fa9a068e6bfc13bc5061f8137f97965a84ef1418781df)) (WD 36 (WD 57 (WD 48 (nCx 0x821d9a7892f003b34f125c2095d98dfc195b7c653e23a83ed35f70e74ba51780ea0fb4d7db177dd34fa713ca0838a086a09a326e0f7656df194fa01fefe5dcd013bc5061e40f1611e835013bc506181df) (WD 65 (nKk 0x1043b34f125e007669e24b8412bb31bf8149e4ee8e4565cd2978a652793ba3923c3153c328073a5d28bc165cd2978ad8bbee9a7d383e2820e2821818e204b18d129f508b15813bc5061e40f1611e835013bc506181df) (WD 20 (WD 41 (nOF 0x20cecd3c497843b34f125bcd08bd6bf8b036ac8c5a1d41f69af8c3fdfcbb99ce74ba517b93f93814f11f7b40b5b8ff089a326e0f7e869528ff6dabd6582b489a326e0f682778a0c38fd9eaf381051f) (nK 0x1c2242470630a4870)) (nK 0x1c224247063050870)))) (nGT 0x584ecd3c497e01d9a7892f83ecf579c083d064e87345d41f69afe6f4193a1cd339d2e945f83a83ed35fd1c04f0189258bbee9a7d0c5df74d3e9c7f43880e9be809a326e0fe9a852a87fac2778a0c3f804ef1418781df)) (jI 4605073 0x585d9a7892fc07669e24bdc801692b941f67abce0414ff40ad3c7a83ed35fcd4ff40ad3cdce974a2fc3a83ed35fdfae8ac8ffc3ae8ac8ffce4793464dc1fd1a068e6bfc13bc5061f8137f97965a84ef1418781df)))) (WD 20 (nIK 0x2c33b34f125f843b34f125ef292ec9830888520fe17646ce1020098c209b61ad6521483f85d94e74ba517e16ce10200994104db0d6a92e9e0475484aa2a60fe6e6fe268c9b83f598a0193a2da220965d1b882778a0c3e3d5df5b32f051f) (WD 25 (jI 4604946 0x10358cf69b8f11633da6e301fe51009d42e474dd717a68ad78bbd1e6b19ed371ea74dd717a6aad78bbd1e2ad78bbd1ea58cf69b8f2c76a7f8ee26e9b15d5ee6fc73a5d28bed498a948bc0ff83b34f125be39e9d1b2c9104b2e8d828f) (nI 0x83285ac1c))))))))) (WD 40 (jI 4875281 0xec72808b5bdfd8c55b23d3ea50d79a67e8855e44ff9217b1e36db7c4a022d6f7e64fd7bea879c847a3977e7211e8e5dfaf2bd7d60fe32493a20df8c9a841527ef2493a20dfbb3f31f5ce700c0af92808b5bde218ab647a7838f) (nSZ 0x86ecd3c497d89de2830ee59841dbd80d10da66f0ecd3c49798ff7f2ee66e74ba5179b9d2e945ea742335558ba83ed35ef2159d0968ba83ed35e6fb07f579baff14dfa6dcc0af8ecd3c496213bc5061838f))))) (WD 33 (WD 68 (WD 41 (WD 69 (WD 47 (WD 70 (nGX 0x471009f4e852a2894a89a4a377f4e01af74297) (WD 61 (nGX 0x238804fa74295144a544d251bcfa01fe013f74297) (WD 39 (jI 525326 0x10c32a6a0a4a3024f624de7d4501aff1c04ef) (WD 48 (WD 43 JF (WD 71 (nIF 0x89de2830f104ef1418707b3d4dc6c49c0a788f889de2830f627029e23e8efcf2592c14efc7dea9bcf104aecc6e04e053c47e0adc9dd9fe1ecf5371b013bc5061e60aa54c9eceaa90392a827f) (nGX 0x44087a74295144a544d251baf274601af74297))) (nKy 0x22c53474145468a88d228de7e86013fa3ae852f))))) (nOc 0x227445d4888a2a2348a379fa18053f56e852f)) (WD 61 (WD 27 JA (nOe 0x221d044750888282a20d20a389fe2744fa2eb6)) (WD 72 (WD 39 (WD 27 JA (jI 525325 0x106a43ca9024f624defd01afc1c5ada836f)) (WD 48 (WD 43 JF (WD 71 (nIF 0x89de2830f104ef1418707b3d4dc6c49c0a788f889de2830f627029e23e8efcf2592c14efc7dea9bbf13bc5061e02095d98dc49c0a788fb95b93bb3fc3d9ea6e3680aa54c9eceaa90392a827f) (WD 27 JG (nK0 0x221d1488d4320a8834828dd7f2163144344fa2eb6)))) (WD 27 JA (nOe 0x221d044750c82a20d20a37bfe2744d44fa2eb6)))) (WD 27 JA (nIJ 0x806b19ed371e18b19ed371a0e378875061aa918266f841b278aa0e0ac67b4dc7862fe7d8cb642a918266f891360601be0c12bb31bf8f2103166f20c12bb31bfb73fd5af177a3c715b93bb3fd46bff96fccf552304cdf2d548c1337f6))))) (WD 61 (WD 70 (WD 47 (WD 73 (nGX 0x471009f4e852a28942eb44d251b8fa02fe03d7) (WD 57 (nGX 0x471009f4e852a28942eb44d251bbfa033e0397) (WD 74 (WD 48 (WD 71 (nB9 0x205614dff90288ea4402af029f) (nGX 0x44087a74295144a175a26928dd791a023e03d7)) (jI 668942 0x1131268740a150d02e8d10d2146effa8c6510c1f)) (nKp 0x10c32a6a0a4a307cddfc9d408fa07af)))) (jI 668941 0x88e844ea222140ba34434851bbfea31ba0bdf)) (WD 57 (WD 27 JA (nOc 0x227445d4888a0a2688d228e47e017fd5d036f)) (WD 72 (WD 39 (WD 27 JA (jI 525325 0x106a43ca902430b624e27d015fc5ada836f)) (WD 48 (WD 43 JH (WD 71 (nIF 0x89de2830f104ef1418707b3d4dc6c49c0a788f889de2830f627029e23eaa77e3ef54ddf89de2830f0104aecc6e04e053c47f0adc9dd9fc1ecf5371b40552a64f62efcf2592c6aa90392a827f) (WD 27 JG (nK0 0x221d1488d432028868834828dd7f24e23453a2eb6)))) (WD 27 JA (jI 668941 0x88e844ea320511a21a428e27f1947b4ba06df)))) (WD 27 JA (nIJ 0x806b19ed371e18b19ed371a0e378875061aa918266f841b278aa0e0ac67b4dc7862fe7d8cb642a918266f891360601be0c12bb31bf8235ffcb7e62c840c59bc8304aecc6fedcff56bc5de8f5456e4eecff7552304cdf2d548c1337f6))))) (WD 70 (WD 47 (WD 58 (WD 39 (nCQ 0x1e0071ff12a7) (WD 43 JC (WD 48 (WD 71 (jI 4334736 0x417669e24bc47669e24b812a05a10cdd9a7892f373a5d28bc5ce974a2f37507da6bc8896d4cc117507da6bcdd789de2830f283436b77e09502d08683fdfcbb98c323164e639942b998827f) (jI 668431 0x880ee89a74295342eb44d251baf234e018f442b7)) (WD 45 (WD 73 (nKy 0x22c534741454682e9a2348a371fa9804fe8860f) (WD 71 (nIF 0x89de2830f104ef1418707b3d4dc6c49c0a788f889de2830f13d9ea6e3684e053c47d54efc7dea9baf27029e23e22095d98de4adc9dd9fe89de2830f1384c0093e6efcf2592c6aa90392a827f) (nGX 0x44087a74295342eb44d251baf234e013f44307))) (jI 4068626 0xe778a0c3c64ef1418705d9414df44ef14187957650537c3d2475f2e3e923af9702778a0c3893bc5061c7870632a611252e8572b809b4bc870e0c654dbbfd3bc5061e22b72776607ff10528eb6b6c9e2a8309df))))) (WD 73 (nKp 0x10c32a6a0a4a307cde7d65009f9074f) (WD 64 (WD 48 (WD 71 (nB9 0x205614e07a88b1126402af029f) (jI 525067 0x10043ab50a94c3e6fbc4ab4027c83a7)) (nDe 0x10614a8d40a252f37ffa8d265380c1f)) (WD 75 (nHJ 0x21c1fc166f) (nKp 0x10043d4dc149c60f9baf8cb9a39080f))))) (WD 43 JC (jI 4604945 0x10358cf69b8f31633da6e3021ee378875066aa46099be41b278aa0e2b19ed371f8aa46099be8e37887506304aecc6fe2e045d51a6b2103166f2304aecc6feddfd548c1337cc56e4eecfc14fd5efb15b7b8bf9f632d856f))) (WD 24 (WD 72 (WD 64 (WD 48 (WD 71 (nB9 0x205614e0fa8082a9126437029f) (WD 27 JG (jI 668429 0x45d011f5112851689a4a375e56022fa017e81b7))) (WD 27 JA (nIJ 0x806b19ed371e18b19ed371a0e378875061aa918266f841b278aa0e0ac67b4dc7862fe7d8cb642a918266f8d04aecc6fe3c840c59bc8304aecc6feddff56bc5de8f0c56e4eecfe789b0300df34eef1e0a6cfabdf62b6f2eaf7d8adbf6))) (WD 27 JA (nSY 0x193bc5061e184ef1418680bb2829be189de2830e213bc5061e18552a64f6409de2830e2110528eb67d6e4eecfedcff268c9b83cb30e0c654c5056e4eece735b431cfcf3a48ebe5cb3a48ebe5c5a77e3ef570))) (WD 27 (jI 4334991 0x102ecd3c497847669e24b409502d08637669e24bc23fdfcbb998353e2f2f03a83ed35e47507da6bc3548c13379b7fb9d2e945ea41a1b5bbe70c8c5939b44ef141871112da99838) (nSU 0x73bc5061e193bc5061a0bb2829be1a778a0c3893bc5061e1954a993d909de2830e24414a3ad83870632a63b809b4bc83870632a61b64f1541b6ffe68c9b83d515b93bb39cf27964bcf4ef141872d3bc5061f6))) (WD 27 JA (nIJ 0x806b19ed371e18b19ed371a0e378875061aa918266f841b278aa0e0ac67b4dc7862fe7d8cb642a918266f8d04aecc6fe3c840c59bc8304aecc6feddff56bc5de8f0c56e4eecff53bbc7829b3eaf7d8adbcbabdf62b6f1626c0c037f0)))))) (WD 50 (WD 70 (WD 41 (WD 76 (WD 43 JC (jI 4604946 0x10358cf69b8f31633da6e3021ee378875066aa46099be41b278aa0f357bec56de757bec56de0aa46099be8e37887506304aecc6fef2103166f2304aecc6fedafc56e4eecfed548c1337c13fac67b4dc7e8bf9f632d9b81175469852f)) (WD 43 JI (jI 4068370 0x39de2830f32778a0c3021ebb2829be69de2830f4bb2829be3d2475f2e7d2475f2e09de2830ed870632a6ee026d2f23870632a66d93c5506d9fc56e4eeced3bc5061c13fcef14187ec414a3ad98929742b852f))) (WD 24 (WD 43 JI (WD 48 (WD 71 (jI 4334992 0x817669e24bc23b34f125a04a8168433b9d2e945e173a5d28bc6ea0fb4d791d41f69af0d52304cde6e3e2778a0c3890686d6ef8bb34f125e112a05a10c83fdfcbb9861918b2738112da99838) (nSV 0x69de2830f313bc5061810f4257269199a40af17e9095c9a46303352a6f3819a953781a40af17d9a117ad7e2537e9b735521b2f948c583f23fc48b07e47edcfc1160fc8e26902bc5f04fe9de2830fd57a1bfcf856f)) (jI 4068370 0x39de2830f32778a0c3021ebb2829be69de2830f9d2475f2e7d2475f2e09de2830ed870632a6224a5d0aeae026d2f23870632a66d93c5506dcfd3bc5061cc56e4eecc11fcef141879aeca0a6fc954a993d856f))) (nSU 0x73bc5061e193bc5061a0bb2829be1a778a0c390552a64f61f491d7cb87d2475f2e02778a0c38d870632a608929742b8ae026d2f20e1c18ca986d93c5506dcff4ef141870c56e4eece39de2830fce20a51d6f0))) (WD 20 (WD 43 JF (WD 47 (WD 64 (WD 48 (WD 71 (nCU 0x402a4289c6f7f1014140c8f8016f) (WD 27 JG (nOE 0x837669e24bc23b34f125c98e0ae76b1a76106a3ec73a5d28bc6e74ba517813b08351f231c15ced61adc9dd9fc6204631618f02b2e67d0d6e4eecfedd7e0d08bd6bb44583f23fdbb34f125ed1fefe5dce69d841a8fadb172176b06df))) (WD 27 JA (nOE 0x837669e24bc23b34f125c98e0ae76b1a76106a3e206845eb5d2e74ba5178dce974a2f0276106a3e6adc9dd9fc6204631618f02b2e67d0d6e4eecfee0fe22c1f91fedd9a7892f1b1c15ced691fefe5dce69d841a8fadb172176b06df))) (WD 27 (jI 4466062 0x409d9a7892f087669e24b300ee6ae7349ce974a2f09ce974a2f29b0c9ed4727daf4fb3b377f1b3a5972633a83ed35ed3b34f125e60ff7f2ee6f09de2830e6fb3d5e7034) (jI 4330770 0x64ef141878c2778a0c380bb2829be313bc5061d42eca0a6f849a326e0f193464dc1e013bc5061d41e4f2c97a6b727767f6eff056e4eecce61c18ca9ec9de2830f6910528eb7313bc5061d62778a0c3b69df8fbd5051f))) (WD 27 (jI 4334990 0x205d9a7892f08ecd3c496603b9ab9cdeea0fb4d785b0c9ed4713a83ed35e197a5af8acddfcd9d2cb938bb34f125e273a5d28bc63fdfcbb9bc4ef141873112da99834) (nSU 0x73bc5061e193bc5061a0bb2829be1a778a0c3a29de2830e22eca0a6f83870632a619e4f2c9786e026d2f20e1c18ca986d93c5506ddff15b93bb38e778a0c3c59a326e0f1caa54c9ed34ef141872d3bc5061f6)))) (WD 27 (nOJ 0x20158cf69b8f08b19ed371a05fcfb196c20d4f8bcbe317f3ec65b0a80a4c017854052600bc00d4f8bcbe2547200ddf1138a051828551c80377c36188747ca6e7e0d4f8bcbe136c517e1f8ac67b4dc7d84414a3adcceab0206974) (nSU 0x73bc5061e193bc5061a0bb2829be1a778a0c390552a64f642778a0c38910528eb60e1c18ca98ee026d2f20e1c18ca986d93c5506dcff9a326e0f0c56e4eece39de2830f87a48ebe5cbe923af97375b431cfe8)))) (WD 70 (WD 41 (WD 77 (jI 4199185 0x69de2830f62778a0c3021d095c9a478e366754e60dca7edec552a64f6d3464dc1ed3464dc1e0d20578bf15e86ff3e5a117ad7ec2b0841d6d486cbe525a117ad7ec8b07e47ed979a40af17c4d7) (WD 58 (WD 39 JJ (WD 48 (WD 71 (nIF 0x44ef14187882778a0c383d9ea6e36a0aa54c9ec44d193707889a326e0f027029e23e8a1c9e94ac14efc7dea9b6f27029e23ea6e9b15d5c8adc9dd9f811f13464dc1e270980127e2aa90392a827f) (WD 43 JK (nSV 0x69de2830f313bc5061810f4257269199a40af17d13bc5061ef03352a6f3819a953781a40af17d1095c9a462d08bd6bf7521b2f948b422f5afdbaf822c1f91c4d20578be0d7c552a64f66537e9b73322c1f91f84ef))) (nSV 0x69de2830f313bc5061810f4257269199c6ccea9d12a64098e62a95327b385f2d45b9c2f96a2dc0d20578becd08bd6bf7521b2f948b422f5afdb4f822c1f91f4e366754e0afd5e86ff3fa5c2f19bb322c1f91f84ef))) (WD 71 (jI 1800 0xc06deff8b029c8d2) (WD 73 (nOC 0x1a778a0c3d89de2830c08742572691b34815e2fc4ef14187b154a993db819a9537b819a9537834815e2fc57a1bfcf96845eb5f807ea4365f292d08bd6bf64583f23f6dbcd20578bec1160fc8e0ef94dfa6dcc297) (WD 47 (WD 78 (nDe 0x8828d40a250c373fa3442b72043fe0a5f) (WD 20 (WD 43 JH (WD 48 (WD 64 (WD 79 (nCU 0x402a4289c6d7f101045208f8016f) (nEK 0x30d3bc5061f8c4ef14187c1095c9a47a13bc5061f9e066a54df8e066a54df80d20578bf88d20578bf85095c9a47854efc7deaa54efc7dea8d8159733eb61f822c1f91f89a40af17fb8a4365f29e8aa54c9ef194dfa6dcf0a5f)) (nSY 0x193bc5061e184ef1418680bb2829be413bc5061e28bb2829be09d2475f2e19d2475f2e009de2830e109de2830e8d6e4eecfed8ff056e4eeccf13bc5061cb30e0c654e9220a51d6c30494ba15e9a77e3ef568)) (nOD 0x1873bc5061f8c9de2830f82eca0a6fe89de2830fcfd2475f2f8fa48ebe5f02778a0c3e24ef14187c74efc7deaa69df8fbd51e0565ccfad8fe2b727767bd3bc5061fb8e026d2f335d9414dfd2552a64f78c494ba15f0a5f))) (nG 0x852828))) (jI 4199441 0x34ef14187989de2830c087a12b9348e13bc5061e62a95327b834815e2f91a40af17c55e86ff3e2d08bd6bf7521b2f948b422f5afcc8b07e47edc7c1160fc8e26902bc5f05bf03352a6fb29bf4db9852f)))))) (WD 47 (WD 77 (jI 4199185 0x1a778a0c3d89de2830c08742572691e38d99d53983729fb7b154a993db4d193707b4d193707834815e2fc57a1bfcf96845eb5f807ea4365f292d08bd6bf64583f23f6cbcd20578be11f8561083ac297) (WD 24 (WD 45 (WD 64 (WD 71 (nB9 0x216114de7aab92196aa41c029f) (WD 58 (WD 39 (nCQ 0x1e0071ff12a7) (WD 73 (nOC 0x1a778a0c3d89de2830c08742572691808e9de2830f62a95327b703352a6f703352a6f06902bc5f46902bc5f2af437f9f2d08bd6bf2537e9b73aa4365f292d08bd6bf6e3cd20578bec1160fc8e0ff9160fc8fc277) (WD 80 (nHJ 0xa6f3f1815ef) (WD 79 (WS 12 5 0x89ec278a0c1688c) (nOC 0x1a778a0c3d89de2830c08742572691b34815e2fc4ef14187b154a993db819a9537b819a9537834815e2fc57a1bfcf96845eb5f929bf4db9d521b2f9496845eb5fb65e08b07e47023cd20578be0f79160fc8fc277))))) (WD 81 (WD 73 (nDe 0x11051a8144a181f369fa3d463920e9f) (WD 82 (nDe 0x1035628d40a481f367fa5442b720e9f) (WD 48 (WD 79 (nCU 0x402a429b7fd021154823e00517a9) (nDe 0x1035628d40a481f369fa0c62b720e9f)) (nDe 0x1035628d40a8e6d3f498856e5380c1f)))) (WD 43 JF (WD 48 (WD 79 (jI 4334736 0x20bb34f125e23b34f125c09502d0866ecd3c4979b9d2e945e2e74ba5179d6e4eecfe78159733e856e4eecfe6c3d0686d6ef113bc5061f8e3080ccf01fe2540b421a0ff7f2ee630c8c5939829f) (nOD 0x837669e24bc63b34f125c18e0ae76b43b34f125e56382b9dac384cfbfa78f099f7f4f0276106a3e24ec20d47c75b93bb3f84fa7bd25b2e0565ccfa1adc9dd9fdb2fc1a117ad78a76106a3eb1160fc8fc14fe0dca7edf0adf)) (nOD 0x837669e24bc63b34f125c118bc3e9f43b34f125e7aedac3b1c75db5876380ecd3c49711d9a7892e3adc9dd9fc21b7c5c839702b2e67d0d6e4eecfed87e2095d98dd4ecd3c49758d93c550607fe8c5e1f4fa47fbf97730adf)))))) (WD 43 (nI 0x856c10c1e) (WD 71 (jI 4736528 0x4032c67b4dc7861633da6e364b19ed371e3980322bc5c330064578b8009502d0870812a05a10e8e1c18ca9fdb8fe0bb2829bf0412a05a10e18a5d9e06cc72e36fd2a9d217f3ec65b0c9ad861c0f0de37036a170) (nSY 0x193bc5061e184ef1418681095c9a4618d20578be213bc5061e29095c9a460a066a54de1a066a54de00d20578be40a6fd36e65d6e4eecfedc7f022c1f91c11a40af17cb3422f5afe92bd0dfe7e5a77e3ef570)))) (jI 4068114 0x1cef14187b2778a0c3021d7650537da778a0c3c9de2830fabb2829be7a48ebe5df491d7cb84ef14187d870632a64494ba15eb809b4bc9c38319536d93c5506dcfa778a0c3b15b93bb305be20a51d6c2d7)) (WD 45 (WD 63 (WD 64 (WD 71 (nB9 0x216114de7aab92196aa41c029f) (jI 4334354 0x237669e24bd8ecd3c496043b1c15ced6d3b08351f8ecd3c497b1fefe5dcde133efe9ef099f7f4f09d841a8feadc9dd9fc9f4f7a4b7702b2e67d35b93bb3fb75e0d08bd6b94ec20d47c05f1160fc8fc27f83729fb7c187)) (jI 4330514 0xc9de2830f309de2830c0878bb2829bf04ef1418798552a64f667491d7cb99d2475f2e02778a0c3909de2830ea0929742bbd6e4eecfe35b93bb3fb75f13bc5061cc15b93bb3730e0c654c69df8fbd509be4414a3ad830f)) (nSV 0x69de2830f313bc5061810f4257269199c6ccea9d12a64098e62a95327b385f2d45b9c2f96a2dc0d20578becd08bd6bf12e178cddbb422f5afcc8b07e47ed97c1160fc8fa71b33aa7d521b2f9484df57a1bfcf830f)) (jI 4068114 0x1cef14187b2778a0c3021d7650537da778a0c3c9de2830fabb2829be7a48ebe5df491d7cb84ef14187d870632a64494ba15eb809b4bc9c38319536d93c5506dcfa778a0c3b15b93bb305be20a51d6c2d7)))) (WD 43 JI (jI 4068113 0x1cef14187b2778a0c3021d7650537da778a0c3c9de2830fabb2829bf93bc5061f61c18ca991252e857ae026d2f270e0c654db64f1541b73e9de2830ec56e4eecc14fe923af9700fe20a51d6c2b7)))) (WD 58 (WD 43 JF (WD 39 JJ (WD 45 (WD 47 (WD 71 (jI 4461456 0x44ef14187904ef141860239ecf5371b24e053c47c89de2830f27b3d4dc6e13814f11f8efcf2592c29df8fbd5379c412bb31b827029e23e4adc9dd9f814e2778a0c3c9c260049fb55481c95413f) (WD 82 (WD 27 JG (jI 656911 0x4065290314610a8068089affe45420a2d40e84dc5bb6)) (WD 48 (WD 79 (nIF 0x44ef14187882778a0c383d9ea6e3624e053c47c44ef14187b13814f11f477e792c960a77e3ef54d8f95b93bb3f2104aecc6f04e053c47c0af9ecf5371b013bc5061e60aa54c9eceaa90392a827f) (WD 27 (nG 0x83689e) (jI 4068371 0x39de2830f12778a0c3025f095c9a466d20578be93bc5061ef3464dc1e73464dc1e0d20578be9095c9a463a117ad7e62b0841d67486cbe523a117ad7ed97c22c1f91c23f954a993dba2c1f91fdb4815e2fdc83dae91836f))) (WD 27 JG (jI 4068883 0x1cef14187864ef1418684257269186d20578be24ef1418786552a64f61cd193707873464dc1e034815e2f8da117ad7e18ac2107587486cbe520e845eb5fb75fc22c1f91edaf437f9f45160fc8fcb6902bc5f2da40af17f6))))) (WD 27 (jI 4334990 0x205d9a7892f08ecd3c496603b9ab9ccaecd3c497a5d41f69af0b6193da8e0225b533042ea0fb4d79bdf9b3a59727473a5d28bc63fdfcbb98ee8040aed589de2830fb) (jI 4068370 0x39de2830f32778a0c3021ebb2829be69de2830e93bc5061eabb2829bec9de2830ed870632a66793cb25e6e026d2f23870632a6defc56e4eecc14fcd193707bc414a3adbb64f1541da778a0c3da778a0c3836f))) (WD 27 (jI 4334991 0x102ecd3c497847669e24b301dcd5ce657669e24bc6e74ba51785ce974a2f1ba83ed35e16c327b51c044b6a66085d41f69af37bf3674b2e4ec3fdfcbb996e8040aed589de2830fb) (jI 4068371 0x39de2830f32778a0c3021ebb2829be69de2830e93bc5061eabb2829be33464dc1e73464dc1e09de2830ed870632a66793cb25e6e026d2f23870632a6defc56e4eecc16fc414a3addb64f1541da778a0c3da778a0c3836f))))) (WD 72 (WD 77 (jI 1159 0x2cdbfa0846f) (WD 20 (WD 45 (WD 64 (WD 48 (WD 69 (WD 47 (WD 71 (nCU 0x402a4289c6f7f1014140c8f8016f) (WD 81 (WD 27 JG (nDe 0x115512861b6fd26218b95637cbe06df)) (WD 79 (nCU 0x402a4289c6cff404485148f8016f) (WD 43 JK (WD 27 (nG 0x83689e) (nOE 0xc39de2830fc24ef14187ca12b9348f44ef14187e7afb68efbc75f6d1df781a40af17f134815e2fe184ae4d23c34efc7deaa69df8fbd51e0565ccfad87e1160fc8fcc561083afa9486cbe53d2a95327be6a6fd36e7adebdcf0df06df)))))) (WD 41 (WD 71 (jI 1799 0x719fc5834a145d2) (nDZ 0x30d3bc5061f8c4ef14187c1095c9a478cd20578bf913bc5061f8c552a64f7a0d20578bf915e86ff3f854efc7deaa54efc7dea8d8159733eb71f822c1f91f19a40af17fa8a4365f29ac0cd4a9bf594dfa6dcf0a5f)) (WD 71 (nCU 0x402a429c1fd401014140c8f81ba9) (WD 43 JK (nSZ 0x437669e24bcc7669e24b021ec70573b5c3b34f125f89d841a8f9276106a3e2c70573b58d6e4eecfe27d3de92dae0565ccfa35b93bb3fb75f06845eb5cd3b08351f91160fc8fc10fe133efe9ee3fdfcbb9856f))))) (WD 71 (nCU 0x402a4289c6f3f500415010323e30) (WD 27 JG (WD 43 JC (nEK 0x30d3bc5061f8c4ef14187c1095c9a478cd20578bf913bc5061fb0d20578bf91095c9a47854efc7dea8d5f6d1df7954efc7dea8d8159733eb71f822c1f91f1a68c9b83fa8a4365f29e8aa54c9ef9c0cd4a9bf5c0cd4a9bf06df))))) (WD 47 (WD 76 (WD 27 JA (nDe 0x103510b95be7d171729c0637cbe06df)) (WD 71 (jI 525195 0x20ab88b38dc7482169010ea6016f) (WD 78 (WD 27 JG (nDe 0x10358ab78fa34431729c0637cbe06df)) (WD 27 (jI 4334992 0x817669e24bc23b34f125a04a8168431bb34f125e11fefe5dcc2e74ba51785ce974a2f1d6e4eecfe186462c9cc38159733e82b727767f367f41a1b5bbda71840667bc353e2f2fa09de2830fb) (jI 4335123 0x81bb34f125e18ecd3c4968231787d3e19d9a7892e23b34f125e18ff7f2ee61b9d2e945e1b9d2e945e01d9a7892e356e4eecfe196bb6171e1e0565ccfa0d6e4eecfed9ff104aecc6db1b278aa0df661ef584dd3b34f125cb3b34f125f6))))) (WD 27 JA (nOD 0x1873bc5061f8c9de2830f842572691e36902bc5fc41160fc8f86778a0c3f1954a993de86902bc5fcd4efc7dea8c561083af2d3bf1f7aa3c0acb99f5c5fca4365f299d7a1bfcfe19a326e0ff6d20578bfada40af17f06df)))) (WD 47 (WD 48 (WD 43 JH (WD 71 (jI 4330896 0x12778a0c3c213bc5061a1ecf5371b0a7029e23e12778a0c3cc9c0a788f93bf3c964b256e4eecfe6e3e412bb31b813814f11f0ab727767f37b3d4dc6c04ef141878c2a95327bb53bf1f7ab4) (WD 27 JG (jI 4331026 0x193bc5061e084ef1418691095c9a4618d20578be213bc5061e393464dc1e193464dc1e00d20578be21095c9a46282b0841d64d6e4eecfedc7f022c1f91cd3422f5afe90aa54c9ed31a40af17cb241ed748cda77e3ef568)))) (WD 27 JA (jI 4331026 0x193bc5061e184ef1418681095c9a4618d20578be101160fc8e093bc5061e18552a64f6193464dc1e193464dc1e00d20578be502b0841d64d6e4eecfedfff3422f5afdf2bd0dfe7dd1a40af17cb1a40af17cda77e3ef568))) (WD 27 (jI 4597134 0x811d9a7892f083b34f125a012a05a10c63b34f125e107fbf9773301a9f17978886462c9cc904aecc6fe6efe20d0dadde31d41f69af80e74ba517cc13bc5061ccfb3d5e7034) (nSY 0x193bc5061e184ef1418680bb2829be189de2830e213bc5061e18552a64f6409de2830e2110528eb628793cb25e4d6e4eecfeddff056e4eecc730e0c654e1268c9b83db13bc5061cb13bc5061cda77e3ef568)))) (WD 27 JA (nOE 0xc39de2830fc64ef14187c212b9348f1b4815e2fe208b07e47c33bc5061f9612b9348f0cd193707e39a326e0fc0d20578bf9a9df8fbd518ac21075e5a77e3ef5478159733eb8bf9486cbe539af437f9feed20578bfada40af17f06df))) (WD 24 (WD 27 JA (WD 43 JF (WD 48 (WD 71 (nSX 0x93bc5061e009de2830d2f67a9b8d853814f11f093bc5061e64e053c47d35b93bb3f9b7f93bc5061e02095d98dc09c0a788f855b93bb3f9bd9ea6e3640aa54c9ede13bc50618a9df8fbd51f7e792c974) (nEK 0x30d3bc5061f844ef14187c9095c9a47a13bc5061fb0d20578bf88d20578bf85095c9a47854efc7deaa54efc7dea8d8159733eb71f822c1f91f0a68c9b83fb8a4365f29e8aa54c9ef9c0cd4a9bf5caab72ccf6abeda3bef051f)) (nOD 0x1873bc5061f8c9de2830f82eca0a6fe34ef14187c93bc5061fb13bc5061f353bf1f7aa9a77e3ef5478159733eb73fcd193707e315b93bb3e63809b4bccd7650537f4954a993df3e923af97d7d2475f2fb75b431cff051f)))) (WD 27 JA (nKh 0xc1cef14187e193bc5061e82eca0a6fe1a778a0c3e24ef14187e1954a993de42778a0c3e353bf1f7aa4d3bf1f7aa1e0565ccfadcff9a326e0fc315b93bb3d31c04da5e71e923af97cbe923af97c58829475bc7d6d0c73fe8))))) (WD 27 (jI 4334479 0x85d9a7892f23b34f125808e2540b421b7669e24bc8ff7f2ee78353e2f2f0ea0fb4d7986462c9cc112da99825d41f69af39942b9989b7ee74ba517b41a1b5bbc14713bc5061c0df) (nKh 0xc1cef14187e193bc5061e82eca0a6fe1a778a0c3e24ef14187e1954a993de42778a0c3e24414a3ade0d3bf1f7aa19e4f2c97e2d3bf1f7aa1e0565ccfadbff9a326e0fc715b93bb3d31c04da5e714ef14187cb4ef14187f6))))))) (WD 36 (WD 35 (WD 37 (WD 49 (WD 50 (jI 262664 0x80af533abe60338811b) (WD 38 (nAU 0x21c4991275bfaa1408df) (nK 0x1c1a425619381884c))) (WD 40 (WD 52 (nCW 0x1102be95144a175a26928e6fd017f148257) (WD 46 (nCW 0x11021ea52a28942eb44d251d3f2017e0287) (nDf 0x85221ac6074e77c28415028f))) (WD 38 (WD 39 (nBW 0x680818b84743f671c08df) (WD 43 JC (WD 28 (jI 4473745 0x10458cf69b8c05f27328f34e629b110f3bad78bbd1e6b5e2ef47827328f34ebcabb77c1bd9035c7123cabb77c19d0f5af177a3e97f3ec65b458c0a964c1affe5bf305c482d7de2c67b4dc79bc0d109cc0e7) (WD 29 JL (WD 29 (WD 41 (nCv 0x341c0cbb3faac08df) (WD 42 (nAq 0x462b28a85114144d11a451d7f96c046f) (WD 44 (WD 48 (nBY 0x104ea0fb4d7c01d9a7892e571b7e954c4ea0fb4d7d473a5d28bc473a5d28bc0ea0fb4d7d5f67abce04e9fae36fd2a998e74ba517803fdfcbb9809c0a788f83cabb77c182095d98df87ffb0ab80c813bc506181df) (nCW 0x117528067ac851689a4a3a3e8813e560237)) (nIE 0x421d9a7892dc0ee6ae73973a5d28bc5ce974a2f37507da6bc8896d4cc117507da6bceafbb34f125e03fdfcbb98b6193da8e06ce965c985d00815db213bc506181df)))) (nSZ 0x86ecd3c497d89de2830ee59841dbd80d10da66f0ecd3c497bb9d2e945e6e74ba517a8d10da66e2ea0fb4d7bc8567425a2ea0fb4d7badf1fefe5dcd4537e9b7317d83fabcc09f8ecd3c496213bc5061838f)))))) (WD 45 (WD 39 (jI 533131 0x4a005e508d721d0e2027882408f) (WD 41 (nDf 0x850a2c581d3a3f1e2409023f) (WD 28 (jI 4330385 0x413bc5061809e82d4c90192778a0c3da0b53240649a326e0f24d19370782778a0c3d09a326e0e969941fb52268c9b839d4e6d8a2fc3b67f70004c1b628bf0e3396ff11da2778a0c3c3156c8f4c0e7) (WD 29 JL (WD 29 (nSb 0x1047669e24bc01d9a7892e4c43f2d82c47669e24bccc43f2d82c473a5d28bc473a5d28bc07669e24bc839d2e945c90f2f17c84439d2e945cea79489e8f4b9a6fca001d81489e8f4b84d627e9ac804ef14187c013bc506181df) (jI 4604819 0x40ac67b4dc7d0ecd3c49782fe7d8cb641a9f1797d8bf9f632d9a8e401bbf2ad78bbd1e01a9f1797d2a39006efa27140a3052a8e401bbe7638e44533dd836c517e1f16188747ca07669e24bc0db145f87807e2c67b4dc601d9a7892c0e7)))))) (nBn 0xa3a3f0e063abfc9a08df))))) (WD 49 (WD 41 (nCv 0x341c0cbb3faac08df) (WD 40 (nAU 0x244c850675bfa21c091f) (WD 24 (WD 51 (WD 52 (nBW 0x10e8c4873a3fc1076c08df) (nK 0x1c2242461a1095852)) (WD 83 (WD 28 (nIH 0x840ecd3c49720ff7f2ee627507da6be60ff7f2ee6639d2e945e07507da6bf304aecc6fe6b3c70980127c0ff84d193707ca0e7715e981282d968fb07669e24ba12808b5bd9becf579c0818f) (WD 29 JL (WD 29 (nSb 0x823b34f125e00ecd3c49720ff7f2ee627507da6be23b34f125e20ff7f2ee643b34f125e039d2e945e07507da6bef04aecc6fe104aecc6fe6b7c70980127c0ff89c0a788fcafb4ada8181282d968fd013bc5061a3ecf579c0818f) (jI 4596883 0x823b34f125ea09de2830e80ff7f2ee627507da6be23b34f125e20ff7f2ee643b34f125e039d2e945e07507da6bef04aecc6fe104aecc6fe6b7c70980127c0ff89c0a788fcafb4ada8181282d968fd03b34f1258013bc50619becf579c0818f)))) (WD 64 (nIN 0x21232394fcec5f10a38091f) (WS 14 7 0x1046d08b427d0550486299880)))) (nBm 0x41c2464ecbf990115b0)))) (WD 43 JC (WD 28 (WD 40 (nIF 0x102778a0c3830fb82ed244e053c47dc4d193707813814f11f20ca323f620a9616485ca8aedf04c8065191fb13a1e328c8fd8d4154a993d9091617bdb2066cc495e613bc5061d062ad91e981cf) (WD 52 (nBo 0x40858cf69b8e45fcfb196c4d234acffc49108f9e3c45fcfb196cd5af177a3c0d234acffca095d98dfc06bff96fcca42062cde42095d98dfce6fab5e2ef47944d81806fc0c1614d2f9860b0a69791633da6e3a3781a213981cf) (jI 656267 0x26e25ceae0e39de89c02f98040c11f))) (WD 29 JL (WD 29 (WD 38 (WD 55 (nGS 0x20c3b34f125e103b34f125c504aecc6fe012f4b5f15907507da6be316a11adc5a45a846b71610e74ba517847507da6be312f4b5f15a7177dd34fae5fec3831953fb81fefe5dcd20537e9b730862e4e324de84cef0443075f) (WD 54 (nAd 0x424753f804f000123) (jI 4600721 0xa27669e24be03b34f125c047184848461446820980656a11adc5e045ecae2d839d2e945f046820980693b335ae25d08b8ec5584eccd6b89397c13bc5061e25e96be2bd0ff7f2ee7814dfa6dce058c0a964c12f))) (WD 40 (nBY 0x1047669e24bc01d9a7892e125e5118f48ea0fb4d7dc73a5d28bc0ea0fb4d7c84bd2d7c541fc242d91cbd064e873404bd2d7c54e8792f4b5f15a83fdfcbb990da1239c9884ef14187804d193707b813bc506181df) (WD 52 (nBo 0x405633da6e3c058cf69b8e45fcfb196c4d234acffc49108f9e3c45fcfb196cd5af177a3c0d234acffca095d98dfc06bff96fcca42062cde42095d98dfce6fab5e2ef47944d81806fc0c1614d2f888c231dffc03b34f12581df) (jI 656267 0x26e25ceae0e39de89c02f98040c11f)))) (jI 4465682 0x867669e24bec2778a0c3b89f4beb19020572828f0ea0fb4d7ece74ba517a902b9414715041c5042f2adf565b4541071410ba1f2b7baf9c761fefe5dcec4d193707889a326e0f108d67a53761d9a7892c413bc5061838f))))))) (WD 51 (WD 38 (WD 57 (WD 37 (WD 49 (nAU 0x244c850673bf1f54099f) (WD 28 (jI 4474002 0x20458cf69b8e4bf9f632d8ab8d3400315a846b71625fcfb196c6b5e2ef478d6bc5de8f0571a680065e55dbbe0cf640d71c4879576ef83135ffcb7e673bf75825275d0f1611e8323c5847a0e2b19ed371d3781a213981cf) (WD 29 JL (WD 29 (WD 42 (WD 58 (WD 44 (WD 59 (jI 4604690 0x20d633da6e3c8b19ed371812ee37887506023d6f937437b17f3ec65b6ad78bbd1ed5af177a3c2a918266fa552304cdf31360601be6095d98dfc8d7ff2df9d90818b379304aecc6fee378e3080ccfb15b93bb3f06fc1d9a7892c1d7) (WD 83 (WD 41 (nK 0x872c29704114dc2b) (WD 39 JE (nOH 0x409d41f69af801d9a7892d20ff7f2ee613a83ed35f183fdfcbb98473a5d28bc239d2e945e03a83ed35f2becf579c09b0f8e130024fdc4e053c47dc39d2e945e224e56e1a30fffb0ab808c9416cb47ca04ef14187d))) (jI 669450 0x14328150340a881a40a35dfe8cc8e954))) (nDb 0x1028b19ed371c95af177a3d086462c9ce317f3ec65b1ab5e2ef478d5af177a3c086462c9ce24323164e70b7582527586095d98dfcf2103166f2182576637f71ff08fff73fb0835ca524de5633da6e3c62cc20edef907669e24b075f)) (nDd 0x42158a250c0e1cbfc829d10a9f)) (WD 60 (WD 39 (nKi 0x431d9a7892f107669e24b025e39d2e945e83b34f125ee0ff7f2ee6639d2e945e639d2e945e23b34f125e649cadc3462b8dbf4aa6fe8327439a2b8dbf4aa6e2fe6fca001dc11f84ef14187ac9794463db878b08f41db5374508983af) (WD 43 (nDa 0x211d9a7892f00ecd3c4960279887e5b0591d9a7892f6621f96c16473a5d28bc8e74ba51781d9a7892f41ce974a2e537e5000ec21e5e2f9090e74ba5173adca44f47a5c04ef14187a9ac4fd35965227a3d2f409de2830c0ef) (WD 44 (WD 45 (WD 48 (nKk 0x106906561cb6007669e24b8412bb31bf839f155f33c6906561cb6a1ce974a2f10e74ba5178520cac396db177dd34fa71be1b5d875f76e7c557ccf3954c1c295801fefe5dcc0dacc75ee6c729e24ae755b20b0eb581df) (WD 84 (jI 668427 0x45d00cf52b2544d251adf808fd102bc8257) (nFG 0x213a83ed35f00ecd3c496027ae36fd2a993a83ed35f6b8dbf4aa6473a5d28bc8e74ba51783a83ed35fafb3d5e7026bf94393d295826ea8e401bbe073a5d28bc89c0a788fafff6157016317271927409de2830c0ef))) (nDb 0x101ac67b4dc78458cf69b8e4ad78bbd1e34323164e724df94003b955af177a3c2ad78bbd1e356bc5de8f021918b27399e55dbbe0ced9035c712179576ef83723f06b94a49bbb75825275ac6bff96fcc22cc20edef107669e24b075f)) (nIE 0x421d9a7892dc0ee6ae73973a5d28bc5ce974a2f37507da6bc5b0c9ed470225b533045d41f69af3abeecd3c49780ff7f2ee677402057699b3a59726a13bc506181df)))) (WD 24 (WD 54 (WD 48 (nSb 0x1047669e24bc01d9a7892e4fe1216c8c47669e24bcc1fefe5dcc473a5d28bc473a5d28bc07669e24bde095d98dfc2095d98dfce27bcabb77c1aa736b54c9a2e36fd2a981bc4461d7a84ef14187b078b08f41d3ecf579c0818f) (nKB 0x91321459c9fe2a5574c099f)) (nGR 0x8158cf69b8f02c67b4dc60278bf9f632d92b8d3400325a846b71645fcfb196cab5e2ef47956bc5de8f0571a680069e55dbbe0db640d71c48945754b77035ffcb7e672b83b34f125c6eb04a4ebc1d08cd557878b08f41c11f)) (WD 54 (jI 263690 0x44464142ce4ff85455f1bb0) (nIJ 0x806b19ed371e08b19ed371a4e37887506456f937437862fe7d8cb61ab5e2ef4786ad78bbd1e02a918266f84aa46099be1c12bb31bf8235ffcb7e62c840c59bc8304aecc6fee47f15b93bb3f141d9a7892df1c610199f6e26c0c037f0))))) (nSZ 0x86ecd3c497d89de2830f04c435245c3b34f125e63fdfcbb99b9d2e945e6e74ba517aa308c77fe35b93bb3f891ffee7f6b8159733e8d6e4eecfee87dc610199f037e11bf650fd8ecd3c496213bc5061838f))))) (WD 28 (jI 4736018 0x20a1633da6e3025e71bc43a83882576637f985fcfb196dcad78bbd1e0552304cdf22a918266f8a26c0c037c504aecc6fe63bbc7829b34840c59bc8a095d98dfdc8f856e4eecfc12f95b93bb3fc439d2e945ee2c67b4dc793781a2139838f) (WD 29 JL (WD 29 (WD 39 (WD 49 (nAU 0x244c850673bf1f54099f) (nKt 0x82b488c287708723d3c662082025f)) (WD 43 (nDa 0x211d9a7892f00ecd3c496027980322bc591ce974a2f23b34f125e4c01915e2d8e74ba51781ce974a2f41d9a7892e5a764bafac2134df09090ecd3c4973adca0293005dcc2cb7b6c909a326e0f251009d42f409de2830c0ef) (WD 47 (nP 0x384484cc2f702b82c84a) (nIE 0x417669e24bc07669e24b703b9ab9cd5d9a7892f97507da6bc5b0c9ed470225b533045d41f69af3a5ee74ba51798ff7f2ee677402057699b3a59726a13bc506181df)))) (jI 4604947 0x1637669e24bfb13bc5061f52005a4ae5107cd56181097a5af8af8eba2b23ff31fefe5dcf773a5d28bf00192fd67f20192fd67f1b7959567f175d1591ff975d1591ff723e4f18c3266097c9c4bbfefc49a326e0fc07f8ecd3c497884ef14187838f))))) (WD 20 (WD 28 (nOJ 0x2021633da6e348bf9f632d841a9f1797c2a44f47a5e117f3ec65b0ab5e2ef47855af177a3c00d4f8bcbe2547200ddf0b758252758951c80377c31360601be71be6d8a2fc3f21b628bf0f21633da6e391bc0d109cce4e281460b4) (WD 29 JL (WD 29 (WD 60 (WD 59 (WD 61 (WD 43 JK (nIJ 0x806b19ed371e08b19ed371a4ad78bbd1e19d118f8758925e5118f63ab5e2ef4786ad78bbd1e01d118f87588ad78bbd1e0c12bb31bf8f2103166f20c12bb31bfb89fc0ee534d1c11affe5bf3044d842968df17f3ec65b6c659a3290fa)) (jI 4604688 0x8358cf69b8f22c67b4dc604b8e4c9f6d1808eb19ed371ec5fcfb196dab5e2ef47b56bc5de8fa691a567fe6095d98dfd9d118f875b90818b379304aecc6fee27918463bff9552304cdf07bd00a28562c1d7)) (WD 43 (nBo 0x405633da6e3c058cf69b8e4f0d8ab7ac5633da6e3ccf0d8ab7ac55af177a3c55af177a3c1633da6e3ca095d98dfc64bca231ec642062cde42095d98dfce2fd6f93743780ecd3c4978af1edc52fe92211f3c7ebdaec93f581df) (WD 48 (nBo 0x405633da6e3c058cf69b8e4f0d8ab7ac5633da6e3d55af177a3c55af177a3c1633da6e3ca095d98dfc64bca231ec642062cde42095d98dfce2fd6f93743780ecd3c4978af1edc52fc1e1b156f5a0bf9f632debdaec93f581df) (jI 4605200 0x406b19ed371e11633da6e390e4c9f6d1a1633da6e3cead78bbd1e356bc5de8f3c12bb31bf8ce88c7c3ac72103166f2182576637f717f552304cdf2918463bffc47264fb68d22fe7d8cb7b4028a158b075f)))) (WD 42 (WD 61 (WD 54 (jI 4597266 0x2063b34f125e083b34f125a439d2e945e19f69c0e1188b8dbf4aa6183fdfcbb98639d2e945e18e74ba517807da70384621272b70d19704aecc6fe0c12bb31bfb87fc3ee50625c179576ef832d39b5aa64d714f12b40badf67abce068) (nDb 0x101ac67b4dc78458cf69b8e4ad78bbd1e34323164e724df94003b8c5fcfb196c6ad78bbd1e356bc5de8f021918b27391bac1293ac2f2aeddf0676c81ae3890ca2baa5bb846bff96fcdc3fc1ae52926da0ecd3c49771661076f70a9f)) (jI 4330128 0x4a778a0c3e09de2830e0271159face401e9de2830fa2a95327ba9a326e0fa9a326e0fc07e13cde8922c505eabce663acd92ced5c1900a285629c3cb598aa1502778a0c304f9551ee966053)) (WD 45 (WD 44 (WD 49 (jI 4597010 0x418ecd3c497841d9a7892e60ff7f2ee6219ee13a7f21bc4461d78c1fefe5dcc639d2e945e31ce974a2f00cf709d3fa9e55dbbe0cb04aecc6fe182576637f71ff2505b2d1f7aa39006efd42292c4dfe204ef1418717d9eaf381051f) (nNa 0x2a863923a1e3c704202af)) (WD 43 (jI 4601234 0x1413b34f125f007669e24ba5974b974f427669e24be365d2e5d3d09ce974a2f84e74ba517c07669e24be21936259090cfd2e78ce8b490a053ac17218b77c2713e0ecd3c4962536368d916aaed7972a804ef14187eb2cc9905b74) (WD 62 (jI 4466062 0x4107669e24b89ce974a2f09ce974a2f19d41f69af09ce974a2f147d37901f02a918266f385f031ab9ad641db621306c3b34f125e00ff7f2ee6d04ef141868112da99834) (jI 4605201 0x81458cf69b8ecaa46099be4552304cdf3ab5e2ef478d5af177a3c0aa46099be682576637f1ab5e2ef478e42062cde4304aecc6fee1fe4bd2d7c5691030302ebcac67b4dc7845fcfb196d238c20333f107669e24b075f)))) (nOC 0x1a778a0c3c89de2830c097405deb54b367a996cc856bdaf4d405deb5494d193707b4d1937078367a996ce645374e5b0cbb4bb2b425155ac992ecd17392e995c8db89e13bc506103bd56a2124a03789146ee74267)))) (nOE 0x837669e24bd62778a0c3a18e0ae76b1a76106a3e4b508d6e2c63fdfcbb98e0f23acf31b9d2e945e04ec20d47c906e53f6f8671a3843f3bd9463afa1d08bd6bfc26845eb5fb9bf82b0841d7914dfa6dce23b34f125842778a0c3071f)))) (WD 28 (nOJ 0x2021633da6e348bf9f632d841a9f1797c2a44f47a5e117f3ec65b0ab5e2ef47855af177a3c00d4f8bcbe2547200ddf1138a051828551c80377c36188747ca71be6d8a2fc3f21b628bf0f21633da6e391bc0d109ccedd60949d74) (WD 29 JL (WD 29 (WD 43 JK (WD 24 (jI 4334736 0x417669e24bc07669e24b912a05a10cdd9a7892f112a05a10c5ce974a2f173a5d28bcdd41f69af47507da6bc6a918266f38de83436b77e86a7c5e5fa13bc5061a112da998270c8c5939814f) (WD 42 (nDb 0x161bb34f125f847669e24be40e4848a6a3112da9983243cbc5f219dce974a2fc6e74ba517e0112da998333ecf579c0a5f67abce0472103166f2e37e66a1fb7a3b1fefe5dcf082dcf1995e42778a0c3d20e4848a6a76c81ae389051f) (WD 63 (nBo 0x405633da6e3c058cf69b8e45fcfb196c41a9f1797c5489e8f4bc45fcfb196c55af177a3c55af177a3c01a9f1797c951c80377d151c80377c626c0c037ce07938a05182a9b628bf0ff011bf650fe03b34f125c375825275814f) (nKh 0x81bb34f125e08ecd3c496931c15ced61a76106a3e26295f7c9e18ff7f2ee61b9d2e945e1b9d2e945e0276106a3e34e347087e4ce347087e19a117ad7ee07f7b28c75f711a40af17d109de2830c983729fb7c7102318b0e8))))) (jI 4605459 0x2c1bb34f125f962778a0c3e403921229a86225b53306243cbc5f21863fdfcbb9e1b9d2e945f86e74ba517e00896d4cc1884e281460a0becf579c092fb3d5e7021c840c59bcb8dfccd43f6f46505b9e332b447669e24bc109de2830f3db206b8e268)))))) (WD 52 (WD 24 (WD 28 (nBo 0x40858cf69b8e45fcfb196c41a9f1797c8722299eec05fcfb196cd5af177a3c01a9f1797c951c80377d151c80377c626c0c037ce5fe2b6541bd81272b70d1e04c17114991b628bf0f89633da6e3a3781a21399938a05182818f) (WD 29 JL (WD 29 (nBo 0x405633da6e3c058cf69b8e45fcfb196c41a9f1797c8722299eec05fcfb196cd5af177a3c01a9f1797c951c80377d151c80377c626c0c037ce5fe2b6541bd81272b70d1e138ead5e191b628bf0fa83b34f125a138a05182818f) (jI 4604819 0x40ac67b4dc7d0ecd3c49782fe7d8cb641a9f1797d0e44533dd817f3ec65b6ad78bbd1e01a9f1797d2a39006efc547200ddf31360601be72fe2b6541bd824e56e1a3019c9c756af0d1b628bf0fd1633da6e300ecd3c496c9c5028c140c7)))) (WD 28 (jI 5006736 0x761094045adef380a098544d002af227fc9309faf7d50f1a423d1cbbf1a4927441bf0077cba942f1a4927441bf0af63c6db6f397f9249d106fe018ab647a7ef1fe33a9c161250116b7be45c82b8cb5e313f5efaa1f8) (WD 29 JL (WD 29 (jI 4740370 0x5c37669e24bf847669e24bf103921229ab47fbf9773e773a5d28bf8028261513620a098544d8de8327439a113f1b95839de8327439a397a5af8afb97ffa0c9d0e6c255a2450b3c93bc5061fca6b64be5c7584ef14187d23fdfcbb9f061f) (nGR 0xb17669e24bfa2778a0c3ec225b533040504c2a26d1fefe5dcf6e74ba517edd41f69afc04f41a09ab7507da6bf3435e699fa72ff507da6bf82778a0c3f019c9de2830fd1c857077ed1d9a7892f013bc5061ec5799826040c7))))) (WD 37 (WD 20 (WD 45 (WD 47 (WD 64 (WD 48 (jI 524938 0x856ea25393900fe004e812808f) (WD 46 (WD 28 (jI 4335121 0x828ecd3c4969848e16bce58ff7f2ee61f833e948e1b9d2e945e0032c0edce1032c0edce1d6e4eecfe3e0565ccfa0d6e4eecfee0ff3595f456df16d3b862c329960001d53c5847a0c33b34f125c994045adef8) (WD 29 JL (WD 29 (nKh 0x81bb34f125e08ecd3c4969848e16bce58ff7f2ee61f833e948e1b9d2e945e0032c0edce1032c0edce1d6e4eecfe3e0565ccfa0d6e4eecfee0ff3595f456df16d3b862c329960001cf2778a0c3c53c5847a0cb09de2830fa) (jI 4739986 0x141679ca6027d1144c655ba01fb894a190662a05c3d1bf1e92159cccdbe3cf96531183a7b94c2bd1b1b9b5f8f280894c2bd1b19c1e5cb7bbf9301fc563d2314648a2632ade01f9144c655bd19bd71930e8cf394c04c045131956c0e7)))) (WD 39 (WD 49 (nBn 0xc11109391f8ec09a8095f) (nH6 0x2532d0483601d0f0a001a813f)) (WD 28 (nFG 0x440ecd3c496027ae36fd2a993a83ed35f52c81c7366171b7e954ccb2071cd991ce974a2f07507da6bf5f67abce04eb7547200ddfbffec2ae020c85684cec14393d2959412bb31bf21d9a7892f094045adec0e7) (WD 29 (nDa 0x211d9a7892f00ecd3c496027ae36fd2a993a83ed35f52c81c7366171b7e954ccb2071cd991ce974a2f07507da6bf5f67abce04eb7547200ddfbffec2ae020efcf2592c14393d2959412bb31bfa04ef14186013bc5061c0e7) (WD 29 (nFG 0x423b34f125e01d9a7892c04f5c6dfa55327507da6bea59038e6cc2e36fd2a999640e39b3239d2e945e0ea0fb4d7ebecf579c09d6ea8e401bbf7ffd855c041df9e4b25828727a52b282576637f409de2830c0ef) (nDa 0x211d9a7892f009de2830e027ae36fd2a993a83ed35f52c81c7366171b7e954ccb2071cd991ce974a2f07507da6bf5f67abce04eb7547200ddfbffec2ae020efcf2592c14393d2959412bb31bfa04ef14186009de2830c0e7))))))) (WD 28 (jI 4736401 0x101058cf69b8d217f3ec65b081a9f1797c41c88a67bb005fcfb196c2c56ca837b095af177a3c006a7c5e5f4e1c18ca9fcdffca8e401bbf904c1711498049cadc34611b628bf0f8458cf69b8e43781a21399ef1b81b50b4) (WD 29 JL (WD 29 (nOI 0x818ecd3c497820ecd3c4969812385af3960ff7f2ee619e0cfa5238639d2e945e000cb03b7384032c0edce082da770c59f04aecc6fedfff1e0cfa523cc2778a0c3c10a65800070c3c5847a0cb02778a0c345f67abce068) (jI 4739987 0x5c5d9a7892ff44ef14187ec362bbb57204fc6e560e427a0d04d6c7fbf9773e7809e031265ce974a2fe027a0d04d642ff8b212e1c04f018931c04f018926ae5da38ce76793bc5061fc12159d096c9e2c23d07e8ecd3c497c04ef14187c0e7))))) (WD 28 (nBo 0x40858cf69b8e45fcfb196c41a9f1797c8722299eec05fcfb196c5bac1293ac81a9f1797c951c80377d151c80377c626c0c037ce87ab5e2ef47c04c17114981272b70d189b628bf0f89633da6e3a3781a2139b938a05182814f) (WD 29 JL (WD 29 (nBo 0x405633da6e3c058cf69b8e45fcfb196c41a9f1797c8722299eec05fcfb196c5bac1293ac81a9f1797c951c80377d151c80377c626c0c037ce87ab5e2ef47c138ead5e181272b70d189b628bf0fa83b34f125c138a05182814f) (jI 4605075 0x405633da6e3d43b34f125d05fcfb196c41a9f1797c8722299eec05fcfb196c5bac1293ac81a9f1797c951c80377d151c80377c626c0c037ce87ab5e2ef47c138ead5e181272b70d189b628bf0fa8b19ed371803b34f125b938a05182814f))))) (WD 28 (jI 4199697 0x144ef14187242572691b9095c9a461d08bd6bf8d3464dc1e034815e2f88d20578be36845eb5f85e2c23d065521b2f9485a117ad7e322c1f91fba5fabd0dfe7de57a1bfcf393bc5061d2c55b23d3071f) (WD 29 JB (WD 29 (nEK 0x20cecd3c497843b34f125c8c70573b5b8c70573b58671a3843f8ce74ba517809d841a8f889d841a8f8d38d1c21f856a11adc594f6518ebe8538d1c21f8c6845eb5fba5fa0dca7edf689de2830f0906e53f6f782778a0c3075f) (nGR 0x162ecd3c497f44ef14187d844b6a66080a098544da14130a89a7a83ed35fcb9d2e945fb7507da6bf013d06826add41f69afcd0d79a67e9d2e2bccc130389de2830fc13bc5061f9390ae0efda3b34f125e02778a0c3c0e7))))) (WD 24 (WD 45 (WD 28 (jI 4199569 0x84ef14187305a9920314ef141879c16a6480c53464dc1e29a326e0f04ef14187913464dc1d09a326e0e3cfdbd1673a5edb145f8796d8a2fc3893bc5061d18ab647a6769941fb53cfee0009814f) (WD 29 JL (WD 29 (jI 4465554 0x109d9a7892f01d9a7892c04f621f96c164ecd3c497b621f96c164e74ba517939d2e945e0ecd3c497a1ce974a2f073a5d28b9adf26e86e74ba913d1e97c2778a0c3d2913d1e97a09de2830e43cbc5f21737e5000ec0a7) (jI 4604819 0x8158cf69b8fa1d9a7892f05fcfb196c8353e2f2fb17f3ec65b351c80377e55af177a3c0353e2f2fa547200ddf8a8e401bbe626c0c037cecf1d9a7892f036c517e1e4db145f87e8b19ed371807669e24b64e281460ac722299eec0a7)))) (WD 28 (jI 4199697 0x144ef14187242572691b9095c9a461d08bd6bf8d3464dc1e034815e2f88d20578be36845eb5f85e2c23d065521b2f9485a117ad7e322c1f91fba5fabd0dfe7de57a1bfcf393bc5061d2c55b23d3071f) (WD 29 JB (WD 29 (nEK 0x20cecd3c497843b34f125c8c70573b5b8c70573b58671a3843f8ce74ba517809d841a8f889d841a8f8d38d1c21f856a11adc594f6518ebe8538d1c21f8c6845eb5fba5fa0dca7edf689de2830f0906e53f6f782778a0c3075f) (nGR 0x162ecd3c497f44ef14187d844b6a66080a098544da14130a89a7a83ed35fcb9d2e945fb7507da6bf013d06826add41f69afcd0d79a67e9d2e2bccc130389de2830fc13bc5061f9390ae0efda3b34f125e02778a0c3c0e7))))) (WD 45 (WD 65 (WD 28 (jI 4605329 0x1610ecd3c497a601cd9e4342ecd3c497e380736790d0b9d2e945f85ce974a2fc0ecd3c497e27d9eaf38123ecf579c08642062cde4df7cb4ca0fdae6c1070367a98db605aa909d9a7892f9250116b7bcfe8327439b4) (WD 29 JL (WD 29 (nOJ 0x2c17669e24bf00ecd3c497a601cd9e4342ecd3c497e380736790d0b9d2e945f85ce974a2fc0ecd3c497e27d9eaf38123ecf579c08642062cde4df7cb4ca0fdae6c1070367a62778a0c3f146db02d54942778a0c3d1e8327439b4) (jI 5010322 0x298b3ce53013fa22898cab7d007457584d20879d6526e8df8f490af3999b7c79fcb2988c1d3f6dbd5b2a23636f56ca88d2f3cbe0bb3cdf70502a6cc6606b9144c655bf045131956fc9a190fc63ba33ce53013c045131956f62f69fbf04c0c7)))) (WD 46 (WD 28 (jI 4871697 0x5c287669e24be91507683bc2607fbf9773e1d20db6c2fa19ce974a2fe01789c98cfa11789c98cfa19f67abce060ad4235b8be39f67abce061a42062cde6df7f0cd43f6f465236d816aa591d9a7892fc94a022d6f7c73a06c366070) (WD 29 JL (WD 29 (jI 4871698 0x5c19d9a7892fe087669e24be91507683bc2607fbf9773e1d20db6c2fa19ce974a2fe01789c98cfa11789c98cfa19f67abce060ad4235b8be39f67abce061a42062cde6df7f0cd43f6f465236d816aa4f13bc5061fd104ef14187c93a06c366070) (jI 4740115 0x171bb34f125fec4ef14187ee072424535d1fefe5dcf9fa0c9d0e6cdce974a2fe014130a89b20a098544d9bd064e873444fc6e560eef4193a1cd397a5af8afba3f2ad12285980ff2778a0c3fa9ad92f971ec7669e24be213bc5061f71fefe5dcf830f)))) (WD 50 (nNc 0x4186247d4) (nK 0x1c0c42521330c9c1a)))) (WD 28 (jI 4199697 0x144ef14187242572691b9095c9a461d08bd6bf8d3464dc1e034815e2f88d20578be36845eb5f85e2c23d065521b2f9485a117ad7e322c1f91fba5fabd0dfe7de57a1bfcf393bc5061d2c55b23d3071f) (WD 29 JB (WD 29 (nEK 0x20cecd3c497843b34f125c8c70573b5b8c70573b58671a3843f8ce74ba517809d841a8f889d841a8f8d38d1c21f856a11adc594f6518ebe8538d1c21f8c6845eb5fba5fa0dca7edf689de2830f0906e53f6f782778a0c3075f) (nGR 0x162ecd3c497f44ef14187d844b6a66080a098544da14130a89a7a83ed35fcb9d2e945fb7507da6bf013d06826add41f69afcd0d79a67e9d2e2bccc130389de2830fc13bc5061f9390ae0efda3b34f125e02778a0c3c0e7))))))) (WD 66 (WD 24 (WD 28 (nOI 0x8283b34f125a473a5d28be603fdfcbb9872c81c736618e74ba51780b779ecca612dde7b32982839dc57a65c12bb31bf8304aecc6fedf7f9640e39b374a1c9e94adf0f1611e830c3b34f125c9250116b7b1df67abce070) (WD 29 (jI 4597011 0x831d9a7892f083b34f125c8e74ba517d80ff7f2ee639640e39b318e74ba517816ef3d994c4b779ecca6141cee2bd35c12bb31bf86095d98dfdbefe59038e6cfa50e4f4a57909de2830f2878b08f41ac09de2830c209de2830e77d9eaf381061f) (WD 29 (jI 4597010 0x418ecd3c497841d9a7892e473a5d28bec07fbf97731cb2071cd98c73a5d28bc0b779ecca625bbcf66530a0e7715e9ae095d98dfc304aecc6fedf7f2c81c7367d28727a52bc84ef14187943c5847a0d604ef1418697d9eaf381061f) (jI 4597011 0x831d9a7892f082778a0c3c8e74ba517d80ff7f2ee639640e39b318e74ba517816ef3d994c4b779ecca6141cee2bd35c12bb31bf86095d98dfdbefe59038e6cfa50e4f4a57909de2830f2878b08f41ac09de2830c204ef1418677d9eaf381061f)))) (WD 28 (nIK 0x2c50ecd3c497c4fb3d5e7020508b8ec55a16a11adc5e30ff7f2ee78dc04f01892339d2e945f815641459f2255905167cb7177dd34fa1c5df74d3eb7dfe54c15e9e7a242b3a12de8f1611e83ca3b34f125f4a50116b7bcec1070367b061f) (WD 29 (jI 4736275 0xb0cecd3c497e10ecd3c497c4fb3d5e7020508b8ec55a16a11adc5e30ff7f2ee78dc04f01892339d2e945f815641459f2255905167cb7177dd34fa1c5df74d3eb7dfe54c15e9e7a242b3a12de8537e9b73da09de2830f084ef14187cec1070367b061f) (WD 29 (nIK 0x2c33b34f125f843b34f125f13ecf579c081422e3b15685a846b7178c3fdfcbb9e37013c06248ce74ba517e055905167c895641459f2dc5df74d3e87177dd34fadf7f953057a79e890ace84b7a14dfa6dcf682778a0c3d2c1070367b061f) (jI 4736275 0xb0cecd3c497e109de2830fc4fb3d5e7020508b8ec55a16a11adc5e30ff7f2ee78dc04f01892339d2e945f815641459f2255905167cb7177dd34fa1c5df74d3eb7dfe54c15e9e7a242b3a12de8537e9b73da09de2830f082778a0c3cec1070367b061f))))) (WD 45 (WD 58 (WD 39 (nAs 0xc0490188746138c0e) (WD 28 (jI 4465551 0x441d9a7892c047642b42676152c2c90b97507da6bed52c2c90bb39d2e945e1d41f69afe956fab2da757a25c5faa3b41071410c89a326e0f23c5847a0c8ecd3c497894045adec0e7) (WD 29 JB (WD 29 (jI 4735888 0x1627669e24bf01d9a7892f011cfb3d5e7021e8327439a5d41f69afede8327439ace74ba517e1d41f69aff1c04f0189275fb50a550ff6e2efba69f409de2830fc09a326e0fca1c4074df682778a0c3c0ef) (nFG 0x847669e24be82778a0c3a10e399c5f20ff7f2ee64ea0fb4d7d83fdfcbb9b1ce974a2f07507da6bf0801ebcc4c3ecf579c09dcf57082924202778a0c3c04d19370790e80e5c9fa0ecd3c496009de2830c0e7))))) (WD 57 (WD 48 (jI 394376 0x8a8471fe3854668025f) (WD 41 (nDc 0x20d71515d0790a58ac6f052f) (nK 0x1c224246149095868))) (WD 20 (WD 28 (nSW 0x82778a0c397b3d4dc6c53814f11f37b3d4dc6cc9a326e0f04e053c47d3215a133b4adc9dd9fce37ab727767f6e130024fb866cc495e62778a0c3a18ab647a6f4efc7dea814f) (WD 29 JB (WD 29 (nII 0x1047669e24bc01d9a7892e571b7e954c4ea0fb4d7cd71b7e954cc73a5d28bc0ea0fb4d7d259038e6cd2095d98dfce37a095d98dfdaa39006efb04ef14187804d193707b813bc5061c3ecf579c0814f) (jI 4605075 0x585d9a7892fd44ef14187c8801692b9401f355860414ff40ad3c7a83ed35fcd4ff40ad3cdce974a2fc3a83ed35fc9d745647fd1d745647fcdfff5d1591ffc137f97965d9a068e6bfb13bc5061f813464dc1fb8ecd3c497804ef1418781cf)))) (nKC 0x1061c48e3fe4048d1c854)))) (WD 57 (WD 41 (nBn 0xa3a4e06393fabc3e0a5f) (nK 0x1c22424212b0a5868)) (WD 28 (nIK 0x2c50ecd3c497c80e4848a6a30896d4cc190362bbb572503921229a85c04f01892339d2e945f80225b5330663ecf579c0a61c4074df614840c59bcb8ff8cd43f6f456242b3a12d589c5028c162090749e3d28ecd3c497d294045adef071f) (WD 29 JB (WD 29 (nDb 0x161bb34f125f847669e24be40e4848a6a3112da998320d8aeed5c941c90914d43c04f01892373a5d28bf00896d4cc199f67abce052fb3d5e702390818b37971bf3350fdbd1592159d096ac9c5028c15a3ce2adc03109de2830f075f) (nGR 0xb17669e24bfa2778a0c3ec225b533040504c2a26b09e834135214130a89a7809e03124b9d2e945fb7507da6bf8ea0fb4d7e686bcd33f4e37390ae0efda48567425b457998260712159d096808e3b34f125e02778a0c3c0e7)))))))))) (WD 43 JF (WD 28 (WD 62 (WD 20 (jI 4465806 0x841d9a7892e0e74ba51793a83ed35f739d2e945e0ea0fb4d7e72b6f8ca79c1f2a58592174268c9b83dc3fdfcbb9b8f1611e8311d9a7892e894045adedc4fc6e560814f) (WD 63 (jI 4596878 0x1081d9a7892ecea0fb4d7dc73a5d28bc0ea0fb4d7e6095d98dfce07becf579c080f67a9b8dd04d193707b83fdfcbb9b912e2fd51887669e24ba12808b5bdb9ce974a2f814f) (jI 4465810 0x841d9a7892e1bc4461d7807fbf977317507da6be2b508d6e2c43fdfcbb992d4235b8b039d2e945e0ea0fb4d7de5676cfe784aced9fcf383f820e06cf404d193707d18b938c93e1e2c23d0643b34f125d12808b5bd81cf))) (WD 56 (WD 45 (WD 67 (WD 39 (jI 4597136 0x2081d9a7892d039d2e945e23a83ed35f38e74ba51780ea0fb4d7c47f090b6463f4193a1cd01fc242d919bef952c2c90bbc268c9b83ce0ff7f2ee63591f9f81b1878b08f41843b34f125c84a022d6f7c) (jI 4465551 0x441d9a7892c047642b42676152c2c90b97507da6bed52c2c90bb39d2e945e1d41f69afe956fab2da73f89a326e0fa89717ea8ed041c504363c5847a0c8ecd3c497894045adec0e7)) (WD 57 (WD 48 (nOK 0x4203b34f125c2095d98dfc195b7c653e23a83ed35f70e74ba51780ea0fb4d7db177dd34fa713ca0838a087409a326e0f2656df194fa01fefe5dcdc1e2c23d0620ecd3c497412808b5bd81cf) (WD 41 (jI 4728079 0x2140ecd3c4971412bb31bf80c0dab231701d41f69af8c39d2e945efc5df74d3eb7ff84e053c47e6682e513ff082778a0c3de606d5918b481fefe5dcc765cd2978b783b34f125d2250116b7b071f) (nP 0x383d852c2d211b85487c))) (nIH 0x1882778a0c3e0a77e3ef5414576f826453814f11fcd4576f8264c9a326e0fc13814f11fd12adf565b520fa9378a4e379682af894a866cc495faa35c38b54d89de2830fa18ab647a781cf))) (WD 20 (jI 4597010 0x6284ef14187bc6dd2195d442c6054b26448960155b182b79d7919458c0a964ca4d193707e148960155b2815bcebc8a40ade75e44638b8caff6e67e19b31257eb20d576f83880e7df285944ef14187d262ad91e9ef9c9fc910f051f) (jI 4875537 0x231458cf69b8f787215c1dfa106711f991407f8cea705a2be2f1e87f29fe33a9c16556bc5de8fceaf8bc7a1fa55f178f43f198fae73806e67e39d2e945fad5ee98677b89d41f69afe52c67b4dc7d2de06884e7bd112a5bbeb051f))) (WD 45 (WD 57 (WD 48 (nOK 0x4203b34f125c2095d98dfc195b7c653e23a83ed35f70e74ba51780ea0fb4d7db177dd34fa713ca0838a086a09a326e0f7656df194fa01fefe5dcdc1e2c23d0620ecd3c497412808b5bd81cf) (WD 58 (nCx 0x8407669e24b8412bb31bf81aa33daf9c535a5b342e66a8cf6be7230277635b8073a5d28bc135a5b342ed8bbee9a7d391e30277635b114debad7bd18a43f51ce41e2c23d0620ecd3c497412808b5bd81cf) (WD 41 (jI 5137680 0x1d8a12808b5bdef18bbee9a7d093a0cb60c482746c8e82bd09249d106feb2423d1cbbf743f24927441bf0ae796ce32184302fc264fdf3a3647415e909faf7d50f1ea6745609fa461868b59fca250116b7be92e415c65af071f) (nK 0x1c22c292123830870)))) (nIH 0x1882778a0c3e0a77e3ef5414576f826453814f11fcd4576f8264c9a326e0fc13814f11fd12adf565b520fa9378a4e379682af8948066cc495fd235c38b54d89de2830fa18ab647a781cf)) (jI 4875537 0x231458cf69b8f787215c1dfa106711f991407f8cea705a2be2f1e87f29fe33a9c16556bc5de8fceaf8bc7a1f8d112a5bbeb2c4ddd92086131f5ce700dc8fc73a5d28bfaabdd30cef713a83ed35fca58cf69b8fa5bc0d109cf071f)))) (WD 29 JL (WD 29 (WD 38 (nK 0x1c22e057061098866) (WD 62 (WD 20 (jI 4465807 0x413b34f125e01d9a7892e0e74ba51793a83ed35f739d2e945e0ea0fb4d7e72b6f8ca79c1f2a58592174268c9b83dc3fdfcbb9a09de2830f21e2c23d06a09de2830e04fc6e560814f) (WD 63 (nIH 0x1047669e24bc01d9a7892ecea0fb4d7dc73a5d28bc0ea0fb4d7e6095d98dfce07becf579c080f67a9b8dd04d193707b83fdfcbb9a04ef141879112e2fd51a813bc5061c1ce974a2f814f) (nGQ 0x104ecd3c497807669e24b86f111875e01fefe5dcc5d41f69af8ad4235b8b10ff7f2ee64b508d6e2c0e74ba51783a83ed35f9959db3f9e703f041c0d9e809a326e0fa317271927c14dfa6dcd813bc506181df))) (WD 45 (WD 67 (WD 39 (nOH 0x408ecd3c497801d9a7892d039d2e945e23a83ed35f38e74ba51780ea0fb4d7c47f090b6463f4193a1cd01fc242d919bef952c2c90bbc268c9b83ce0ff7f2ee63591f9f81b004ef14187883c5847a0ca04ef14187d) (jI 4465552 0x109d9a7892f01d9a7892c047642b42676152c2c90b97507da6bed52c2c90bb39d2e945e1d41f69afe956fab2da73f89a326e0fa89717ea8ed041c504302778a0c3d0f1611e83a09de2830c0ef)) (WD 56 (WD 57 (WD 48 (nCx 0x821d9a7892f003b34f125c2095d98dfc195b7c653e23a83ed35f70e74ba51780ea0fb4d7db177dd34fa713ca0838a087409a326e0f2656df194fa01fefe5dcd013bc5061e40f1611e835013bc506181df) (WD 44 (WD 52 (nNa 0x2a963a1e287341284023f) (nGS 0x20c3b34f125e103b34f125c504aecc6fe012f4b5f15907507da6be37862a78658c0ff7f2ee670e74ba517847507da6bedc5df74d3eb93f904aecc6fd2f0c54f0cb096793af94ca2de56559fb9198e734cda02778a0c3075f)) (WD 41 (jI 5137680 0x1d8a12808b5bdef18bbee9a7d093a0cb60c4815193764cbc84847a3977e709faf7d50f39211e8e5df84908f472efdc6fc3156c8f4fe671544e5106b0c0bf0993f2af2feab41f9c94045adefcb183089677f703156c8f4f075f) (jI 5006225 0x764250116b7bc03f014130a89a0157913fe4c4847a3977e44fd7bea87b4847a3977ed2493a20dfca7ec763a5e17b1e36db79cde302fc264fd09faf7d50f694045adefd41a82def4f8302fc264fc0ff19d4e0ba0c55b23d3c0ef)))) (nGT 0x584ecd3c497e01d9a7892f83ecf579c083d064e87345d41f69afe6f4193a1cd339d2e945f83a83ed35fd1c04f0189258bbee9a7d0c5df74d3e9c7f43880e9bea89a326e0fd5a852a87fac2778a0c3f804ef1418781df)) (WD 57 (WD 48 (nCx 0x821d9a7892f003b34f125c2095d98dfc195b7c653e23a83ed35f70e74ba51780ea0fb4d7db177dd34fa713ca0838a086a09a326e0f7656df194fa01fefe5dcd013bc5061e40f1611e835013bc506181df) (WD 65 (nKk 0x1043b34f125e007669e24b8412bb31bf8149e4ee8e4565cd2978a652793ba3923c3153c328073a5d28bc165cd2978ad8bbee9a7d383e2820e2821818e204b18d129f508b15813bc5061e40f1611e835013bc506181df) (WD 20 (WD 41 (nOF 0x20cecd3c497843b34f125bcd08bd6bf8b036ac8c5a1d41f69af8c3fdfcbb99ce74ba517b93f93814f11f7b40b5b8ff089a326e0f7e869528ff6dabd6582b489a326e0f682778a0c38fd9eaf381051f) (nK 0x1c22c2921c3830848)) (nK 0x1c22c1421c3830848)))) (nGT 0x584ecd3c497e01d9a7892f83ecf579c083d064e87345d41f69afe6f4193a1cd339d2e945f83a83ed35fd1c04f0189258bbee9a7d0c5df74d3e9c7f43880e9be809a326e0fe9a852a87fac2778a0c3f804ef1418781df)))) (WD 20 (nIK 0x2c33b34f125f843b34f125ef292ec9830888520fe17646ce1020098c209b61ad6521483f85d94e74ba517e16ce10200994104db0d6a92e9e0475484aa2a60fe6e6fe268c9b83f598a0193a2da220965d1b882778a0c3e3d5df5b32f051f) (jI 4875537 0x230d633da6e3f08b19ed371ef0e42b83bf420ce23f32280ff19d4e0b457c5e3d0fe53fc675382caad78bbd1f9d5f178f43f4c4ddd92086131f5ce700dcdfc73a5d28bf5abdd30cef711ce974a2fda0ecd3c497c5112a5bbeb051f))))) (jI 5006225 0x76294045adefe862ad91e9f4028261513402af227fc992493a20dfea423d1cbbf69249d106fcc1a82def4f54fd8ec74bc2f63c6db6f39bc605f84c9f807e27ebdf543f0c0bf0993f03fc675382e894045adef00c55b23d3c0e7))))))) (WD 56 (WD 40 (WD 43 JK (WD 28 (jI 4592657 0xa04ef14186047cadc9dd9fc0328c8fd8d04e053c47d4268c9b83d4268c9b83cc268c9b83c44e053c47cc328c8fd8cd6793af94d60fa9378a5d7f8154a993da8adc9dd9fb819b31257a82778a0c3c862ad91e9838f) (WD 29 (nSd 0x10c3b34f125e207669e24b023e82576637f012f4b5f15a0ea0fb4d7d439d2e945ea1ce974a2f30e74ba51788ea0fb4d7cc4bd2d7c5670daec3afb5c5df74d3ebaff03fdfcbb9a904aecc6fdc27029e23fa02778a0c3102778a0c3838f) (WD 29 (nKj 0x861d9a7892f103b34f125811f412bb31bf8097a5af8ad07507da6bea1ce974a2f50e74ba5179873a5d28bc47507da6be625e96be2b386d761d7dae2efba69f5d7f81fefe5dcd482576637ee13814f11fd013bc506183af) (nSd 0x10c3b34f125e204ef14187023e82576637f012f4b5f15a0ea0fb4d7d439d2e945ea1ce974a2f30e74ba51788ea0fb4d7cc4bd2d7c5670daec3afb5c5df74d3ebaff03fdfcbb9a904aecc6fdc27029e23fa02778a0c31013bc5061838f))))) (WD 41 (nK 0x1c1ac297081090870) (WD 24 (WD 45 (WD 66 (WD 85 (WD 50 (WD 28 (jI 4462097 0x282778a0c34912e2fd51980aa54c9ec313464dc1e189a326e0f016d53204f84b6a99027c14a0b65a3e7ab727767f6abf9282d968f96095d98dfbede2230ebd150e4f4a56784ef141872462ad91e98ea77e3ef570) (WD 29 (jI 4597266 0x2063b34f125e083b34f125a4ce2a3dfd6603fdfcbb98639d2e945e18e74ba5178111fe583be1447f960ef82de2230ebe7c12bb31bfb55fcb6a99027e5c3831953f7e9a6692c3d179576ef835c09de2830c104ef141871df67abce070) (WD 29 (nOI 0x818ecd3c497820ecd3c4969338a8f7f5980ff7f2ee618e74ba5178639d2e945e0447f960ef8511fe583be0b7888c3af9f04aecc6fed57f2daa6409f970e0c654fdfa699a4b0f45e55dbbe0d702778a0c325f67abce070) (jI 4597266 0x2063b34f125e082778a0c3a4ce2a3dfd6603fdfcbb98639d2e945e18e74ba5178111fe583be1447f960ef82de2230ebe7c12bb31bfb55fcb6a99027e5c3831953f7e9a6692c3d179576ef835c09de2830c102778a0c31df67abce070)))) (nK 0x1c0c42461910e1c1a)) (nK 0x1c0ce1022a90e1c1a)) (WD 48 (nT 0x40c142c71ff91870324) (WD 39 (WD 35 (nBs 0x611a86030bac2ba13bc0c) (nAK 0x40c14042471ff94880023)) (WD 28 (jI 4461457 0x409de2830c04f3d9ea6e3649c0a788fa13464dc1e0f67a9b8d913464dc1e44d193707827029e23f54efc7dea9d6e70980127da8727a52b056e4eecfc55520725540cd9892bd04ef1418783156c8f4c0e7) (WD 29 (nDa 0x211d9a7892f00ecd3c496027ae36fd2a993a83ed35f439d2e945e171b7e954c8e74ba51791ce974a2f07507da6bf5f67abce04eb7547200ddf6f2aeddf06104aecc6fc7ffb0ab80a13814f11fc04ef14186013bc5061c0e7) (WD 29 (nFG 0x423b34f125e01d9a7892c04f5c6dfa55327507da6be873a5d28bc2e36fd2a991ce974a2f239d2e945e0ea0fb4d7ebecf579c09d6ea8e401bbede55dbbe0c2095d98df8fff615701427029e23f809de2830c0ef) (nDa 0x211d9a7892f009de2830e027ae36fd2a993a83ed35f439d2e945e171b7e954c8e74ba51791ce974a2f07507da6bf5f67abce04eb7547200ddf6f2aeddf06104aecc6fc7ffb0ab80a13814f11fc04ef14186009de2830c0e7))))))) (WD 57 (WD 51 (WD 49 (jI 263178 0x2e8648a59ccf961cf05af) (WD 28 (nIG 0x2107669e24b73422f5afe781b56462ca1697042d91ce974a2f139d2e945e181b56462cde917677d9ccf00cb32eb6e97a5af8acc3fdfcbb9c16464ad7321d9a7892e894045adecfecf579c0818f) (WD 29 (nGQ 0x104ecd3c497807669e24b73422f5afe781b56462ca1697042d91ce974a2f139d2e945e181b56462cde917677d9ccf00cb32eb6e97a5af8acc3fdfcbb9c202473083604ef14186013bc5061cfecf579c0818f) (WD 29 (nIG 0x209d9a7892f00ecd3c496e6845eb5fcf036ac8c5942d2e085b239d2e945e273a5d28bc3036ac8c59bd22ecefb399e019665d6dd2f4b5f15987fbf977384048e6106c09de2830d3ecf579c0818f) (nGQ 0x104ecd3c497804ef1418773422f5afe781b56462ca1697042d91ce974a2f139d2e945e181b56462cde917677d9ccf00cb32eb6e97a5af8acc3fdfcbb9c202473083604ef14186009de2830cfecf579c0818f))))) (WD 28 (jI 4330767 0x509de2830de4583f23f88ca323f63227029e23e9328c8fd8ca4d193707853814f11f3957ba5886e67e22c1f91fac336624af59e98ee3bf713bc5061d262ad91e99e9df8fbd5061f) (WD 29 (nDZ 0x20cecd3c497843b34f125bcd08bd6bf892f4b5f1591d41f69afa52f4b5f1594e74ba51785d41f69af9d01cbc265b99f8d08bd6bf589a326e0f5ade56559f889de2830f682778a0c3084ef141873fd9eaf381061f) (WD 29 (nOF 0x20cecd3c497843b34f125bcd08bd6bf892f4b5f1591d41f69afa52f4b5f1594e74ba51785d41f69af9d01cbc265b99f8d08bd6bf589a326e0f5ade56559f889de2830f682778a0c34fd9eaf381061f) (nDZ 0x20cecd3c497842778a0c3bcd08bd6bf892f4b5f1591d41f69afa52f4b5f1594e74ba51785d41f69af9d01cbc265b99f8d08bd6bf589a326e0f5ade56559f889de2830f682778a0c3082778a0c33fd9eaf381061f))))) (WD 28 (jI 4732049 0x30822898cab6e28727a52b106b7723f38a2224a5f7c886ec204de00d6ee47e7121bb08137890dd8409bc1111252fbf265e4e03a338de1eb932f3bb029930cbdc059f2c033c845131956e85657dfacb3928e7716c818f) (WD 29 (jI 4466066 0x409d9a7892f007669e24b390e399c5f087fbf97730ba83ed35f11ce974a2f007fbf977309ce974a2f09ce974a2f03a83ed35f4ade56559f38df1d01cb93ef063c751c6427029e23e604ef14186009de2830e3fb3d5e7038) (WD 29 (nSa 0x409d9a7892f007669e24b390e399c5f087fbf97730ba83ed35f11ce974a2f007fbf977309ce974a2f09ce974a2f03a83ed35f4ade56559f38df1d01cb93ef063c751c6427029e23e604ef141864fb3d5e7038) (jI 4466066 0x409d9a7892f004ef14187390e399c5f087fbf97730ba83ed35f11ce974a2f007fbf977309ce974a2f09ce974a2f03a83ed35f4ade56559f38df1d01cb93ef063c751c6427029e23e604ef14186004ef141863fb3d5e7038)))))) (WD 45 (WD 39 (WD 35 (nEH 0x28f677bfc1d2b30) (WD 63 (WD 28 (nSX 0x104ef1418697b3d4dc6c29c0a788f889a326e0f03d9ea6e361268c9b83c24d193707813814f11f4d6e4eecfe703f4efc7deac5c260049f1d0e4f4a5640cd9892bc0adc9dd9f844ef14187218ab647a7c) (WD 29 (nSc 0x811d9a7892f003b34f125a571b7e954c27507da6be21ce974a2f02e36fd2a98473a5d28bc239d2e945e03a83ed35f4c12bb31bf9c0fbecf579c0c551c80377c6f2aeddf06413814f11f02095d98df9409de2830c009de2830fc) (WD 29 (nOH 0x408ecd3c497801d9a7892d2b8dbf4aa613a83ed35f10e74ba5178171b7e954c239d2e945e11ce974a2f01d41f69afa6095d98dfce07df67abce062a8e401bbe379576ef83209c0a788f8104aecc6fca04ef14187d) (nSc 0x811d9a7892f002778a0c3a571b7e954c27507da6be21ce974a2f02e36fd2a98473a5d28bc239d2e945e03a83ed35f4c12bb31bf9c0fbecf579c0c551c80377c6f2aeddf06413814f11f02095d98df9409de2830c004ef14187c)))) (WD 28 (nSX 0x104ef14186856e4eecfc048b0bded853814f11f113464dc1e024585ef6c24d193707849a326e0f027029e23e362e4e324caadc9dd9f9c0fda0abe253119b31257d019b31257884ef14187218ab647a7c) (WD 29 (nSc 0x811d9a7892f003b34f125a104aecc6fc036848e72613a83ed35f10e74ba517806d091ce4c239d2e945e11ce974a2f01d41f69af8d28aea96eca82576637e703f0e203a6fb113464dc1f409c0a788f9809de2830c009de2830fc) (WD 29 (nOH 0x408ecd3c497801d9a7892d082576637e01b424739309d41f69af8873a5d28bc036848e72611ce974a2f08e74ba51780ea0fb4d7c6945754b765412bb31bf381f87101d37d889a326e0fa04e053c47cc04ef14187d) (nSc 0x811d9a7892f002778a0c3a104aecc6fc036848e72613a83ed35f10e74ba517806d091ce4c239d2e945e11ce974a2f01d41f69af8d28aea96eca82576637e703f0e203a6fb113464dc1f409c0a788f9809de2830c004ef14187c)))))) (WD 28 (jI 4461457 0x409de2830c04f3d9ea6e3649c0a788fa13464dc1e0f67a9b8d913464dc1e44d193707827029e23f54efc7dea9d6e70980127da8727a52b056e4eecfc55520725540cd9892bd04ef1418783156c8f4c0e7) (WD 29 (nDa 0x211d9a7892f00ecd3c496027ae36fd2a993a83ed35f439d2e945e171b7e954c8e74ba51791ce974a2f07507da6bf5f67abce04eb7547200ddf6f2aeddf06104aecc6fc7ffb0ab80a13814f11fc04ef14186013bc5061c0e7) (WD 29 (nFG 0x423b34f125e01d9a7892c04f5c6dfa55327507da6be873a5d28bc2e36fd2a991ce974a2f239d2e945e0ea0fb4d7ebecf579c09d6ea8e401bbede55dbbe0c2095d98df8fff615701427029e23f809de2830c0ef) (nDa 0x211d9a7892f009de2830e027ae36fd2a993a83ed35f439d2e945e171b7e954c8e74ba51791ce974a2f07507da6bf5f67abce04eb7547200ddf6f2aeddf06104aecc6fc7ffb0ab80a13814f11fc04ef14186009de2830c0e7))))) (WD 25 (WD 57 (WD 51 (WD 49 (jI 263178 0x2e8648a59ccf961cf05af) (WD 28 (nIG 0x2107669e24b73422f5afe781b56462ca1697042d91ce974a2f139d2e945e181b56462cde917677d9ccf00cb32eb6e97a5af8acc3fdfcbb9c16464ad7321d9a7892e894045adecbecf579c0819f) (WD 29 (nGQ 0x104ecd3c497807669e24b73422f5afe781b56462ca1697042d91ce974a2f139d2e945e181b56462cde917677d9ccf00cb32eb6e97a5af8acc3fdfcbb9c202473083604ef14186013bc5061cbecf579c0819f) (WD 29 (nIG 0x209d9a7892f00ecd3c496e6845eb5fcf036ac8c5942d2e085b239d2e945e273a5d28bc3036ac8c59bd22ecefb399e019665d6dd2f4b5f15987fbf977384048e6106c09de2830cfecf579c0819f) (nGQ 0x104ecd3c497804ef1418773422f5afe781b56462ca1697042d91ce974a2f139d2e945e181b56462cde917677d9ccf00cb32eb6e97a5af8acc3fdfcbb9c202473083604ef14186009de2830cbecf579c0819f))))) (WD 28 (jI 4330767 0x509de2830de4583f23f88ca323f63227029e23e9328c8fd8ca4d193707853814f11f3957ba5886e67e22c1f91fac336624af59e98ee3bf713bc5061d262ad91e9969df8fbd5065f) (WD 29 (nDZ 0x20cecd3c497843b34f125bcd08bd6bf892f4b5f1591d41f69afa52f4b5f1594e74ba51785d41f69af9d01cbc265b99f8d08bd6bf589a326e0f5ade56559f889de2830f682778a0c3084ef141872fd9eaf381065f) (WD 29 (nOF 0x20cecd3c497843b34f125bcd08bd6bf892f4b5f1591d41f69afa52f4b5f1594e74ba51785d41f69af9d01cbc265b99f8d08bd6bf589a326e0f5ade56559f889de2830f682778a0c33fd9eaf381065f) (nDZ 0x20cecd3c497842778a0c3bcd08bd6bf892f4b5f1591d41f69afa52f4b5f1594e74ba51785d41f69af9d01cbc265b99f8d08bd6bf589a326e0f5ade56559f889de2830f682778a0c3082778a0c32fd9eaf381065f))))) (WD 28 (nSX 0x104ef1418671684cd07c2154a993d853814f11f113464dc1e00aa54c9ec24d193707849a326e0f027029e23e93d31dc77ce37c4d5a1edf782142709640cd9892bc42778a0c390c55b23d3153bf1f7ab9) (WD 29 (jI 4871314 0x28133ce53013c033ce5301371e55dbbe0c4284cad7b716666df1e7c8ca623074f00a132b5edc4ca623074f132988c1d3c1999b7c79f94c6ba82bace378b85731b67607cb92639c1111252fbec08a2632ad8045131956e5b7ab65446819f) (WD 29 (jI 4871313 0xa04cf394c04f00cf394c04dc79576ef8310a132b5edc5999b7c79f232988c1d3c0284cad7b7132988c1d3c4ca623074f06666df1e7e531aea0aeb38de2e15cc6d9d81f2e498e70444494befb022898cab67b7ab65446819f) (jI 4871314 0x28133ce53013c022898cab771e55dbbe0c4284cad7b716666df1e7c8ca623074f00a132b5edc4ca623074f132988c1d3c1999b7c79f94c6ba82bace378b85731b67607cb92639c1111252fbec08a2632ad8022898cab65b7ab65446819f))))) (nI 0x83285ac1c)))))) (WD 41 (WD 57 (WD 28 (jI 4461711 0x204ef14187070980127c0154a993d893814f11f30552a64f66268c9b83c09c0a788fb46b8716a921e98ee3be71bc336624af80336624afe44b8bf546e13bc5061d062ad91e981cf) (WD 29 (nBY 0x1047669e24bc01d9a7892e151c80377c01fefe5dcc4ea0fb4d7cc1fefe5dccc73a5d28bc0ea0fb4d7db50a550ff48b7959567ce3789a326e0f804d193707f338a8f7f5a04ef14187b013bc5061802778a0c381cf) (WD 29 (nII 0x1047669e24bc01d9a7892e151c80377c01fefe5dcc4ea0fb4d7cc1fefe5dccc73a5d28bc0ea0fb4d7db50a550ff48b7959567ce3789a326e0f804d193707f338a8f7f5a04ef14187b013bc506181df) (nBY 0x1047669e24bc013bc5061e151c80377c01fefe5dcc4ea0fb4d7cc1fefe5dccc73a5d28bc0ea0fb4d7db50a550ff48b7959567ce3789a326e0f804d193707f338a8f7f5a04ef14187b013bc50618013bc506181cf)))) (WD 20 (WD 28 (jI 4330895 0x413bc50619c5a13341f08552a64f614e053c47c6154a993d8c9a326e0f027029e23e42ab4e996c87a63b8ef9c6f89ab43dbe00cd9892bec2778a0c390c55b23d33d3bf1f7ab4) (WD 29 (nSa 0x409d9a7892f007669e24b390e399c5f087fbf97730ba83ed35f187fbf977319ce974a2f03a83ed35f22007af31322de56559f38df1d01cb93e013464dc1f313bc5061e604ef14186009de2830e7fb3d5e7034) (WD 29 (jI 4466064 0x409d9a7892f007669e24b390e399c5f087fbf97730ba83ed35f187fbf977319ce974a2f03a83ed35f22007af31322de56559f38df1d01cb93e013464dc1f313bc5061e604ef141868fb3d5e7034) (nSa 0x409d9a7892f004ef14187390e399c5f087fbf97730ba83ed35f187fbf977319ce974a2f03a83ed35f22007af31322de56559f38df1d01cb93e013464dc1f313bc5061e604ef14186004ef141867fb3d5e7034)))) (nG 0x828852))) (WD 40 (WD 28 (jI 4593167 0x2813bc5061a256e4eecfe0065191fb18827029e23e38154a993d8e13464dc1e089c0a788f861e98ee3be1a820e28218b07d49bc52e57f0336624af7c56e4eecfcd04ef14187243156c8f4f8) (WD 29 (nKj 0x430ecd3c497881d9a7892c08fa095d98dfc04bd2d7c5683a83ed35f703fdfcbb9b873a5d28bc47507da6be62de56559f37862a7865ae2efba69f5caf8268c9b83c0ff904aecc6fdc13bc5061fa02778a0c3102778a0c3838f) (WD 29 (jI 4728336 0x1030ecd3c4978207669e24b4504aecc6fe0097a5af8ac41d41f69af8e07fbf97731c39d2e945e08ea0fb4d7c316f2b2acf86f0c54f0cb17177dd34fae57f04d193707be412bb31bf1c13bc5061e6809de2830fa) (nKj 0x430ecd3c4978813bc5061c08fa095d98dfc04bd2d7c5683a83ed35f703fdfcbb9b873a5d28bc47507da6be62de56559f37862a7865ae2efba69f5caf8268c9b83c0ff904aecc6fdc13bc5061fa02778a0c31013bc5061838f)))) (WD 24 (WD 45 (WD 48 (WD 28 (nSW 0x82778a0c397b3d4dc6c53814f11f30aa54c9ecc9a326e0f04e053c47e6b727767f38fe19b31257bb84c0093ed90ad099d82b727767ec2778a0c3a18ab647a674efc7dea818f) (WD 29 (nBY 0x1047669e24bc01d9a7892e571b7e954c4ea0fb4d7cc1fefe5dccc73a5d28bc0ea0fb4d7e6095d98dfce3f84d193707baa39006efb4b2071cd982095d98df984ef14187b013bc5061802778a0c39becf579c0818f) (WD 29 (nII 0x1047669e24bc01d9a7892e571b7e954c4ea0fb4d7cc1fefe5dccc73a5d28bc0ea0fb4d7e6095d98dfce3f84d193707baa39006efb4b2071cd982095d98df984ef14187b013bc5061a3ecf579c0818f) (nBY 0x1047669e24bc013bc5061e571b7e954c4ea0fb4d7cc1fefe5dccc73a5d28bc0ea0fb4d7e6095d98dfce3f84d193707baa39006efb4b2071cd982095d98df984ef14187b013bc50618013bc50619becf579c0818f)))) (WD 39 (WD 35 (nBs 0xf03284eb0ad846a180c2e) (WD 28 (nSW 0x82778a0c397b3d4dc6c53814f11f37b3d4dc6cc9a326e0f04e053c47e6b727767f38fe19b31257d384c0093e790ad099daab727767e22778a0c3a18ab647a674efc7dea818f) (WD 29 (nBY 0x1047669e24bc01d9a7892e571b7e954c4ea0fb4d7cd71b7e954cc73a5d28bc0ea0fb4d7e6095d98dfce3f84d193707d2a39006ef9cb2071cd9a04ef1418782095d98dfa813bc5061802778a0c39becf579c0818f) (WD 29 (nII 0x1047669e24bc01d9a7892e571b7e954c4ea0fb4d7cd71b7e954cc73a5d28bc0ea0fb4d7e6095d98dfce3f84d193707d2a39006ef9cb2071cd9a04ef1418782095d98dfa813bc5061a3ecf579c0818f) (nBY 0x1047669e24bc013bc5061e571b7e954c4ea0fb4d7cd71b7e954cc73a5d28bc0ea0fb4d7e6095d98dfce3f84d193707d2a39006ef9cb2071cd9a04ef1418782095d98dfa813bc50618013bc50619becf579c0818f))))) (WD 28 (jI 4461711 0x204ef1418727b3d4dc6c49c0a788f99ecf5371b313464dc1e04e053c47d54efc7dea9cbf066cc495f470980127cd90ad099d815b93bb3f0aaa40e4aaa13bc5061d062ad91e981cf) (WD 29 (nBY 0x1047669e24bc01d9a7892e571b7e954c4ea0fb4d7cd71b7e954cc73a5d28bc0ea0fb4d7d5f67abce04e5f84d193707d2a39006ef9cb2071cd982095d98df87ffb0ab80904ef14187b013bc5061802778a0c381cf) (WD 29 (nII 0x1047669e24bc01d9a7892e571b7e954c4ea0fb4d7cd71b7e954cc73a5d28bc0ea0fb4d7d5f67abce04e5f84d193707d2a39006ef9cb2071cd982095d98df87ffb0ab80904ef14187b013bc506181df) (nBY 0x1047669e24bc013bc5061e571b7e954c4ea0fb4d7cd71b7e954cc73a5d28bc0ea0fb4d7d5f67abce04e5f84d193707d2a39006ef9cb2071cd982095d98df87ffb0ab80904ef14187b013bc50618013bc506181cf)))))) (WD 28 (jI 4732175 0x61422898cab6f190ad099d884581bbcce4444494befa44581bbcce521bb0813785111252fbf31ada8eea9b8ff859f2c033ea356223fcb48073ef942da22898cab749595f7eb2cf251cee2d9061f) (WD 29 (nDZ 0x20cecd3c497843b34f125bcadc9dd9f888181817591d41f69afa48181817594e74ba51785d41f69af9c0e7df285acadc9dd9fb8ff89a326e0fa982c29a5f889de2830f682778a0c3084ef141873fd9eaf381061f) (WD 29 (nOF 0x20cecd3c497843b34f125bcadc9dd9f888181817591d41f69afa48181817594e74ba51785d41f69af9c0e7df285acadc9dd9fb8ff89a326e0fa982c29a5f889de2830f682778a0c34fd9eaf381061f) (nDZ 0x20cecd3c497842778a0c3bcadc9dd9f888181817591d41f69afa48181817594e74ba51785d41f69af9c0e7df285acadc9dd9fb8ff89a326e0fa982c29a5f889de2830f682778a0c3082778a0c33fd9eaf381061f))))) (WD 35 (WD 45 (WD 39 (nEH 0x28f677bfc1d2b30) (WD 28 (jI 4461711 0x204ef1418727b3d4dc6c49c0a788f99ecf5371b313464dc1e04e053c47d54efc7dea9cbf066cc495f470980127cd90ad099d815b93bb3f0aaa40e4aaa13bc5061d062ad91e981cf) (WD 29 (nBY 0x1047669e24bc01d9a7892e571b7e954c4ea0fb4d7cd71b7e954cc73a5d28bc0ea0fb4d7d5f67abce04e5f84d193707d2a39006ef9cb2071cd982095d98df87ffb0ab80904ef14187b013bc5061802778a0c381cf) (WD 29 (nII 0x1047669e24bc01d9a7892e571b7e954c4ea0fb4d7cd71b7e954cc73a5d28bc0ea0fb4d7d5f67abce04e5f84d193707d2a39006ef9cb2071cd982095d98df87ffb0ab80904ef14187b013bc506181df) (nBY 0x1047669e24bc013bc5061e571b7e954c4ea0fb4d7cd71b7e954cc73a5d28bc0ea0fb4d7d5f67abce04e5f84d193707d2a39006ef9cb2071cd982095d98df87ffb0ab80904ef14187b013bc50618013bc506181cf))))) (nBn 0xa3a3f0e063abfc9a08df)) (WD 25 (WD 28 (nSW 0x82778a0c371684cd07c42a95327b14e053c47cc2a95327b3268c9b83c13814f11f93d31dc77ce3f866cc495fc5569d32da89ab43dbe22778a0c3a18ab647a654efc7dea819f) (WD 29 (nGQ 0x104ecd3c497807669e24b721c7338be21fefe5dcc5d41f69af987fbf9773339d2e945e0ea0fb4d7e56f2b2acf9c7f13464dc1fc801ebcc4d04ef1418780e80e5c9f504ef14186013bc5061cbecf579c0819f) (WD 29 (nIG 0x209d9a7892f00ecd3c496e438e6717c43fdfcbb98ba83ed35f30ff7f2ee6673a5d28bc1d41f69afcade56559f38fe268c9b83f9003d7989a09de2830f01d01cb93ea09de2830cfecf579c0819f) (nGQ 0x104ecd3c497804ef14187721c7338be21fefe5dcc5d41f69af987fbf9773339d2e945e0ea0fb4d7e56f2b2acf9c7f13464dc1fc801ebcc4d04ef1418780e80e5c9f504ef14186009de2830cbecf579c0819f)))) (WD 28 (nIH 0x1882778a0c3e0a77e3ef5414576f826453814f11fcc2a95327bcc9a326e0fc13814f11fe60fa9378a4e3f866cc495ff255beacb6a9682af894889de2830fa18ab647a79235c38b54819f) (WD 29 (nGT 0x584ecd3c497e01d9a7892f83ecf579c083d064e87345d41f69afe61fefe5dcf339d2e945f83a83ed35fe7177dd34fa71fc4d193707fce02780c49413bc5061f821c4074df5413bc5061e013bc5061f26a14aa1fe819f) (WD 29 (jI 4736144 0x2c27669e24bf00ecd3c497c1f67abce041e8327439a2ea0fb4d7f30ff7f2ee799ce974a2fc1d41f69aff38bbee9a7d38fe268c9b83fe7013c0624a09de2830fc10e203a6faa09de2830f36a14aa1fe819f) (nGT 0x584ecd3c497e013bc5061f83ecf579c083d064e87345d41f69afe61fefe5dcf339d2e945f83a83ed35fe7177dd34fa71fc4d193707fce02780c49413bc5061f821c4074df5413bc5061e009de2830f26a14aa1fe819f))))))))))))))
  ⟨⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,⟨q3,q4⟩⟩⟩,⟨⟨q5,q6⟩,⟨q9,⟨q10,q11⟩⟩⟩⟩,⟨⟨⟨q12,q13⟩,⟨q14,⟨q15,q19⟩⟩⟩,⟨⟨q20,⟨q21,q22⟩⟩,⟨q23,⟨q24,q25⟩⟩⟩⟩⟩,⟨⟨⟨⟨q26,q27⟩,⟨q28,⟨q29,q30⟩⟩⟩,⟨⟨q31,⟨q32,q33⟩⟩,⟨q35,⟨q36,q37⟩⟩⟩⟩,⟨⟨⟨q38,q39⟩,⟨q40,⟨extra41,extra42⟩⟩⟩,⟨⟨extra43,⟨extra44,extra45⟩⟩,⟨extra46,⟨extra47,extra48⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨extra49,extra50⟩,⟨uiW,⟨ukR,uey⟩⟩⟩,⟨⟨extra54,extra55⟩,⟨extra56,⟨extra57,extra58⟩⟩⟩⟩,⟨⟨⟨extra59,uig⟩,⟨extra61,⟨extra62,extra63⟩⟩⟩,⟨⟨extra64,⟨extra65,extra66⟩⟩,⟨extra67,⟨extra68,extra69⟩⟩⟩⟩⟩,⟨⟨⟨⟨uj4,uju⟩,⟨extra72,⟨extra73,extra74⟩⟩⟩,⟨⟨extra75,⟨extra76,extra77⟩⟩,⟨extra78,⟨extra79,extra80⟩⟩⟩⟩,⟨⟨⟨extra81,extra82⟩,⟨extra83,⟨extra84,extra85⟩⟩⟩,⟨⟨extra87,⟨extra88,extra89⟩⟩,⟨extra90,⟨extra91,extra92⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem uAoy {j:ℕ} {i b v k r e w g a z u n D:ℤ} {height c y:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:4<=j) (mid:Middle69 i v k r e w g a)
 (tw:(e+u)%4<=1)
 (hb:16<=height) (hd:16∣height) (lower:g<=0\/height<=g) (upper:g<=height\/2*height<=g)
 (gt3:g<=2*height \/ 3*height<=g) (cd:g<=height \/ 3*height<=g \/ g<=c) (cn:0<=c) (cg:g-height<=c)
 (yl: -((e+u)%2)<=y) (rise:g=height -> height+2<=e+u -> 3*height<=2*(y+e+u)) :
 0<=5831375680*i-5620137451*v+2617931920*k+1993901250*r-700403130*e-1517298430*w-1272229840*g+357210430*a-357210430*(a%2)+1293498120*D+331108450*c+1324433800*y:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have gd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd:16∣z:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ms,mt,mz,ma⟩:=mid
 norm_num at ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine uDyK (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) (y:=y) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - en; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - ki; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ms; omega
  ·clear * - mz; by_contra! nope; have :=mz (by omega) (by omega) (by omega); omega
  ·clear * - ; omega
  ·clear * - tw; omega
  ·clear * - tw; omega
  ·clear * - g0; omega
  ·clear * - wi; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - zl; omega
  ·clear * - cn; omega
  ·clear * - yl tw; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
 ·refine uDyL (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) (y:=y) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - tw; omega
  ·clear * - ge gd; omega
  ·clear * - far; omega
  ·clear * - far; omega
  ·clear * - cn; omega
  ·clear * - yl tw; omega
  ·clear * - bd73; omega
 ·refine uDyM (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) (y:=y) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - en; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - ord; omega
  ·clear * - ; omega
  ·clear * - tw; omega
  ·clear * - ge gd; omega
  ·clear * - ve iv ii; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near iv ii; omega
  ·clear * - cn; omega
  ·clear * - yl tw; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
 ·refine uDyN (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) (y:=y) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - en; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - zn; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - tw; omega
  ·clear * - tw; omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - ve iv ii; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high iv ii; omega
  ·clear * - high iv ii; omega
  ·clear * - hb; omega
  ·clear * - lower; omega
  ·clear * - upper; omega
  ·clear * - cd; omega
  ·clear * - cn; omega
  ·clear * - cg; omega
  ·clear * - yl tw; omega
  ·clear * - rise; by_contra! nope; have :=rise (by omega) (by omega); omega
  ·clear * - bd73; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsZhPayFst73
section ProofsHPayYes73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private theorem uDyB {i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN:ℤ}
 (q0:0 <= i)
 (q1:0 <= i-b)
 (q2:0 <= b)
 (q3:0 <= v)
 (q4:0 <= 1-i-v)
 (q5:0 <= e)
 (q6:0 <= 1-e)
 (q7:0 <= r)
 (q8:0 <= k+i)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q12:0 <= m+i)
 (q13:0 <= t+i)
 (q14:0 <= xx0)
 (q15:0 <= yn)
 (q16:0 <= 1-yn)
 (q17:r <= t+2*xx0/\t+2*xx0 <= r)
 (q18:a+m <= 2*t+yn/\2*t+yn <= a+m)
 (q19:u <= z+k-r+w/\z+k-r+w <= u)
 (q20:0 <= D+remU)
 (q21:0 <= remU)
 (q22:0 <= 1-remU)
 (q23:0 <= k-a-2*g+2*w\/0 <= 2*k-r+2*w)
 (q24:0 <= g-1\/0 <= -g-1\/0 <= -r\/0 <= r-2\/0 <= -w\/0 <= w-2)
 (q25:g <= 0/\0 <= g)
 (q26:0 <= r+i-w)
 (q28:0 <= -v\/0 <= r-2)
 (q29:0 <= -v\/0 <= -w)
 (q31:0 <= D+k-r+w\/0 <= D-k+r-w)
 (q33:0 <= 3-remY)
 (q36:0 <= feeY+remY)
 (q38:0 <= -v\/0 <= k-1+2*w\/0 <= 2*k-2-r+2*w)
 (q39:0 <= -v\/0 <= 1-2*w-k\/0 <= 2*k-2-r+2*w)
 (q41:0 <= D+u-z-a-2*g+w+r-4*xx0+e+yn\/0 <= D+u-g-H)
 (q42:0 <= z+a+2*g-w-r+4*xx0-e-yn-D-u\/0 <= z+a+g-w-r+4*xx0-e-yn-H)
 (q43:0 <= H+g-D-u\/0 <= H-g-z-a+w+r-4*xx0+e+yn)
 (q44:0 <= -1-(29200*i-36542*v+16200*k+16200*r-7400*e-2800*w-15425*g+4400*D-2200*m+11800*feeY))
 (extra46:0 <= (-4)-(e+u-z-remY)\/0 <= (e+u-z-remY)-(0))
 (extra47:0 <= (0)-(m-w)\/0 <= (m-w)-(2))
 (extra48:0 <= (0)-(r-e)\/0 <= (r-e)-(2))
 (extra49:0 <= (-2)-(u-z-remU)\/0 <= (u-z-remU)-(0))
 (extra50:0 <= (0)-(v)\/0 <= (v)-(1))
 (uiW:0 <= (-1)-(w)\/0 <= (w)-(0))
 (ukR:0 <= (-8)-(e+u-z-remY)\/0 <= (e+u-z-remY)-(-4))
 (uey:0 <= (-4)-(u-z-remU)\/0 <= (u-z-remU)-(-2))
 (extra54:0 <= (-2)-(m-w)\/0 <= (m-w)-(0))
 (extra55:0 <= (0)-(m)\/0 <= (m)-(1))
 (extra56:0 <= (0)-(t)\/0 <= (t)-(1))
 (extra57:0 <= (0)-(i)\/0 <= (i)-(1))
 (extra58:0 <= (0)-(xx0)\/0 <= (xx0)-(1))
 (extra59:0 <= (0)-(remU)\/0 <= (remU)-(1))
 (uig:0 <= (0)-(a)\/0 <= (a)-(1))
 (extra61:0 <= (0)-(w)\/0 <= (w)-(1))
 (extra62:0 <= (0)-(k)\/0 <= (k)-(1))
 (extra63:0 <= (-2)-(r-e)\/0 <= (r-e)-(0))
 (extra64:0 <= (0)-(u-z-remU)\/0 <= (u-z-remU)-(2))
 (extra65:0 <= (-1)-(D)\/0 <= (D)-(0))
 (extra66:0 <= (0)-(yn)\/0 <= (yn)-(1))
 (extra67:0 <= (0)-(e)\/0 <= (e)-(1))
 (uju:0 <= (6)-(m-w)\/0 <= (m-w)-(8))
 (extra72:0 <= (4)-(m-w)\/0 <= (m-w)-(6))
 (extra73:0 <= (-1)-(k)\/0 <= (k)-(0))
 (extra74:0 <= (-1)-(k-w)\/0 <= (k-w)-(0))
 (extra75:0 <= (0)-(r-w)\/0 <= (r-w)-(1))
 (extra76:0 <= (2)-(m-w)\/0 <= (m-w)-(4)):False:=by
 exact ugQ.sumFalse
  (jYF i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN)
  jNs
  (WD 34 (WD 22 (WD 28 (WD 37 (WD 39 (nJw 0x2ee170effef130eade69ee444b8112f62fcb6700cdae71e1475eddcfd280e791e3a912eb671d6bf2d82cf) (WD 31 (nD9 0xb5c2f15c2f99541a44b8912e0897b02ce1b2b9d9c7d6cae35e0f763f1f7f28972b55dae71d616702cf) (WD 31 (WD 27 (jI 2020368 0x2d70bc570be66b86912e244b8225eeb2b9d9c7d6cae35e0f763f1f7f28972859cb9c70b55d836f) (WD 40 (WD 41 (jI 2155535 0x1770b86e174a6b8688971112e044bc05bf38f4b907dd6fc75ecd1f7f244b96e172b38e16fb7836f) (WD 42 (nJw 0x5dc2e12133e49ae15ce3c850779112e044bc063d1d7b78066dd5fade5e79c79544f2912e53afbd59c7038f) (nE1 0xbb85c284cf94d70ae71e450779112e044bddd7da7ee31f5f675fedea719c158e71e5513ca44bad9c7038f))) (nW 0x41c773f0a5))) (jI 2151440 0x5970bc700bf29ae1a9aaf9225c112f7577cefb8f1373d9d77c6cf5b76bf242f544b9528deb9c7038f)))) (WD 26 (WD 38 (jI 2130959 0xb2e17de92068739e495ff095ffd2197dcce3f25dbf12edfbb5fc70970bd52bff6b85f38ebd834f) (nF2 0x15a291ee05c4aaa4f35527811c5c9a2be1a2bfc5527b83e7deac5e3562f76beb79714523ab457ecb53e7ac397552782cf)) (WD 27 (nE1 0xbb85d730e154afc695f8ee1702e17ea57f192be5739cfce78706f3b7fb85cb70baec870b49ec7db7034f) (nM2 0xbb85d64d70dcafe1225c089780a79099e68ebd9c0336300cdbb7fb85ca44bad9c709067e275f7834f)))) (WD 37 (WD 39 (nRD 0x162e178e98cf130eab671c79c70602ce4897044bd8bf2d9c0336b9c70a3af6ee7e94073bc0dd512e02febf2d82cf) (WD 43 (jI 2290962 0x65ae17e1b85fd0a9646ce3e1e71f01b57f1225f0225f98b00e851d7b08a541738f8a8ebd8c8d81d4fd70bf8a25f5d601d059f) (WD 31 (WD 44 (nEv 0x16b85f71042ace3e79c70aedc2897044bd84af0ddbdb76f1abbfba7fce38570bde133e512e561fb023e4af02cf) (WD 45 (nQ7 0x4ae6770a7bd92d44a3eb9c5f5c2a9ce655ef022792a9ce3a9d14a847d72e4a6202b957bc0e7) (WD 46 (nQz 0x5b85cbe201112f07e8ecce3c8e41f3a3ea59f04a378225e0b85c6fd1f78ebd81ff) (WD 38 (WD 40 (WD 47 (WD 48 (nQe 0x2d70b8657fa5e20148979170bc9fa3af73085fa3ba3fcbc71eb075912f1f39f09ce78912f071f) (jI 2290576 0xab85d5e202112f07e8e14b3c6967a52cf4671e08ebd9d3f00cd852cfcca370225e0b85cff47813f)) (WD 49 (nAp 0x57148e2351f2ae04b229e8432e25dbe4bb7e65dbf2e41f6380a2e41ee87eedfedbedd6453c719bc5229c09f99c7d976f82cf) (nHi 0x968a478b83ff2b4c2cb1ff024b71a5e3fdc83d670143c83ce87e5e3f34bc7c6edf8d8ffafbc386b5b808f818f038f))) (nW 0x41c773f0a5)) (WD 52 (jI 2155792 0x2ee172d35c29671c1fd1c1225c044bd6ce3c5720f85c83ee67e833f7b38e0dc2e3bafbd244b8b1d7b07df) (WD 48 (WD 53 (nBl 0x2e0399d038187) (nJq 0x36b85e3d7df335c32671e0dabe4225e044bfc8ebcece3eaaac221c04e5fd74c46c03807f99c7ec7dfa8897844f)) (nM2 0x2ee175a3c433d4b87f470d2ce02967c0b7e71e1475edd3fc0336fd4b86e1739549e30679e967044f))))))) (WD 31 (WD 45 (nQ7 0x4ae6770a7bd92d44a3eb9c5f5c2a9ce655ef022792a9ce3a9d14a847d72e4a6202b957bc0e7) (WD 46 (WD 40 (WD 41 (jI 2155918 0xb70b8be200489784e73a2e41f3a3f865f81f71e1b85c18ebd8112f012bfe7ce3c244bdc) (WD 38 (nM2 0x2ee17092bff3e201512f25c2ee3583cff474adb3e7fa39d8fc94c628978ce73f1739c047d12f038f) (nRJ 0x965c2f852bff7c4be2170be1f1006f10033c40df1d7b9f1233747fef805712f87918f879cf2d81bd2c4be5f880059f))) (nW 0x41c773f0a5)) (WD 38 (WD 47 (WD 48 (jI 1967374 0x2d70b86e17a5e202970bc9fa39c8978f73085fa3ba3fcbc71eb077f39f0ae178912f071f) (jI 2155410 0x5b85d7c40244bc512f0b85c39071e41d39070225ce25f06c5d9225c747e252c3907ce0de370b9b6afc13f)) (WD 49 (nEB 0x25c52386af7d2ae04a21970976f8976fc65dbe9720f3c8a78c70142e41ee87f76ff3c66f0a45384865e2671eb2edf059f) (nJq 0xae291c6c23e6d3094ce3ccce3c0991cd9c7f9c83ec70145c83dd0fe71f9b38f8aedfe98378bbc38932384af))) (WD 40 (WD 52 (WD 41 (jI 2151950 0xb2e178284cf2535c25739c1225c044bd03907dcbff6f2f563af63d13c2a25c2bafbc5ce3b8) (WD 42 (jI 2282511 0x162e1789099f24d70d739c4897044bc063d1d7b38066c6019b75beb797cd13ca89729d7deb9c7038f) (WD 32 JM (WD 32 (nKX 0x8841d7f81a0820f) (nJq 0xae291c71cde7a1495f71d351fc8671c0ce3f9c83f5c83dd7fc8a788e028bee3a9e77a8ce39bee3ba6ab838f))))) (WD 48 (WD 53 (nBl 0x2e0399d038187) (jI 2155535 0x56b85f184cfccd70eb9cf1225e0897dc8ebdd475e99c0472beba631b00e81dfa27ca897af38f038f)) (jI 2425873 0x32d42a7dd13cd5ea5f1f52f87425c2e41e0e41f73a979dfa3c30938cdd4bce8ffd151ca854f7865fe26bce7720f044f))) (nW 0x41c773f0a5))))) (nB4 0x165c2f1a667ca6b85738e3ce382039e4897044bdd5df3b1ffc4dcf675df1b3d6ddafbc27d512e54a3783ef))))) (WD 54 (jI 2229264 0xb170bd0a28acbd4648cbb08cbbd2108c57e5a67ca9384239a3af5cdfd280c10f8b85d5197769debb5f9682cf) (WD 26 (nMc 0x2d70bdc410b4afe2225c0897e04af12edfb0cbc55dfb95f84ce087d70ba8897b338e6c3f5c25782cf) (jI 1967121 0x2d70bdc410b4afe2225c0897e04af12edeb099cd87e9f42d1b97aedfd70ba8897b338e7099dc25782cf))))) (WD 37 (WD 27 (WD 40 (WD 45 (nNL 0x42f99dc1d204694b512555ef0d57bc098666e5f5c0ea738774446122790ea738ea7f14a87cc333ea4a63059f) (WD 46 (jI 2102542 0xb2e1787afbe93c409444be3112f82f75faa0efa5c83ee8fea59f0a51bdf7baf9c75ed2fd1f059f) (WD 38 (WD 48 (nQe 0x2d70b876afa5e20148978c89781fa3c9fa39d12f8f73085fa3ba3fcbc71eb077f39f0bf47095f) (nNL 0x22e291c1878be9b4c214ce3c3338f0193e7c94b3c74f4be160f90d4b3ce8ff7d7298ce382c9f3fbac1e059f)) (WD 52 (jI 2151697 0x5970bc3a44f4a6b84b9c70f38e05653c48970225eb47dfcae41f0b907dccfd067fda40f9512e6c75ed2ebef059f) (WD 48 (WD 53 (nBl 0x2e0399d038187) (nHc 0x2ee1705099e94d709738f0d9c7036af088970112f71c83e1720fb97fbafbc3a2baece38aa278a44b9b1d7b06df)) (nJy 0x5ae17077db928f1095d4b86ea5c0d60e1296702967ad387c1475edd3fe019b9a0cf060cf8aa59d7aa4e059f)))))) JN) (WD 40 (WD 41 (nB4 0x2cb85e3a44f94d70ae71c79c705653c912e089780b7c7dfd5c83e2e41f75ff1d7b7a40faa25da833f975f782cf) (WD 31 JO (WD 31 (WD 42 (jI 2286609 0x2ee1709099f24d70ae71e3671c1b57888970225e031e8ebd9c0336300cdbadf5bcbcd9c72a89e5225ca75f783ef) (WD 32 JM (WD 32 JP (nHi 0x4b4523c58e6f974295630ef39aae090ebc8ce3819c7bb907b79079d7fa453e270142cb1fabcef299c71fdc7040f)))) (nB4 0xb2e178d333e535c2b9c71e71c101cf244b8225eeaef9d8ffe26e7b37d8d8b3d6ddbfbc27d512e54a3783ef)))) JN)) (WD 28 (WD 26 (WD 38 (jI 2130959 0xb2e17de92068739e495ff095ffd2197dcce3f25dbf12edfbb5fc70970bd52bff6b85f38ebd834f) (jI 2155535 0x5dc2eb8f10d895e1a59c0a59f025eaa4f1865cee41f1720fbb5f833c370b969675f52e38ebd834f)) (WD 27 (nE1 0xbb85d730e154afc695f8ee1702e17ea57f192be5739cfce78706f3b7fb85cb70baec870b49ec7db7034f) (nM2 0xbb85d64d70dcafe1225c089780a79099e68ebd9c0336300cdbb7fb85ca44bad9c709067e275f7834f))) (WD 26 (WD 23 JQ (WD 23 (nE0 0x2ee17016f12bc596381963f55178c7cf2b06e7e0fc38379dbfdc2e5cb1d687ef36f7dad0e847c2702cf) (WD 23 (WD 38 (nFz 0x165c2f7a481439ce495fe12bff4865e047cbb7c4bb7ddaf80638970baa57fdae179c75ea944f8ae1782cf) (nE0 0x1770baea683444b8b6af036afe9a8f4a89e7577f8abbfddafa70e1b85cbb57ad1f7e71d7b747df82cf)) (WD 23 (nMc 0x5ae17b9ae1695fc444b8112fe2bbeb099de3278b06f76feb85d444bd99c736e7ab193c41f382cf) (WD 23 (WD 54 (nN 0x39f06d) (jI 2156048 0xbb85c5c0804b2edc0c4be0112fe5338e45611e0ac23dcaff44fa1b85c2c4be2f38f071d7b167d7039c7ac)) (nE0 0x5dc2eb8e70d89fe1a45c0a45fa81fc6d97961e73b65e773f70b969175f48e387f4b83785f1702cf)))))) (nMc 0x5ae17b9ae1695fc444b8112fe2bbeb099cdb9e9fd8d1cf5aedfd70ba8897b338e7193dc1f382cf))))) (WD 35 (WD 28 (WD 37 (WD 22 (WD 39 (nRD 0x2c5c2f1dffde261d5bcd3dc912e0897b17e5b38066d4671f1475eddcfd280e791e39a25c28975e71d6bf2d82cf) (WD 31 (jI 2016274 0xb5c2f15c2f99541a897144b80897f059c2595eece3eb157e2bc1eecfe3efde25c312e56abb5338fb16702cf) (WD 31 (WD 27 (nQp 0x5ae178ae17ccd70d44b8a25c044bfc595eece3eb157e2bc1eecfe3efde25c312e5167299c78b55d836f) (WD 40 (WD 41 (nE0 0xbb85c370ba535c3444b888970225e02df9c7a5c83eeb7e3af668fbf7225c244b96e172b38e16fb7836f) (WD 42 (nBj 0xbb85c24267c935c2b9c790a0ef2225c089780c7a3af6700cd8c0336eb7d6f2f3ce3caa278c8970912e53afbd59c7038f) (nBU 0x5dc2e14267ca6b85738f2283bc88970225eeebed3f718fafb3aff6f538ce0ac738f2a89e3225c244bad9c7038f))) (nW 0x41c773f0a5))) (nB4 0xb2e178e017e535c35355f244b8225eeaef9df71e26e7b37d8d8b3d6ddbfc90bcd12e144b9528deb9c7038f)))) (WD 27 (nB4 0xb2e178e017e535c35355f244b8225eeaef9df71ea8c9f1306fbb7f92179a25c28975e71c26e7b94a3782cf) (WD 41 (nB4 0x2cb85e3d7df94d70d6337c912e089780b7d4c3d5c83e2e41f75ff1d7b7bdd79a25c28975e71c2833f975f782cf) (WD 31 JO (WD 31 (WD 42 (nHi 0x16b85c3d7dd335c1541dc4225c044bc05bd9c7851d7b38066c6019b75beb797cc7df18897088972f5f7299c7038f) (nE1 0x2ee170bafbe535c34a0ef2225c0897bbafb3e71e1fb8c7d7d9d7fb7a9c67056e8fbf3225c244bad9c7038f)) (nB4 0xb2e178e017e535c35355f244b8225eeaef9df71e26e7b37d8d8b3d6ddbfc90bcd12e144b9528deb9c7038f)))))) (WD 26 (WD 38 (nFz 0x2cb85ef49028739c92bfc257fe90cbdcce3e4bb7c4bb7ddaf80638970b9a57f8a57fdae179c75e834f) (nE0 0x2ee175c7886c4af0d2ce052cf812f55278c32e7720f8b907ddafc19e1b85c74b3869675f52e38ebd834f)) (WD 27 (nBU 0x5dc2eb9870aa57e34afc770b8170bf52bf8c95f2b9ce7e73c38379dbfdc2e3b85c370baec870b49ec7db7034f) (nJw 0x5dc2eb26b86e57f0912e044bc053c84cf3475ece019b18066ddbfdc2e3225c244bad9c709067e275f7834f)))) (WD 22 (WD 37 (WD 39 (jI 2282512 0xb170bc718d7898756ecdd7244b8225ec5f96ce019b7475eddcfd280e75e539a25c28975e71d6bf2d82cf) (WD 43 (nHj 0xcb5c2fc370bfa152c8d9c7c3ce3e036afe244be044bf31601d0a3af6114a82e71f151d7b191b03a9fae17ef44be0a25f5d601d059f) (WD 31 (WD 44 (nEA 0x5ae17dc410ab38f9e71c2bb70a25c112f612bc376f6ddbc6aefee9ff38e15c2f784cf744b8512e561fb023e4af02cf) (WD 45 (nQ7 0x4ae6770a7bd92d44a3eb9c5f5c2a9ce655ef022792a9ce3a9d14a847d72e4a6202b957bc0e7) (WD 46 (nQz 0x5b85cbe201112f07e8ecce3c8e41f3a3ea59f04a378225e0b85c6fd1f78ebd81ff) (WD 38 (WD 40 (WD 47 (WD 48 (nQe 0x2d70b8657fa5e20148979170bc9fa3af73085fa3ba3fcbc71eb075912f1f39f09ce78912f071f) (jI 2290576 0xab85d5e202112f07e8e14b3c6967a52cf4671e08ebd9d3f00cd852cfcca370225e0b85cff47813f)) (WD 49 (nAp 0x57148e2351f2ae04b229e8432e25dbe4bb7e65dbf2e41f6380a2e41ee87eedfedbedd6453c719bc5229c09f99c7d976f82cf) (nHi 0x968a478b83ff2b4c2cb1ff024b71a5e3fdc83d670143c83ce87e5e3f34bc7c6edf8d8ffafbc386b5b808f818f038f))) JR) (WD 52 (jI 2155792 0xbb85cb4d70a59c707f47048970112f5b38f25c83ee5fe833f7b38e0dc2e3bafbce44b8244b8b1d7b07df) (WD 48 (WD 53 (nBl 0x2e0399d038187) (nE0 0x2b5c2f8c267e66b875ce78912f044bee475eea3af4ce02395f5d318d80740efd13e344bc2897af38f038f)) (nJw 0x1770bad1e219ea5c3fa386967014b3e05bf38f0a3af6e9fe019b7ea5c370b9caa4f1833cb4b386967044f))))))) (WD 31 (WD 45 (nQ7 0x4ae6770a7bd92d44a3eb9c5f5c2a9ce655ef022792a9ce3a9d14a847d72e4a6202b957bc0e7) (WD 46 (WD 40 (WD 41 (jI 2286606 0x5dc2e1257fe7c402a25e4b85dc720fbb9fa1b7c5918f7475ec512f2b9ceb3f47d512f038f) (WD 38 (nM2 0x2ee17092bff3e201512f25c2ee3583cff474adb3e7fa39d8fc94c628978ce73f1739c047d12f038f) (nRJ 0x965c2f852bff7c4be2170be1f1006f10033c40df1d7b9f1233747fef805712f87918f879cf2d81bd2c4be5f880059f))) (nW 0x41c773f0a5)) (WD 38 (WD 47 (WD 48 (jI 1967374 0x2d70b86e17a5e202970bc9fa39c8978f73085fa3ba3fcbc71eb077f39f0ae178912f071f) (jI 2155410 0x5b85d7c40244bc512f0b85c39071e41d39070225ce25f06c5d9225c747e252c3907ce0de370b9b6afc13f)) (WD 49 (nEB 0x25c52386af7d2ae04a21970976f8976fc65dbe9720f3c8a78c70142e41ee87f76ff3c66f0a45384865e2671eb2edf059f) (nJq 0xae291c6c23e6d3094ce3ccce3c0991cd9c7f9c83ec70145c83dd0fe71f9b38f8aedfe98378bbc38932384af))) (WD 40 (WD 52 (WD 41 (jI 2151696 0x5970bc284cf4a6b855ce70912e044bdc720f85c83ee67f6f2fac75ecf44f0d12e0a25c575f79738e071f) (WD 42 (jI 2282511 0x162e1789099f24d70d739c4897044bc063d1d7b78066dd5fade5f344f1a25c289729d7deb9c7038f) (WD 32 JM (WD 32 (nKX 0x8841d7f81a0820f) (nAz 0xae291c71cde7a1495f71d351fc8671c0ce3f9c83f5c83dd7fc8a788e028bee3a9e7798ce388ce39bee3ba6ab838f))))) (WD 48 (WD 53 JS (nE0 0x2b5c2f8c267e66b875ce78912f044bee475eea3af4ce02395f5d318d80740efd13e344bc2897af38f038f)) (nJ5 0xcb50a9f744f354ea5f99d4bf13425e3c83c0720ffba979ff478612719f52f3a3ff45472a153de197f8b5e72f20f0f20f044f))) JR)))) (nCo 0x5970bc6999f29ae15ce38f38e080e79225c112f7577cec7ff1373d9d77c6cf5b76bef09f344b8512e54a3783ef))))) (WD 54 (nQ8 0x162e17a1451597a8c9197611977a42118afcb4cf952708473475eb9bfa501821f170b9a32ec5197769debb5f9682cf) (WD 26 (nD9 0x5ae17dc410da57f8a25c112f612bc376f6ddbc6aefee4fe133c10fae179a25c28975e71c6c3f6e4af02cf) (nEv 0xb5c2fb8821b4aff144b8225ec25786ede584cf361fb3bb78ee5eddafae179a25c28975e71c7099ee4af02cf)))) (WD 37 (WD 27 (WD 45 (nNL 0x42f99dc1d204694b512555ef0d57bc098666e5f5c0ea738774446122790ea738ea7f14a87cc333ea4a63059f) (WD 46 (jI 2098447 0xb2e170f5f7a4f100a225e3112f05eebea83bcae41e1720f74bf52cf0a51bbef75e71d7a97e8f059f) (WD 38 (WD 48 (nQe 0x2d70b876afa5e20148978c89781fa3c9fa39d12f8f73085fa3ba3fcbc71eb077f39f0bf47095f) (nNL 0x22e291c1878be9b4c214ce3c3338f0193e7c94b3c74f4be160f90d4b3ce8ff7d7298ce382c9f3fbac1e059f)) (WD 52 (jI 2151697 0xb2e1787489e94d709738e1e71c0aca78912e044bd68fbfa5c83ee5fe833fed207c68970512e6c75ed2ebef059f) (WD 48 (WD 53 (nBl 0x2e0399d038187) (nE0 0x2b5c2f8c267e66b875ce78912f044bee475eeaab0c4e02397f5d318d80740efd13e344bc2897af38f038f)) (jI 2290961 0xb5c2e0efb7251e212ba970dd4b81ac1c252ce052cf5a70f828ebdba7fc03373419e0c19f0d4b382a59d7aa4e059f)))))) (WD 40 (WD 41 (nB4 0x5970bc7489f29ae15ce38f38e0aca79225c112f016f8fbfcb907dd6fc75ede903e68970a25da833f975f782cf) (WD 31 JO (WD 31 (WD 42 (jI 2282511 0x162e1789099f24d70d739c4897044bc063d1d7b78066dd5fade5f344f1a25c289729d7deb9c7038f) (WD 32 JM (WD 32 JP (nAz 0xae291c71cde7a1495f71d351fc8671c0ce3f9c83f5c83dd7fc8a788e028bee3a9e7798ce388ce39bee3ba6ab838f)))) (nCo 0x5970bc6999f29ae15ce38f38e080e79225c112f7577cec7ff1373d9d77c6cf5b76bef09f344b8512e54a3783ef)))) (nW 0x41c773f0a5))) (WD 26 (WD 23 JQ (WD 23 (nE1 0x1770b80b7895e2cb1c0cb1faa8bc63e79583738f9e3c1bced7ee171e58e1cb1d687ef36f7dad0e847c2702cf) (WD 23 (WD 38 (nFz 0x165c2f7a481439ce495fe12bff4865e057cbb7dd9f80638970b9a57f8a57fdae179c75ea944f8ae1782cf) (nE0 0x5dc2eba9a0d112e2dabc0dabfa6a3d2a27ad5dfeecfd3870dc2e3dabc3b57ad1f7e71d7b747df82cf)) (WD 23 (nD9 0x2d70bee6b86d2bfc512e0897babbe584cf7aef8d837ddafae179a25c28975e71c6dcf6b193e23e702cf) (WD 23 (WD 54 (nN 0x39f06d) (jI 2156048 0x2ee171702012cbb70312f8044bf94ce3955847b93fe89f4370b83897c0c4be2f38f071d7b167d7039c7ac)) (nE1 0x2ee175c7386c4ff0d22e0522fd40fe36cbcb0f39db2f3b9fb85c748b869175f48e387f4b83785f1702cf)))))) (nD9 0x2d70bee6b86d2bfc512e0897babbe584cf36e7b3aef8f3d6ddafae179a25c28975e71c7193ee3e702cf))))) (WD 26 (WD 54 (nN 0x39f06d) (WD 37 (WD 22 (WD 33 (WD 39 JT (WD 43 JU (WD 40 (WD 56 (WD 44 (WD 57 JV (WD 49 JW (nNH 0x35dc2fa8a964cb85fd0aac0444be044bf1580726c03831d7a10a541b735d78ebd188d81c7fa47736c03bcae17f1b85f013f8dae042f))) JX) (WD 57 JY (WD 49 JZ (nD9 0x5ae178bcefce78162570a25c112f1671d39c70f9ddbe771da9ce77f38fc09ffcfc6ed73c4bdb4dd034f)))) Ja))) (WD 39 JT (WD 43 JU (WD 40 (WD 56 (WD 44 (WD 57 JV (WD 49 JW (nNI 0x6bb85f5152c9970bfa155808897c0897e2b00e4d807063af4214a836e6baf1d7a311b038ff48ee6d807795c2fe370be01ff1b5c38dae042f))) JX) (WD 57 JY (WD 49 JZ (nEv 0x16b85e2f3bf39e05895c2897044bc59c74e71c3e776f9dc76a739dfce3f027ff3f1bb5c712f1c4bdb4dd034f)))) Ja)))) (WD 33 (WD 40 (WD 52 (WD 56 (WD 60 (jI 2422032 0x4bb85e0d1945a3e8630bc400bc40aadd30ca720fc2720fdc4fe6b80e6780747887d8c1ca778806a3af73a72c1059f) Jb) Jc) Jd) Je) (WD 40 (WD 52 (WD 56 (WD 60 (nHo 0x9770bc1a328b47d0c6178801788155ba6194e41f84e41fb89fcd701ccf00e8f10fb183946f100378806a3af73a72c1059f) Jb) Jc) Jd) Je))) (WD 28 (WD 38 (WD 23 JQ (WD 23 Jf (WD 23 (jI 2155917 0xb70b88a59f078802dc2e7be7e03e7e395f4affbc89702e172112f063af627cfd7) (WD 23 (nFw 0x55c2e8e41c1e201112f1225e0b85e044b94aff34fae07cfced7889705c2f5b1749a2b817f) (WD 23 (jI 2155917 0x2dc2e2671e078802dc2e7fcfe07cfe395f4affbc89702e172112f063af627cfd7) (jI 2155916 0x2dc2e23907c1e200b70b97f3f8e7fcc7f3c89702e172112f063af627cfd7)))))) (WD 23 JQ (WD 23 Jf (WD 23 (jI 2291217 0x16b85c5bc4016b85c0d2cf00a59f854b3c1d2cfe2d2cf1fc83c0f20f395fe57f9f946e0570b91225e0d1d7b17907ae) (WD 23 (WD 39 (nI 0x84ec0c82e) (nB3 0x5ae17960de2f10148979912f15c2e2225c089790897344bea225c444ba9f3f760de29f5dd9fabbf35c2e057f62e834f)) (WD 23 (jI 2156049 0x1770b8bf1005dc2e059c7019c782671c1b38fc5671c7b907c1720fb95fd2bfefa25e06e1722897838ebd8bc83ae) (WD 55 (WD 39 (nFA 0x2101e283aef7f411d2e) (nAp 0x2b8a47bb4c25946f3338f12967119c70338f219c73671f519c714a3752d4f7c1bf17787727ec1be07fecebce291c0afc1ac834f)) (nBU 0x1770ba5b57e3e202512f0fe8e1225c0897888971c4be5225ce95ff712bc22579c9fa25e047f70b80afc75ed632702ef)))))))) (WD 38 (WD 23 JQ (WD 23 (nQf 0x2ae170095f1912f324b7415df3351f01f3f395f833ef112e0496e8225e16e7a278817) (WD 23 (nQf 0x2ae1721f3f03c402ae174112f3306f01f3f395f95fef112e05c2e8225e193fa21c1f7) (WD 23 (jI 1967246 0xab85d0f9f83c4055c2f044bca57f9b06f03e7e76bc44b82e178225e327f49e77817f) (WD 23 (nQf 0x2ae172112f03c402ae174112f33e7f02d4f395f95fef112e05c2e8225e193fa21c1f7) (nQf 0x2ae1723e7f03c402ae174112f12d4f1912f397f3b5ef112e05c2e8225e193fa23e7f7)))))) (WD 40 (WD 64 (jI 2098319 0x96291d6d308a967c4ce3c060de14b3c82bbcec23c176fce078ce3ceb07eb90794523d307c81af) (nAB 0x2ee175f88054e1c689786bbf0eb0606b0796b063d60faeb061270ca95ff75e878aa61dc0fd9d605fe12b96e17015f67ad834f)) (WD 23 JQ (WD 23 Jf (WD 23 (jI 2290962 0x16b85cb78804912f05fa3834b3c052cfc54b3c3a59fcb4b3cfe41e0f20f395fcaff6c8978728dc15c2eaa3af65e41e05df) (WD 23 (nD5 0xb5c2f25a9c5e205ae171112e044bc844b9a25f5112e244bd657fbb90714faeedfd70b811f225e727f55a2b82ef) (WD 23 (nF1 0xbb85cbf100944bc1fd1c1671c0ce3c2671c3671f959c73dc83e1720fb95fa57ff6897868978370bab1d7b2f20e05df) (nD5 0xb5c2f2f9fc5e205ae1711dae076bc876b9bb5f51dae244bd657fb912f76fe18fc570b811f225e727f5570b82ef))))))))))) (WD 27 (WD 39 (nI 0x84ec0c834) (WD 37 (WD 33 (WD 40 (WD 43 (nB4 0xb2e178adb3e73c0ae0f8912e08978b38e3671fae71c6b6cfbb5386d4e757e5a9f7063ae25eb8ebd836f) (WD 56 (WD 44 (WD 57 Jg (WD 22 (WD 49 Jh (nNH 0x55a291f023ef7825096c44671e0671f1742927a1483a16058f29efa16033a4c38ff4da26f429797bc1228a47dce86976984b15af036f)) Ji)) Jj) (WD 57 Jk (WD 49 Jl (nD9 0x16b85e2f3bf39e05895c2897044bc59c74e71c3e776b51f8da9ce7ff38fc09ffcfc6ed73c4bd74dd036f))))) Jm) (WD 40 (WD 43 (nCo 0x2cb85e2b6cf9cf02b83e244b8225e2ce38d9c7eb9c71adb3eed4e1b539d5f96a7dc18e78978e25eb8ebd836f) (WD 56 (WD 44 (WD 57 Jg (WD 22 (WD 49 Jh (nNI 0xab4523e047def04a12d888ce3c0ce3e2e8524f4290742c0b1e53df42c06749871fe9b44de852f2f78245148fb9d0d1ed30876984b15af036f)) Ji)) Jj) (WD 57 Jk (WD 49 Jl (nEv 0x5ae178bcefce78162570a25c112f1671d39c70f9ddad47e36a739ffce3f027ff3f1bb5c712f1c4bd74dd036f))))) Jm)) (nB3 0x5ae17960de2f10148979912f15c2e2225c089790897344bea225c444ba9f3f760de29f5dd9fabbf35c2e04ff62e836f))) (WD 39 (nI 0x84ec0c834) (WD 37 (WD 33 (WD 31 (WD 43 (jI 2151440 0x165c2f15b67ce7815c1f1225c112f1671c6ce3f5ce38d6d9e03fed4e753e5a9f7063ae25e38ebd83ef) (WD 56 (WD 44 (WD 57 Jn (WD 22 (WD 49 Jo (nNH 0x35dc2fa8a964cb85fd0aac0444be044bf1580726c03831d7a10a541b735d7a06e088d81c8fa47736c03bcae17f1b85f013f8dae042f)) Jp)) (WD 60 (jI 2229776 0x4b2e1782d2404d70be09fa3c01e200478817dc83ee1ff26b80ed2405d70be69d84071e20071d7b1e3c420ce5834) Jq)) (WD 60 (jI 2156046 0xbb85c5b3c02ff470089782897cfb907dc3fece3a1b85c3ae17cb44bc1c75ec7752f839c7b4) Jr))) (WD 31 (WD 40 (WD 41 (WD 56 (WD 60 (nJy 0x9770bc14c386cf1002f102db907e1720fdc4fe6b80e6781d8ebdc6e73c378803bc400ff478f9cb1850201069f) Js) Jt) Ju) Jv) (nA0 0x4b4523c7907f95a615738f1e71e09efbc99c70671e2671c6671fab38e1251bddce7f141accc946f37d70ddafcf7df6b3af83ef))) (WD 31 (WD 43 (nB4 0x5970bc56d9f39e05707c4897044bc59c71b38fd738e35b6780ffb539d4f96a7dc18e78978e25e38ebd83ef) (WD 56 (WD 44 (WD 57 Jn (WD 22 (WD 49 Jo (nNI 0x6bb85f5152c9970bfa155808897c0897e2b00e4d807063af4214a836e6baf40dc111b0391f48ee6d807795c2fe370be01ff1b5c38dae042f)) Jp)) (WD 60 (jI 2291217 0x45dc2f02d240a6b85f83fa3c03c4005e204fb907ee1ff9ae01da4815d70bf37b080378800de20038ebdc78f10c19cb074) Jq)) (WD 60 (jI 2156047 0x1770b8b67805fe8e0112f0512f9f720fb87fd9c74370b875c2f8e8978344bc1c75ec7752f839c7b4) Jr))) (WD 31 (WD 40 (WD 41 (WD 56 (WD 60 (jI 2290961 0x12ee17829870d9e2005e205b720fc2e41fb89fcd701ccf03b1d7b8dce786f100378801bc400ff478f9cb1850201069f) Js) Jt) Ju) Jv) (nA0 0x4b4523c7907f95a615738f1e71e09efbc99c70671e2671c6671fab38e1251bddce7f141accc946f37d70ddafcf7df6b3af83ef)))) (nAB 0x5dc2ebf100a8978d12f0dc2e1225c0897888971c4be5225c244ba5b17679a7b1c4a5bb3f4aff9dc2e027f8378512f034f)))))))
  ⟨⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,q3⟩⟩,⟨⟨q4,q5⟩,⟨q6,q7⟩⟩⟩,⟨⟨⟨q8,q9⟩,⟨q10,q12⟩⟩,⟨⟨q13,q14⟩,⟨q15,q16⟩⟩⟩⟩,⟨⟨⟨⟨q17,q18⟩,⟨q19,q20⟩⟩,⟨⟨q21,q22⟩,⟨q23,q24⟩⟩⟩,⟨⟨⟨q25,q26⟩,⟨q28,q29⟩⟩,⟨⟨q31,q33⟩,⟨q36,q38⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨q39,q41⟩,⟨q42,q43⟩⟩,⟨⟨q44,extra46⟩,⟨extra47,extra48⟩⟩⟩,⟨⟨⟨extra49,extra50⟩,⟨uiW,ukR⟩⟩,⟨⟨uey,extra54⟩,⟨extra55,extra56⟩⟩⟩⟩,⟨⟨⟨⟨extra57,extra58⟩,⟨extra59,uig⟩⟩,⟨⟨extra61,extra62⟩,⟨extra63,extra64⟩⟩⟩,⟨⟨⟨extra65,extra66⟩,⟨extra67,uju⟩⟩,⟨⟨extra72,extra73⟩,⟨extra74,⟨extra75,extra76⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDyC {i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN:ℤ}
 (q0:0 <= i)
 (q1:0 <= i-b)
 (q2:0 <= b)
 (q3:0 <= v)
 (q4:0 <= 1-i-v)
 (q5:0 <= e)
 (q6:0 <= 1-e)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q14:0 <= xx0)
 (q16:0 <= 1-yn)
 (q17:r <= t+2*xx0/\t+2*xx0 <= r)
 (q18:a+m <= 2*t+yn/\2*t+yn <= a+m)
 (q19:u <= z+k-r+w/\z+k-r+w <= u)
 (q20:0 <= D+remU)
 (q22:0 <= 1-remU)
 (q25:0 <= g-16)
 (q26:z <= 0/\0 <= z)
 (q27:0 <= -v\/0 <= e-1)
 (q28:0 <= r-g)
 (q29:0 <= w+r-2*g\/0 <= r+i-2*g)
 (q33:0 <= 2*r+i-w)
 (q35:0 <= 3-remY)
 (q38:0 <= feeY+remY)
 (q40:0 <= H+xx0+1)
 (q41:0 <= D+u-z-a-2*g+w+r-4*xx0+e+yn\/0 <= D+u-g-H)
 (q42:0 <= z+a+2*g-w-r+4*xx0-e-yn-D-u\/0 <= z+a+g-w-r+4*xx0-e-yn-H)
 (q44:0 <= -1-(29200*i-36542*v+16200*k+16200*r-7400*e-2800*w-15425*g+4400*D-2200*m+11800*feeY))
 (extra45:0 <= (4)-(e+u-z-remY)\/0 <= (e+u-z-remY)-(8))
 (extra46:0 <= (0)-(r-w)\/0 <= (r-w)-(1))
 (extra47:0 <= (0)-(i)\/0 <= (i)-(1))
 (extra48:0 <= (-1)-(D)\/0 <= (D)-(0))
 (extra49:0 <= (0)-(e)\/0 <= (e)-(1))
 (extra50:0 <= (-1)-(w-g)\/0 <= (w-g)-(0))
 (uiW:0 <= (0)-(e+u-z-remY)\/0 <= (e+u-z-remY)-(4))
 (ukR:0 <= (0)-(u-z-remU)\/0 <= (u-z-remU)-(2))
 (uey:0 <= (0)-(2*k-w)\/0 <= (2*k-w)-(1))
 (extra54:0 <= (0)-(v)\/0 <= (v)-(1))
 (extra55:0 <= (1)-(xx0)\/0 <= (xx0)-(2))
 (extra56:0 <= (4)-(u-z-remU)\/0 <= (u-z-remU)-(6))
 (extra57:0 <= (8)-(e+u-z-remY)\/0 <= (e+u-z-remY)-(12))
 (extra58:0 <= (2)-(xx0)\/0 <= (xx0)-(3))
 (uig:0 <= (8)-(u-z-remU)\/0 <= (u-z-remU)-(10)):False:=by
 exact ugQ.sumFalse
  (jYF i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN)
  jNt
  (WD 25 (WD 20 (WD 28 (WD 29 (WD 26 (nD9 0x1d70bc6133ee9fc1ce38738e0e738912e0897a170bd706e183b315c2f793f76f0d13c68975b137828f) (nBH 0x8beef86291e3c83f9f77c2c9494991c4ce38338f11eee33ddc2e41f335bc6e0285c83ef27c9c30acebcfddf0e71e97813828f)) (WD 30 (WD 31 (WD 32 (WD 26 (nEr 0x1ee171b85ecad61671c59c70225c8897044be23ef7040463ef318fddffa89ea0f9a912f7611828f) (nF4 0x65a4fe15c2fc63af79a4fe1f9b2440b6244be0897e2293e3293e1475ee51d7b3380a77fe030ca29503946c749fc312fd29b6e828f)) (WD 33 (WD 34 (WD 35 (WD 26 (nEr 0xf70b8dc2f65cf0b6ae2ce38144e444b8225f125b8a89ea2108d13e21f3bbbf063c08f912f7643828f) (nMT 0xaa4f8dc2e370bca93e301f0b6ae45139112e089790a4e62938c96e2cbba8842344f887ceeefdb57023ea4f8a25f33af828f)) (jI 646 0x1f3d58807f)) (WD 36 (WD 26 (nE1 0x9d70be3869b738f0e71e168ac28978225f423af454feee8ebd33808edfd52c1d6b617435ea25eb878b828f) (nDM 0x12d27e12e17c51e34d27e73655c512f044be2293c6527848ebd13e9ddc8ebd33808edffe6c19292e34275ed27e1897d2cfbb828f)) (WD 37 (WD 26 (jI 2151440 0x1cb85e25c2fb56b0738e1ce38112e244b8225eaa27adc83eed7e3af6247df51f3b512eb2e17828f) (nAb 0xb49f0970bc4fd1f349f0eca8e897044bc45271949c68475b907ddafc75ec7f465cb1a625e3a4f8625e93187828f)) (WD 38 (WD 26 (WD 39 (nQp 0x3ae17edcf064b7c4ce3c289c512e0225f8496f184cf7496f33e73b1f5f4f34212ae1780ff8975ac87828f) (jI 1414 0x73cdf3005c)) (jI 906 0x301e9f42200cf)) (nBU 0xf70b8570bf65cf10a271112e044bc56438ec870c96e14afcf25b8c3e73b3fb21f88842b4afcb70b963ef032f))))) (nB3 0x75c2e370bececb0912f1225e0b85c844b8112f2112e2897c444b8b6af798022dabde0fd9d71225e6c7fcd70b838f))) (WD 26 (jI 1836048 0x7b85c6fa7b2e790a272225c112f892dc52bf5108464b730f9de0fb38ea0c79912f7643828f) (nCn 0x5a4f8570bc64b7e693e1407d45138912e089788a4e32938525bcc3be32108525bcc7ce78ffb571d27c312f4a75f828f))) (WD 34 (WD 26 (nEr 0x1ee171be9ecb9e1671c59c70289c8897044be24b714afd4421192dddff831ee1f3b912f7643828f) (nCn 0x1693e15c2f18f1f10c79e93e1edf1108e244b8225e22938ca4e1478f7030851e3ddffe5dce5273d27c312f4a61f828f)) (WD 26 (nE1 0x275c2f8e1a6dce3c39c785a2b0a25e0897d1918854fee6a9673c8c4effeb5b3d11ec7a1a2a25eb4d70828f) (nDM 0x25a4fc25c2f8a3c69a4fce6cab8a25e0897c45278ca4f091e213e9dcdf367323c4effc94977e17ec542755a4fc312fa6e80028f))))) (WD 31 (WD 37 (WD 26 (nEr 0xf70b8b0d2bd0d3b38e2ce389a2a244b8225f0c8c0d3faffee8cd88edfea59023ead69912f64d5028f) (jI 2560789 0x105a8bf8b0f97961f2fb1845eea2fe336d61083388419c6278e292170921791517cca8be38fff1d6d7803f8e61f2b8c3eedfb3a9d815f517f189e38197)) (WD 40 (WD 18 (nG 0x82484a) (WD 41 (WD 26 (WD 29 (WD 42 (jI 534026 0x207058c42ac34ebffc4ecf4a228) (jI 1414 0x73c7f0a192)) (nE1 0x275c2f8e1a6dce3c39c785a2b0a25e0897d1918854fee6a9673c8c47447b78bfd0d06b5b1a25eb4d70828f)) (jI 1418 0x1200f37c08200d2)) (nBU 0xf70b8570bf65cf10a271112e044bc56438ec870c96e14afcf25b8c3e73adfb21f8dc2e51085695fae3ef032f))) (WD 26 (nD9 0xeb85e38692ba1abe71c39c70b4542897044bd19180a9fd9aa599ea378d11ebb1fad680dfa25d69aa028f) (jI 2286357 0x4aa4f8a291e4a63fad60fb527c4cac1ce3c738f1dc9c59c70ce3c85273149c486af2793fb4f6cddb96665603763f72701bea4f81a7)))) (WD 26 (nMc 0xbdc2f1b65aa29514a962102d2225e0897e23af0a9a17aac223809e1fb38f50202644bee96e028f) (jI 2560788 0x105a8bf8b0f97961f2fb1845eea2fe336d6589e38a485c2485e4545f32a2f8e3ffc75b5e6cea76fd6d6ce1dadbc3e1067009f517f189e38197)))) (nEA 0x75c2f15c2fb60fd1473851ce14238512e08978a1be186ff186f876fe14a5f3417b3dbf8e46a79be8474ae17828f)) (WD 26 (jI 2560789 0x105a8bf8b0f97961f2fb1845eea2fe336d61083388419c6278e292170921791517cca8be38fff1d6d79b3a9dbc7ff9e1dadbcbe3db71a8bf8197) (jI 2560789 0x105a8bf8b0f97961f2fb1845eea2fe336d61083388419c6278e292170921791517cca8be38fff1d6d79b3a9dbc7ff9e1dadbcbe3db7189e38197)))
  ⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,⟨q3,q4⟩⟩⟩,⟨⟨q5,q6⟩,⟨q9,⟨q10,q14⟩⟩⟩⟩,⟨⟨⟨q16,q17⟩,⟨q18,⟨q19,q20⟩⟩⟩,⟨⟨q22,⟨q25,q26⟩⟩,⟨q27,⟨q28,q29⟩⟩⟩⟩⟩,⟨⟨⟨⟨q33,q35⟩,⟨q38,⟨q40,q41⟩⟩⟩,⟨⟨q42,⟨q44,extra45⟩⟩,⟨extra46,⟨extra47,extra48⟩⟩⟩⟩,⟨⟨⟨extra49,extra50⟩,⟨uiW,⟨ukR,uey⟩⟩⟩,⟨⟨extra54,⟨extra55,extra56⟩⟩,⟨extra57,⟨extra58,uig⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDyD {i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN:ℤ}
 (q0:0 <= i)
 (q1:0 <= i-b)
 (q2:0 <= b)
 (q3:0 <= v)
 (q4:0 <= 1-i-v)
 (q5:0 <= e)
 (q6:0 <= 1-e)
 (q7:0 <= r)
 (q8:0 <= k+i)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q11:0 <= z)
 (q12:0 <= m+i)
 (q14:0 <= xx0)
 (q16:0 <= 1-yn)
 (q17:r <= t+2*xx0/\t+2*xx0 <= r)
 (q18:a+m <= 2*t+yn/\2*t+yn <= a+m)
 (q19:u <= z+k-r+w/\z+k-r+w <= u)
 (q25:0 <= g-16)
 (q26:z <= 0/\0 <= z)
 (q27:0 <= -v\/0 <= e-1)
 (q28:k <= r-w/\r-w <= k)
 (q29:0 <= r+i+D-g)
 (q30:0 <= n-1)
 (q31:0 <= n-a-2*g+w+r\/0 <= 2*n-2*g+r+i)
 (q32:u <= 0/\0 <= u)
 (q33:0 <= -v\/0 <= r-2)
 (q34:0 <= remY)
 (q35:0 <= 3-remY)
 (q37:0 <= 3-remN)
 (q39:0 <= u-1\/0 <= -u-1\/0 <= feeY+remN-n)
 (q40:0 <= H+xx0+1)
 (q41:0 <= D+u-z-a-2*g+w+r-4*xx0+e+yn\/0 <= D+u-g-H)
 (q44:0 <= -1-(29200*i-36542*v+16200*k+16200*r-7400*e-2800*w-15425*g+4400*D-2200*m+11800*feeY))
 (extra45:0 <= (0)-(i)\/0 <= (i)-(1))
 (extra47:0 <= (-2)-(r-e)\/0 <= (r-e)-(0))
 (extra48:0 <= (0)-(m-w)\/0 <= (m-w)-(2))
 (extra49:0 <= (0)-(e+u-z-remY)\/0 <= (e+u-z-remY)-(4))
 (extra50:0 <= (0)-(r-e)\/0 <= (r-e)-(2))
 (ukR:0 <= (0)-(w)\/0 <= (w)-(1))
 (uey:0 <= (-2)-(H)\/0 <= (H)-(0))
 (extra54:0 <= (12)-(e+n-remN)\/0 <= (e+n-remN)-(16))
 (extra55:0 <= (-2)-(m-w)\/0 <= (m-w)-(0))
 (extra56:0 <= (0)-(t)\/0 <= (t)-(1))
 (extra57:0 <= (0)-(xx0)\/0 <= (xx0)-(1))
 (extra58:0 <= (-1)-(k-w)\/0 <= (k-w)-(0))
 (extra59:0 <= (0)-(e)\/0 <= (e)-(1))
 (uig:0 <= (2)-(r-e)\/0 <= (r-e)-(4))
 (extra61:0 <= (16)-(g)\/0 <= (g)-(32))
 (extra63:0 <= (28)-(e+n-remN)\/0 <= (e+n-remN)-(32))
 (extra64:0 <= (32)-(g)\/0 <= (g)-(48))
 (extra65:0 <= (-1)-(H)\/0 <= (H)-(0))
 (extra66:0 <= (-1)-(k)\/0 <= (k)-(0))
 (extra67:0 <= (-4)-(m-w)\/0 <= (m-w)-(-2))
 (extra69:0 <= (-1)-(2*k-w)\/0 <= (2*k-w)-(0)):False:=by
 exact ugQ.sumFalse
  (jYF i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN)
  jNu
  (WD 24 (WD 32 (WD 30 (jI 644 0x14f9607b) (WD 30 (jI 1540 0xe63d9ffc) (nEA 0x75c2fbdab8f6ae55cf0625e144b8225e2ce38738fd5643c525bd570bd48421496f31f39dffc4bc6b85f72bf030f))) (WD 30 (jI 644 0x14f9607b) (WD 30 (jI 1540 0xe63d9ffc) (nEy 0xcd12fcee17dd12fccaac0caac15bc64c897c112fc8897c512fd6c03863af442950dce7de81b8446c1e0fa25f9dc2fdc6d7030f)))) (WD 30 (jI 644 0x14f9607b) (WD 30 (jI 1540 0xe63d9ffc) (WD 32 (nEA 0xeb85e03fddae5a1b0625e144b8225e2ce38738fd738e1f3b8d06615c2f3a6e8fcee3a3c9dffc4bc6b85f770b030f) (WD 34 (WD 41 (WD 42 (jI 2020373 0x38978e57fdd12ff7fdc089788896044b888963545f18978489615077b9188541ddd7fae7b8f39db594e712f1ae17da57f830f) (WD 20 (WD 43 (nAp 0xc44bcfafbdc44bd8fd1db0378d4b3c0225c94b3dd4b3e683bdd9fce838a51b8deebe81f3988979970bdbafbbc75e828f) (WD 44 (WD 40 (nI 0x850c3e858) (WD 45 (WD 46 (nAc 0x72e17bc4bcf70b28c186897044bc48970912fd512e1626fdfd80c589bee9ff9ce16e8bcc4bd7989738978cb85f770b030f) (nMu 0x6fb3617225fb08541a0e3a6225f0225f90897c512fea225f1475eea3af5d3fa1d8448358efb011225fdaf6a8c897e6b85fb6cd8030f)) (nAb 0x3c843de25e6d159995da6897044bc48970912fd512e94587c94e5dd2f928ddd89be312f00ff8978cb85f6908778ebd828f))) (WD 36 (nAz 0x8cce3cf83fdcce3d860dd97f311963f14b3f54b3dd5fcbc78b2c79ab5bc8ce39895f999c79c523db83fbb07c828f) (nCn 0x38978e57fde25e6c7f9bfdc3cb181963cb2c67cb186646d9918e64674ff517ebce74c32cf12f1ae17da57fbc22d828f)))) (WD 47 (nLZ 0x154f17c59890d4) (WD 40 (nQ1 0x83671f8e291ef289c3ce3c124501ce3c1671c0ce3c2671c7671c14a37a60d6634a378ed6f6e87edd176e71e7e71e1c523d68a473afa6051f) (nQ1 0x878a47bca270f38f049140738f059c70338f099c7059c7e5671c14a37a60d6634a378ed6f6e87edd176e71e7e71e1c523d68a473afa6051f))))) (WD 35 (nN 0x3c5047) (WD 48 (WD 26 (nJq 0x4057cce3c0a59e8671c0ce3c8671c59c7d4671c528dd5837dd28dcd0fddcffc0996c523dc00fcc523bc1ac834f) (jI 2155796 0x83ce3d3289c3ce3c3ce3c1671c0ce3c2671c1ce3c5671c14a379783fe383598d28de3fae1b9ffc0995b148f8e71e1c523cf675f069f)) (WD 49 (WD 20 (jI 2286869 0x1079c787675fbca270f38f0f38f059c70338f099c70738f159c704946f3a197e5251bdd0fdba2f0b98b3bf09c3ce3c34523d6b3af9d06b3051f) (jI 2286613 0x10f38f1d9d7e03fca271e71e3ce3c2ce38338f1338e1ce3cace384946f941accd22d312398dcffb745e2e62c81ffce3c68a47dacebee865f828f)) (WD 50 (nRJ 0x95ce3c0a59ca671c0ce3c2671c1338fcace3824a3794c1bf1a0d66388c4c2c751b9dfa04ca14523f6801fa5148f079f) (WD 20 (WD 36 (jI 1881106 0x7b85fa897c092dd1a8035111a80ea329a80b619d6c32e7fd8300dfeee0b9cf1ea47b85f6b85de289828f) (WD 37 (WD 38 (WD 39 (nHc 0x7b85cd44bc0fd1ca72d40e5ac272d4172d795cb54d274ee6fe1832bb0c8aa0e82e739370b96b858f1d7b051f) (nKA 0x1b092c03b5f027022f)) (jI 2151446 0x436ee8e291e2ddd592d8c0a59e8ddd2e71c0671f2ce3856506b9c70a51bf528de6cb139bf48a00bfa46cc5bba96ee8e291f68a4778359828f)) (nW 0x9a21e0fe5))) (WD 26 (WD 36 (jI 2151694 0x10f148f699c7c1837614b3ed52cfb9ffa451bce382bab70ebcc78a479d83e6345239cd46051f) (WD 40 (nEA 0x1dd5b9ae17ec4bc17a155d580bab657563dd5833d22f39ce88b62e5a39df183009fdd5bbbaf96b85eefdc6770b030f) (nQ1 0x21e291ef289c3ce3c3ce3c1671c0ce3c2671c1671f959c70528ded7c9b8726339df92289e71e4b745cb9c787148f3c1acc68a473afa6051f))) (WD 38 (nI 0x84cc0c834) (nBH 0x10f38f1c523df38f352cea671c19c7899c70e71e5671c2946f983599a51bced6f6e6fc914017f6e8bde71e38a47da291dd7d3028f))))))))) (WD 51 (WD 40 (WD 38 (WD 41 (nNI 0x21d442f3ca81eea8bedaa3520419e2a88502a2172a8851c75e84833c3510a3dea73b587376bf4fdfc66e879c920fb338f1c523ad9503830f) (WD 53 (jI 529419 0x5d5146316358cc4733e503bf04cf) (WD 48 (jI 2290706 0x3a59fec89799fa3aa967814b3f2a59e7a59e7e41e3475edcefca374ab106ae170ce83e69c3cf00cd9912f1ae1703cf) (nDN 0x1d2cfe6b85ce44bccfd1d54b3c0a59f952cf3d2cf3db031a3af6e77e51ba4183007fce83e6f86cee9c19912f1ae175970b030f)))) (WD 52 (nF4 0x61bc27e742a7bf84f3274c6c54c06f09c1e13c4f09cef09c2e9c1bf42d0c0291ba706e6fd6b7b02ffe13c73e85df84f1d0a9f6a153830f) (nAc 0x644bf32e17bf07da30602bbc4897044bc48972abbc28973c32c71d7b73fe946f02ff12f1b06cfd38338978cb85f770b030f))) (nG 0x850866)) (WD 35 (nN 0x3c5047) (WD 54 (WD 52 (WD 41 (nKf 0x11c0d220f02e0f8239bfd55a130) (WD 48 (nAB 0x100ff897cd8bf2912f044be244bc2897f544bc28ebd1380864281d1d7ae6fd3ebe312f955887ab85fb8daeac4be35c2f83cf) (WD 49 (nF4 0x33fdb96f12fcd0c494897c112fc4897c2897faa25f0eed23b2b963feac7bb48e6fd1cc0625f8e7d0b1a550c0ffc4bf1ae17f6fb72830f) (WD 50 (nBV 0x13e25f1b17e2912f0225f0912f0512fe544bc1475e948501d1d7ae6fe83590c4be0ab10c2b85fdc6d7427010712f86b85f079f) (nF4 0x63d0a9efe13cc9d31d3c270784f13c270bc27eaf09c2e9c19f42d2c0291ba706e6fd6b7b1f09e12a6003beca57af84f1d0a9f6a153830f))))) (WD 38 (WD 36 (WD 41 (jI 2413584 0x3c0337741917aeb4540f515e1ea2bd23af6e6fce18d9deef31897809fba70756da6e68973c4bc6170bed00cd830f) (jI 2290704 0x13d6213f5de7537e6537e4bfdd1c75eee6fd6370e55d9144be027e1835244bc7d68a9a25f1dc2f5ab10030f)) (WD 41 (nHn 0x78066ee44bdaeb454fd4500f51597a8a0bd4575f514b23af6e6ff3810d0d4d8912f013f74e0eadb4dcf8f91c8978d70bad00cd830f) (WD 48 (jI 2286866 0x1e897a2fd181fa384fd1827e8f95fa31c95ff1a3af6e6fe60d86577f8512f16b1036e172570b0e019b1a25e1dc2e079f) (nAc 0xe5c2f7e0fb95de244b8225e244b84897e6aef0a25cf0cb1c75edcffa51bc625e518300cfb06c3d38338978cb85f770b030f)))) (nAc 0xe5c2f7e0fb460c05778912e08978912e1225f9abbc28973c32c71d7b73fe946f189780cfb06cfd38338978cb85f770b030f))) (WD 36 (jI 2422031 0x872291e7671e318371848a2ae8cc56b0e6e6ff4b3c5671ee99c706b5b835ea2c6ce3c32291eb8a46061f) (WD 38 (WD 39 (nAB 0x3dc2e744bcdfa3983061ca9a04a9b94a9a19537aca9ab8ebdba1f44bc05fed812b96a1739c3d383344bc770bad70b030f) (nK 0x140cc2721b209942a)) (nAb 0x72e17bc4bcd1c530c186e8c074644e8c09d19d5d18b8ebdb9bfb601625e033fce7197d07d38338978cb85f770b030f)))))))))))
  ⟨⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨q3,⟨q4,q5⟩⟩⟩,⟨⟨q6,⟨q7,q8⟩⟩,⟨⟨q9,q10⟩,⟨q11,q12⟩⟩⟩⟩,⟨⟨⟨q14,⟨q16,q17⟩⟩,⟨⟨q18,q19⟩,⟨q25,q26⟩⟩⟩,⟨⟨q27,⟨q28,q29⟩⟩,⟨⟨q30,q31⟩,⟨q32,q33⟩⟩⟩⟩⟩,⟨⟨⟨⟨q34,⟨q35,q37⟩⟩,⟨⟨q39,q40⟩,⟨q41,q44⟩⟩⟩,⟨⟨extra45,⟨extra47,extra48⟩⟩,⟨⟨extra49,extra50⟩,⟨ukR,uey⟩⟩⟩⟩,⟨⟨⟨extra54,⟨extra55,extra56⟩⟩,⟨⟨extra57,extra58⟩,⟨extra59,uig⟩⟩⟩,⟨⟨extra61,⟨extra63,extra64⟩⟩,⟨⟨extra65,extra66⟩,⟨extra67,extra69⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDyE {i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN:ℤ}
 (q0:0 <= i)
 (q1:0 <= i-b)
 (q2:0 <= b)
 (q3:0 <= v)
 (q4:0 <= 1-i-v)
 (q5:0 <= e)
 (q6:0 <= 1-e)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q11:0 <= z)
 (q12:0 <= m+i)
 (q13:0 <= t+i)
 (q14:0 <= xx0)
 (q15:0 <= yn)
 (q16:0 <= 1-yn)
 (q17:r <= t+2*xx0/\t+2*xx0 <= r)
 (q18:a+m <= 2*t+yn/\2*t+yn <= a+m)
 (q19:u <= z+k-r+w/\z+k-r+w <= u)
 (q20:0 <= D+remU)
 (q22:0 <= 1-remU)
 (q25:0 <= g-16)
 (q26:z <= 0/\0 <= z)
 (q27:0 <= -v\/0 <= e-1)
 (q28:w <= 2*g+a-r/\2*g+a-r <= w)
 (q29:0 <= 2*r+i-4*v-w)
 (q30:0 <= 4*g+4*r-2*e+5*i+2-5*w)
 (q31:0 <= -v\/0 <= a-1)
 (q32:0 <= -v\/0 <= 1-a)
 (q34:0 <= 3-remY)
 (q37:0 <= feeY+remY)
 (q39:0 <= H+xx0+1)
 (q40:0 <= D+u-z-a-2*g+w+r-4*xx0+e+yn\/0 <= D+u-g-H)
 (q41:0 <= z+a+2*g-w-r+4*xx0-e-yn-D-u\/0 <= z+a+g-w-r+4*xx0-e-yn-H)
 (q42:0 <= H+g-D-u\/0 <= H-g-z-a+w+r-4*xx0+e+yn)
 (q43:0 <= -1-(29200*i-36542*v+16200*k+16200*r-7400*e-2800*w-15425*g+4400*D-2200*m+11800*feeY))
 (extra44:0 <= (1)-(r-k)\/0 <= (r-k)-(2))
 (extra45:0 <= (-1)-(D)\/0 <= (D)-(0))
 (extra46:0 <= (2)-(H)\/0 <= (H)-(4))
 (extra47:0 <= (2)-(remY)\/0 <= (remY)-(3))
 (extra48:0 <= (-3)-(feeY)\/0 <= (feeY)-(-2))
 (extra49:0 <= (8)-(r-e)\/0 <= (r-e)-(10))
 (extra50:0 <= (0)-(m)\/0 <= (m)-(1))
 (uiW:0 <= (0)-(a)\/0 <= (a)-(1))
 (ukR:0 <= (0)-(2*k-w)\/0 <= (2*k-w)-(1))
 (uey:0 <= (0)-(e)\/0 <= (e)-(1))
 (extra54:0 <= (16)-(g)\/0 <= (g)-(32))
 (extra55:0 <= (0)-(t)\/0 <= (t)-(1))
 (extra56:0 <= (16)-(e+u-z-remY)\/0 <= (e+u-z-remY)-(20))
 (extra57:0 <= (0)-(r-k)\/0 <= (r-k)-(1))
 (extra58:0 <= (0)-(i)\/0 <= (i)-(1))
 (extra59:0 <= (1)-(t)\/0 <= (t)-(2))
 (uig:0 <= (2)-(D+u-g)\/0 <= (D+u-g)-(3))
 (extra61:0 <= (4)-(H)\/0 <= (H)-(6))
 (extra62:0 <= (0)-(D)\/0 <= (D)-(1))
 (extra63:0 <= (-1)-(t)\/0 <= (t)-(0))
 (extra64:0 <= (0)-(H)\/0 <= (H)-(2))
 (extra65:0 <= (12)-(e+u-z-remY)\/0 <= (e+u-z-remY)-(16))
 (extra66:0 <= (-3)-(r-g)\/0 <= (r-g)-(-2))
 (extra67:0 <= (-8)-(m-w)\/0 <= (m-w)-(-6))
 (extra68:0 <= (8)-(e+u-z-remY)\/0 <= (e+u-z-remY)-(12))
 (extra69:0 <= (0)-(m-w)\/0 <= (m-w)-(2))
 (uj4:0 <= (-2)-(r-g)\/0 <= (r-g)-(-1))
 (uju:0 <= (-1)-(r-g)\/0 <= (r-g)-(0))
 (extra72:0 <= (4)-(e+u-z-remY)\/0 <= (e+u-z-remY)-(8))
 (extra73:0 <= (-1)-(w-g)\/0 <= (w-g)-(0))
 (extra74:0 <= (0)-(e+u-z-remY)\/0 <= (e+u-z-remY)-(4))
 (extra75:0 <= (0)-(u-z-remU)\/0 <= (u-z-remU)-(2))
 (extra76:0 <= (0)-(r-w)\/0 <= (r-w)-(1))
 (extra77:0 <= (-6)-(m-w)\/0 <= (m-w)-(-4))
 (extra78:0 <= (-4)-(H)\/0 <= (H)-(-2))
 (extra79:0 <= (-4)-(m-w)\/0 <= (m-w)-(-2))
 (extra80:0 <= (1)-(D+u-g)\/0 <= (D+u-g)-(2))
 (extra81:0 <= (2)-(t)\/0 <= (t)-(3))
 (extra82:0 <= (0)-(yn)\/0 <= (yn)-(1))
 (extra83:0 <= (0)-(D+u-g)\/0 <= (D+u-g)-(1))
 (extra84:0 <= (2)-(r-k)\/0 <= (r-k)-(3))
 (extra85:0 <= (10)-(r-e)\/0 <= (r-e)-(12))
 (extra86:0 <= (-1)-(r-k)\/0 <= (r-k)-(0))
 (extra87:0 <= (-1)-(m)\/0 <= (m)-(0))
 (extra88:0 <= (-3)-(2*k-w)\/0 <= (2*k-w)-(-2))
 (extra89:0 <= (0)-(remU)\/0 <= (remU)-(1))
 (extra90:0 <= (0)-(H)\/0 <= (H)-(1))
 (extra91:0 <= (-1)-(H)\/0 <= (H)-(0))
 (extra92:0 <= (3)-(D+u-g)\/0 <= (D+u-g)-(4))
 (extra93:0 <= (-2)-(H)\/0 <= (H)-(0))
 (extra94:0 <= (3)-(xx0)\/0 <= (xx0)-(4))
 (extra95:0 <= (-8)-(H)\/0 <= (H)-(-6))
 (extra96:0 <= (-1)-(2*k-w)\/0 <= (2*k-w)-(0))
 (extra97:0 <= (-2)-(feeY)\/0 <= (feeY)-(-1))
 (extra98:0 <= (1)-(remY)\/0 <= (remY)-(2))
 (extra100:0 <= (-6)-(H)\/0 <= (H)-(-4))
 (extra101:0 <= (6)-(xx0)\/0 <= (xx0)-(7))
 (extra102:0 <= (32)-(g)\/0 <= (g)-(48))
 (extra103:0 <= (7)-(t)\/0 <= (t)-(8))
 (extra104:0 <= (3)-(t)\/0 <= (t)-(4))
 (extra105:0 <= (0)-(v)\/0 <= (v)-(1))
 (extra106:0 <= (-10)-(m-w)\/0 <= (m-w)-(-8))
 (extra107:0 <= (40)-(u-z-remU)\/0 <= (u-z-remU)-(42))
 (extra108:0 <= (2)-(w-g)\/0 <= (w-g)-(3))
 (extra109:0 <= (16)-(u-z-remU)\/0 <= (u-z-remU)-(18))
 (extra110:0 <= (-12)-(m-w)\/0 <= (m-w)-(-10))
 (extra111:0 <= (1)-(a)\/0 <= (a)-(2)):False:=by
 exact ugQ.sumFalse
  (jYF i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN)
  jNv
  (WD 33 (WD 35 (WD 36 (WD 37 (WD 26 (WD 32 (nAp 0x24b85c4b85e1d7dd8bb18625fc625fc1e13c8225c044bf1bedc5d7dcc513edc83ddafb7db9dbcb9b7db8844bdc75e834f) (nAp 0x24b85c4b85e1d7dd8bb18625fc625fc1e13c8225c044bf1bedc5d7dcc513edc83ddafb7db9dbcb9bc278844bdc75e834f)) (WD 32 (nD6 0xcdc2f1b85f174c58b170bce2179c406a0888978225fc12a471d78544fbc75e31c04ed7c4a918a54312a4244beee98834f) (nD6 0xcdc2f1b85f174c58b170bce2179c406a0888978225fc12a471d78544fbc75e31c04ed7c4a918a5433504244beee98834f))) (WD 31 (WD 40 (nRj 0x22799dc3ccee52019b299aab68d45d155ef0aaf78cabdc0abde22af71d5ef9e7c26ce9e4ccd64daddbfeadadc93c67846f) (WD 41 (WD 42 (WD 43 (WD 44 (jI 2561040 0x153148f0c523ceab17e2edca5e8a341a28d13451b817feb21775bffa26084db82edca0f5874255d63cedb53a28d03ef) (WD 45 (jI 529420 0x4dc111de1fac5a20a4618bd303ef) (jI 2229263 0x44e7b5c73daee7fbb09d07c26abc5355e04fe741e32b9b18213aea2c465736ea7cabac60ed7326ab852f))) (WD 26 (jI 2422030 0xa4a291f0a291f292d808da74a338f839c7cf9388a3369d2363cc76bf2f75e3a06ca1abacdeb0e7069f) (nG 0x834854))) (jI 2229263 0x4cf33bc799dea1e30114390639bd893222abdf155ef815f9e338b0fdde78ceebff1cde255ef1105a850f)) (WD 46 (WD 47 (nHi 0x4ae170aff2efc83c03cecccbcea1ce7108970ba65e3f58d68c9fcce606e9fd236717d63c09fe39b0dc2f3f4cb03ef) (WD 32 (WD 43 (WD 48 (nHp 0x1a6e17c3378478ebd02117d8d4fc0ea7e01ce7c520780481e709cc0d508bebaff8b3de2393814e606abc3636ddc011f903c040f) (WD 49 (jI 263053 0xa141802c0743c22809e400ff) (jI 2561041 0x1a570be14de12272c0882cf060b3c052208981bc0c0deba72c051850851d7bdd2fc033798727169e7e5e8584ac0de040f))) (WD 26 (nNT 0xb4a291f8f4d21082b0316f7a0dbde804b631284e8142754558bfaa0ac09c3deceb7cabac1ab17f5d0b08c7434023ea13a5eb0e7834f) Jw)) (WD 43 (WD 48 (nNH 0x34dc2f866f08f1d7a0422fb1a9f81d4fc039cf8a40f00903ce13981aa117d75ff167bc4727029cc0d5786c6dbb801ff20781903c040f) (WD 44 (nHn 0xb4c523f174d230f1f161489c8a91390490a2f4b803d2e7cf1f145c83fbf0170b907f747fd26435758a9b2cd499e007ffa5c0fa5c040f) (WD 49 (jI 263053 0xa141802c0743c22809e400ff) (nA0 0x26e170dc2e8239851c9c1d7e21afc40d608b75e01baf7c4730ba3af6e97e019b969d8b7631dc9c1968266d608775e040f)))) (WD 26 (nRm 0x2d28a47e3d348420ac0c5bde836f7a012d8c4a13a0509d51562fea82b0270f7b3adf2aeb06ac5fd742c231d0d007fa84e82a13a5eb0e7834f) Jw)))) (WD 49 (WD 48 (WD 32 (WD 22 (nHe 0x49452385148e8791798393815e87857a1e044bf88338e0897f90df6e9413b94658e9ab17b9ffd1d5c6df6fda25fe7ac39059f) (WD 26 (nHe 0x49452385148e8791798393815e87857a1e044bf88338e0897f90df6e9413bbeac5ee7ff47571b7dbf6897f5eb0e4e32c7059f) (nA0 0x153148f8c523f10e42b7272152014548050f38859c780f38b425496d61c89c232f00258d410743e62c0d2a501bff389704ef834f))) (WD 22 (jI 2229523 0x125148e14523a1e45e60e4e057a1e15e878112fe20ce38225fe437dba504ee51963a6ac5ee7ff47571b7dbf2897f0a25fe7ac39059f) (WD 26 (jI 2155796 0x26e1706e17211cc2472703afc41afc406b042225c06ebd92ec6258693dc83ee7feb4131aec6e2e4e0ed6083baf171d7b3b4ec059f) (nDM 0xa98a47c6291f887215b9390a900a2a402879c42ce3c079c5a12a4b6b0e44e11978012c6a083a1f3160695280cff9c41f389704ef834f)))) (WD 50 (WD 51 (nGO 0x122134559122978973be868d16087d03ef) (WD 42 (WD 45 (nCs 0x4a6804f0d8073ba284411a8127) (nNK 0x22452382291d4d15e019c7068af8209dcb04ee0f22f05fb38a1c85879178e7fa09df06017e0c79bc8727106a3e468af01ff)) (jI 2425746 0x49148e1148e00fc72709a2bc0671c3457c209ddbc8bc2fd9ca1c858f22f1cfe8277c300bf0c79bec13ba9a8fa345780ff))) (WD 51 (WD 26 (WD 32 (nAp 0x125c2e25c2f0ebee6df6e45d8c312fe312fe0f09e4112e0225fcebee6289eee41e2e41ee6fdbedc0ffdbcba844bdc75e834f) (nEy 0x125c2e25c2f0ebee6df6e45d8c312fe312fe0f09e4112e0225fcebee6289eee41e2e41ee6fde13c0df844b9dbcba844bdc75e834f)) (WD 32 (nB3 0x66e178dc2f8ba62625488b170bce2179c406a0888978225f021f1d78544fbd56111c04e6fc4a901ff14a8a44beee98834f) (nHX 0xa6e1786e17a2e988c4a908b1705e7105e7100d41088978112fc23af0544f9eab08470139bf9a82d912f18a542912f5dd31069f))) (WD 32 (WD 22 (nHS 0x4dc2e1b85d165c91c9c1a2f4145e80025088970739e4513d2c3485a764fa4218aa9cdfdc9c0d13fd2a90ae73ce4e1059f) (WD 26 (nBH 0x9b85c370ba11cc28e4e0ebf10d7e206b04444b81baf69763258695b907c5c83ee6fdc9c0aec6c0efad04d775e5c75edda7602cf) (nD6 0x66e178dc2f88e048e4e4c84209084123b4244bc275ea162eb8ebc249c1eab088e02737ee4e4562e9a20803fe9d7ad869834f))) (nMn 0x53148e3148f0c7048abac6238a2238a243922338e0d032834892927a2e41e24554a380a2e41ee7fcd224d20440afaaeb4aaeb090e483ef))))) (WD 32 (nHp 0x126291c3148e8f22f30e4e06f43c37a1e0897f10ce38112ffa37dba609dca658e16b0e6e97f0269aefb780afa8eaf5897f040f) (nMn 0x53148e3148f0f7108abac6539625396213862338e1304a864952927a2b41221548688226b412e87e308d5925408faaeb4aaeb084e183ef)))))) (WD 49 (WD 48 (WD 52 (WD 26 (WD 32 (nEy 0x125c2e25c2f0ebee6df6e45d8c312fe312fe0f09e4112e0225fcebee6289eee41e2e41ee67dbeddede5c0efb7db8844bdc75e834f) (nEy 0x125c2e25c2f0ebee6df6e45d8c312fe312fe0f09e4112e0225fcebee6289eee41e2e41ee67dbeddede5c0efbc278844bdc75e834f)) (WD 32 (nHX 0xa6e1786e17a2e988c4a908b1705e7105e7100d41088978112fc23af0544f9eab084701399f895238a54e89520912f5dd31069f) (nHX 0xa6e1786e17a2e988c4a908b1705e7105e7100d41088978112fc23af0544f9eab084701399f895238a54e9a820912f5dd31069f))) (WD 32 (nB3 0xcdc2f1b85ea1d904e0d83f9d47272ea02448978225fe7f3a2ad084ceabab4234282e5fdc9c81ff0b52e44bc5c9c83ef) (nB3 0xcdc2f1b85ea1d904e0d83f9d47272ea02448978225fe7f3a2ad084ceabab4234282e5fdc9c81ff0b52e44bc540483ef))) (WD 32 (nB2 0x1370b8dc2f0c34a3938ea020912e0897f30d237630a89eb62e8dd8ce87da441c9280afb938216a3912e2e4e03ef) (nB2 0x1370b8dc2f0c34a3938ea020912e0897f30d237630a89eb62e8dd8ce87da441c9280afb938216a3912e2a0203ef))) (WD 32 (WD 48 (nNT 0x452cf6be2cf6bea3ce20a8256825335a7403c210fd2cd57c29aaf04d57dc94cd66f3d93a9f8a4b3167b5f02bfd00f4a6abc3d00f03ef) (WD 42 (WD 45 Jx (nRO 0x8ce7b5e39ed7a812a4590bac3a01e2e80781355e44d57826abfd90ba8d04ac2ad7cbd04ace87c4f7b72aeb409f81222a4d57840f)) (jI 2360340 0x8ce7b5e39ed7a835042246705b96a84d5788f03a29aaf8a6abe64d57826abe043e398714e265e3987743e4594edb96b24d57c9355e24d5783ef))) (WD 48 (nNT 0x452cf6be2cf6bea3ce20a8256825335a7403c210fd2cd57c29aaf04d57dc94cd66f3d93a9f8a4b3167b5f02bfd00f4a6abc3355f03ef) (WD 42 (WD 45 Jx (nHk 0x2339ed78e7b5ea04a91642eb0e8078ba01e04d5791355e09aaff642ea3412b0ab5f2f412b3a1f13dedcabad027e048899355e24d57840f)) (nHk 0x2339ed78e7b5ea0d4108919c16e5aa1355e23c0e8a6abe29aaf99355e09aaf810f8e61c5389978e61dd0f91653b6e5ac9355f24d57840f))))))) (WD 49 (WD 48 (WD 32 (WD 22 (jI 2098449 0x126291c3148e8bf6730e4e115adc4ad6e0ad6f51e778efd9c2658e9b3af0c073ba1fd77fde291cead6f3e119059f) (WD 26 (nQ8 0x528a4714523c3c8bd839388897f244bf844bfe8df6e6f22fb733b8b99ddd0fd1d5c0bfaf43dd12ff7ac397196382cf) (jI 2286609 0xa98a47c6291f887215b939279c42f388079c5d12a456b0e44e11977b69460b53a1f316005fd48057f38970e42834f))) (WD 22 (nEB 0x24c52386291d17ece61c9c22b5b895adc15adea3cef1dfb384cb1d3675e180e7743faeffbc523955adc2ad6f3e119059f) (WD 26 (nF2 0xa5148e28a4787917b07271112fe4897f0897fd1bedcde45f6e6771733bba1fa3ab817f5e87aa25fc512ff7ac397196382cf) (nBj 0x54c523e3148fc4390adc9c93ce2179c403ce2e89522b58722708cbbdb4a305a9d0f98b002fea402af9c41f38970e42834f)))) (WD 37 (WD 32 (nDN 0x95c2e15c2e8ebee65d8c4f09e2112e0225ecdf6e1ebee3289e3475ece019b18066ddbfefb70a25fe2b7979efb708897040f) (nDN 0x95c2e15c2e8ebee65d8c4f09e2112e0225ecdf6e1ebee3289e3475ece019b18066ddbfefb70a25fe2b7979f84f08897040f)) (WD 31 (WD 47 (WD 32 (nD9 0x12b85e3099f0e41ec927a9ce71225c112f739078f9dcb4dd1f9dc6ae16e87e89e02bf9c70fcfca897040f) (nAb 0x295c2f8c267e174c69f4c09f6753504289780897fcba631475eca3af4dc04743e513f027ff4c0d1082a542fd302e1c03ef)) (WD 32 (nJq 0x7370be33785135c360b84444be0897fd35c233cfc2dbb8a7e0633cfce87c4cf04e868472700afb38fb912f840f) (nAz 0x7370be33785135c360b84444be0897fd35c233cfc2dbb8a7e0633cfce87c4cf04e868472700afb38fa912f8912f840f))) (WD 32 (nAp 0x53148e3148f09dce89aae205a8a671e2338e0671fc9dce312fe279deaf38a312fee87d193c622dc0afa6abc8ce38a6ab83ef) (nAp 0x53148e3148f09dce89aae205a8a671e2338e0671fc9dce312fe279deaf38a312fee87d193c622dc0afa6abc8ce3899c783ef))))) (WD 32 (WD 54 (WD 52 Jy (WD 31 (WD 53 (WD 40 (jI 398088 0xd017e3561976bd4287) (nNK 0x325c2f82e17c7b4e8678810249e83c40c1837e326dd0e0df810938165ce28e05e0849c397ec1bfc0cf05872728788101ff)) (nRO 0x8ce7b5e39ed7a818b058f37b1575a848ce91b61a0919d9092dee202e9ecfbe3412b0abbfef412b397f24b7c5c6fd053e48ce840f)) (nMu 0x598a478c523d4210824bd406241a2aeb5cce3e2a2a90448d91786dcde327229f14523891f5dd148ee5fd786e6abad04fe448d155d683ef))) (nF2 0xa5148e28a4785fb3b072710ad6e419c7056b7a0f3be504ee232c75708c98cb1dcbf9e77e73de2067d148e2aeff52b5b840f)) (WD 54 (WD 52 Jy (nBU 0x69b85f8dc2fdd02d04ff053ce20a3b47f3880f38ba6a0873fc117e8f8ed7877e8fb9bff388b0ef00cfa25fdfce2040f)) (nDN 0x24a291e28a47c2fd9ec727095adc4671c0ad6fa3cef4a09de2cb1cae1199b2c7397ff3be9cf78c0cfa291e2aeff9d6b70d6b7040f))))) (WD 55 (WD 56 (WD 31 (WD 36 (WD 44 (WD 32 (WD 49 (WD 57 Jz (nD0 0x1370b86e174545e62b582ce3859c70112e2225c0897baa2f0c7de7040431f78c63f71bf0f9f2a27dc897081f)) (nAQ 0x4dc2e37d3c590ec5cf0b38e2ce38144e444b8225fd6438c96ee2108c96ee4fc18fd0f9e52bf02fe44b840f)) (WD 49 (WD 57 Jz (jI 2274581 0x24780e0f33be1e677d19d4e9203826de885f98b0bf31602872c455ef8157bf11012f3ca10d936a9b26d46460eb8df8cea396610ea50e584a9db081f)) (nB2 0x1370b8df4f1643b173c2ce38b38e05139112e0897f590e325bb8842325bb93f063f43e794afc0af912e244b840f))) (WD 58 (nCp 0x24b85c1865fef5bf7a44555e1d60f09ac1fbea93c56337e1e9d861aa4f38ffef5386f5b3eff0de7e26f93ac1e07df) (WD 59 (WD 60 (nCp 0x24b85c1865fef5bf7a44555e1d60f09ac1fbea93c56337e1e9d861aa4f38bfef5382f5b3fbf0de7e26f93ac1e07df) (WD 61 J0 (WD 49 (WD 62 J1 (WD 63 (WD 64 (WD 65 (WD 66 (WD 32 (nAQ 0x4dc2e370bc590ec5cf0b6ae2ce38144e444b8225fd6438c96e2a27a8842325b987cedefc18f087e44b840f) (nMT 0xea4f8dc2e370bc4ebe8a4f8c07c2dab9144e444b8225e4293dd90e325b8b2eea2108c96e61f3b7bf6d5c21fa93e289783ef)) (nHJ 0x1273ff0141e4)) (WD 26 (WD 32 (nEv 0x4ae178e1a510f1719c70e71c2d150a25c112f743c58e4602a7f6eff7629b12dffeb5a1743507fe8975aa59834f) (nAc 0xf49f0970bc51e2867dda527ce6cab144b8225e2293adb416247809f4edda4762c9496ffe4a4b1a13a83ffa4f8625e97cd9834f)) (WD 32 (nD5 0xcdc2f1b65b174c58a960b38f1671e040b488978225f021f1d7854d0bd56111c04dffc08088a5407fe44beee98834f) (nD6 0x5d49f8dc2f1fd1ee20582970a293f15c7ce44bc112f90a4fd7e8e2423deebc09e30703e6a08512f83df527e2897e6e98834f)))) (nB3 0x4ae171c98f2225d50f10912f1225e0dabc844b8112f2112e6897e5d7dbdd31175f6e0ff7a98b6af037efb8e4ce3858f)) (WD 26 (WD 32 (nAQ 0x4dc2e2c34c13550ce38b38e268a8912e0897f13542c8c0d3faec8c1cd88e07d5ad1e8681df912f752c834f) (jI 2561044 0xc3f73cc295cde2dcb349dcf07dcf33a59f38dd3000ba6064773c69b9643f4c739b96471ff06e07ef5061837b53828401bff73cc2df6f4d863d834f)) (WD 32 (nD5 0xcdc2f1b65b14b718a960b38f1671e040b488978225f021f1d7854d0bc75e31c04e07c08088a54077e44bee96e034f) (nBH 0x9e93f0ae17c63af7091194a4fc3f361102d1225e0897c4527b51d7a20309d1d7a67011c1f94a85ca340d7e93f0c4be952dc834f))))) (WD 63 (WD 67 J2 (WD 65 (WD 32 (nAQ 0x26e171be9e2c8762e7859c71671c0a272225c112feb21c64b714afd4421192ddc0f831e07fc3e7043e44b840f) (nND 0xd3a417f1a153e3eafcd44f90444d821c61a2417f1617a6980245e13c0784fca417ae64918bd5f997abf2e07d50a981ff831a043e905fc4f09f83ef)) (WD 32 (nBU 0x14ae17c70d3426b86338f0e71e168ac28978225f726b8472310a9fdcd52ce79189beff4343ad6c07fe88f6087d12f040f) (nDM 0x9e93f0970be28f1a2e802527e73655c512f044be2293d7c68048f109f4ee6f9b3991e26fbea13a99292e07ff85fb043f49f8625f03ef)))) (WD 32 (nEv 0x95c2f1c34a13548ce38738e168a8512e0897b93541c8c054fecd52ccf23070bf5ad1ba1a817fa23d043e897040f) J3))))) (WD 32 (WD 49 (WD 68 (nCp 0x24b85c1865fef5bf7a44555e1d60f09ac1fbea93c786a061aa4f37bfef53aef5b3dac66fd3f0de7e26f93ac1e07df) (WD 26 (WD 45 (nNA 0x292fd83aa197f4413be18277c2571b854ccf05333ee865fc2827785ec2f3a09de375f7dbbfcee478bf60fb3f5ab2a667ae0e69069f) (nD0 0x1370b86fa74590e8671c2ce380a271112e044bdd643864b70a57e51084325b8c3e771ff063ea5cf64897081f)) (nHg 0xa26291f060e69221a811b53102a50482a5048184482f79001ef2683587209f3963b58721d4106eff94a844d5a6bef20b86a074))) (WD 45 (nNA 0x292fd83aa197f4413be18277c2571b854ccf05333ee865fc2827785ec2f1c1cd23413bdc6fdfb0709dc8f1f9924e7eb5654ccf081f) (nAQ 0x4dc2e37d3c590f0ce38b38e05139112e0897f590e325b8a57ea2108c96ee4fc18fd0f9dcb9e033e44b840f))) (WD 49 (WD 69 (WD 70 (jI 2426387 0x4970b81a9a02355fc06abf8022aaf07583c13583f2d6fde87549e05ddb82c350306a93cddffdea702b7ef597b881ac66fdf5bf7a1eb07be) (WD 26 (nMu 0x1bb4dec570be2644584ebfa34dedd31b22c39a0c39a90d37ada4bc2322211c7eb8c888e63acdcfd4274057ca8320d7da6f6244bf9b935834f) (nDM 0x153148f8b480b10d40c368da2da36861122f79007bc9e6a6236b0e45642f76b0e4ea08373f29503a98809f90a320cfce62d1f79170d40834f))) (jI 1161 0x180e77e5b9801ff)) (WD 45 (jI 2360595 0x1497ec1d50cbfa209df0c13be12b8dc2a66782999f7432fe1413bc2f6178e0e691a09dee37efd8384ee478fcc9273f5aaea667854ccf081f) (jI 2491412 0x75d6a658d66cf1ed4dee1e56021e15a2d4cb930cbc0c32f485a995cf15e176a6e22398ddda9bb8ff1091c680e7f4e26f3a9b2d033eb532c501cf83ef))))))) (WD 32 (nEr 0x1370b8df4f1643b173c85139112e0897f590e325b8a57ea2108c96e61f3b8ff063c13fb38ee44b840f) (nAQ 0x4dc2e37d3c590ec5cf2144e444b8225fd6438c96e295fa8842325b987cee3fc18f04fece3a912e244b840f))) (WD 32 (WD 36 (WD 69 (WD 59 (nCn 0xf49f0ae178c96fc275fa527c280fa8a271225c112f1149d6b21e292de61df19084292de63e7389fdab81af8dbc349f03ef) (WD 45 (nHX 0x2570ba9643a24b7864b7805138844b80897b17d3856438525b86133942108525b8c1f3b75fafa79ae17da408bafa708897081f) (nRa 0x68e905fc342a7c3eafcca27c8111360438c322417f360090bc2780784fc520bcb9924617abf297abf23831a71ff542a75617a79603e0a417f07df))) (WD 49 (WD 58 J4 (WD 22 (jI 2229778 0x225148e0a291c85527898f370518a82af75c168af81a2bf39549e29ea9c9ab17b75ff1e6eaade5eb45238ed15f071e6e8eb0e6c) J5)) (nEA 0x2570bc64b7e1643d338e14acd45138912e0897b9643c525bcce0e32108525bdbcfe71c067f6aed1f3810fa25c39c703ef))) (nEr 0x1370b8df4f1643b173c85139112e0897f590e325b8a57ea2108c96e61f3b8ff063c13fb38ee44b840f)) (WD 36 (WD 69 (WD 59 (nCn 0xf49f0ae178c96fc275fa527c280fa8a271225c112f1149d6b21e292de61df19084292de63e7389fdab81af8dbc312f03ef) (WD 45 (nHX 0x2570ba9643a24b7864b7805138844b80897b17d3856438525b86133942108525b8c1f3b75fafa79ae17da408bb83f08897081f) (nRa 0x68e905fc342a7c3eafcca27c8111360438c322417f360090bc2780784fc520bcb9924617abf297abf23831a71ff542a75617a79603e09e13f07df))) (WD 49 (WD 58 J4 (WD 22 (jI 2229778 0x225148e0a291c85527898f370518a82af75c168af81a2bf39549e29ea9c9ab17b75ff1e6eaade5eb45238ed15f057bae8eb0e6c) J5)) (nEA 0x2570bc64b7e1643d338e14acd45138912e0897b9643c525bcce0e32108525bdbcfe71c067f6aed1f3810fa25c312f03ef))) (nAQ 0x4dc2e37d3c590ec5cf2144e444b8225fd6438c96e295fa8842325b987cee3fc18f04fece3a912e244b840f)))) (WD 32 (WD 45 (nHX 0x2570ba9643a24b7864b7805138844b80897b17d3856438525b86133942108525b8c1f3b8ffae170afa79a408bafa708897081f) (nHS 0x4dc2e1b85d1643a1b570b6ae0289c444b8112f6031e1b21c325b8544f28842192dc61f3b91f831f3283ae0c784897081f)) (WD 45 (nHX 0x2570ba9643a24b7864b7805138844b80897b17d3856438525b86133942108525b8c1f3b8ffae170afa79a408bb83f08897081f) (nHS 0x4dc2e1b85d1643a1b570b6ae0289c444b8112f6031e1b21c325b8544f28842192dc61f3b91f831f3283ae51384897081f)))) (WD 36 (WD 31 (WD 50 (WD 39 (WD 47 (jI 533391 0x48168b12a092c6c239fd6a00af06700ff) (WD 45 (jI 2290578 0x2413b5338eb49ac044b8225f0338ed530c37a98a30ee2a11b1530c73fb38f28276335c149919af2aec89780ff) (nNK 0x22452382291d4d15e019c7068af8209dcb04ee0f22f05fb385805f8739cb0f22f1cff413be839388351f031e6f368af01ff))) (nF0 0xa8d15e61c9c099c784ce3c6338e319c75c13b8625fc2ad6e3464f0e00a8625fdcffcce3eb148e7552708df)) (WD 71 (WD 39 (WD 72 (WD 73 (nIL 0x38444c98392037a9128d4e916e3d0c9809fd01f7) (WD 44 (nIL 0x1c22264c1c92802fa91aa748b73f2601af4033d01f7) (WD 32 (WD 49 (nIL 0x3113260e494013e0a91295c8b73f26015f5047d01f7) (WD 75 (nHp 0x93148e18a474791798727037a1e1bd0f044bf88671c0897ffa09dced61cdb8fa8eaf36fb702dfdf6f0e04d3932c7017f897f040f) (jI 398221 0x286060054680db755023e400ff))) (nB0 0x3d601f)))) (WD 74 (WD 56 (WD 44 (WD 32 (WD 49 (WD 57 (nN7 0x50ac2404bd4438dc4723f236a862f) (nD0 0x1370b86e174545e62b582ce3859c70112e2225c0897baa2f0c7de7040431f78c63f71bf0f9f2a27dc897081f)) (nAQ 0x4dc2e37d3c590ec5cf0b38e2ce38144e444b8225fd6438c96ee2108c96ee4fc18fd0f9e52bf02fe44b840f)) (nEA 0x4ae178c96fc2c87a671c2959a8a271225c112f72c878a4b799c1c64210a4b798f9ce3ff6ae1ce3816fe71c312f03ef)) (WD 58 (nCp 0x24b85c1865fef5bf7a44555e1d60f09ac1fbea93c56337e1e9d861aa4f38ffef5386f5b3eff0de7e26f93ac1e07df) (WD 59 (WD 60 (nCp 0x24b85c1865fef5bf7a44555e1d60f09ac1fbea93c56337e1e9d861aa4f38bfef5382f5b3fbf0de7e26f93ac1e07df) (WD 63 (WD 67 (jI 533516 0x3406498097814ab1d8a6fbe97c097f058f) (WD 65 (WD 32 (WD 66 (nAQ 0x4dc2e370bc590ec5cf0b6ae2ce38144e444b8225fd6438c96e2a27a8842325b987cedefc18f087e44b840f) (jI 2016274 0x95c2f184cf8590f6b9e0b8384ce3c289c512e0225fe590f1496f74210a4b799f39bdf92bf8944f841f897040f)) (nQr 0x2570bc325be8590f2671c14acd2289c244b8112f39643c292de72108292de31f39beff6ae9e71d5383af9c70625e07df)) (WD 49 (WD 64 (WD 26 (WD 32 (nEv 0x12b85e3869443c5c671c39c70b4542897044bdd0f1639180a9fdbe46069b12df7eb5a1743507fe8975aa59834f) (nB4 0x4970be9d7de99c7082b8a7e8f144b8225ee75f79a133edc83edf7cb85e36f2f023f9c702dfce38625e98ebd834f)) (WD 32 (nD5 0xcdc2f1b65b174c58a960b38f1671e040b488978225f021f1d7854d0bc75e31c04df7c08088a5407fe44beee98834f) (jI 1967635 0x9370bc1fd1e3881602e9888ce3c1711c3912f0112fa0fd1c10c7e3bf470cf1837ffcd4102897cf671f6b38f0512f9374c74))) (nB3 0x4ae171c98f2225d50f10912f1225e0dabc844b8112f2112e6897e5d7dbdd31175f6e0ff7a98b6af037efb8e4ce3858f)) (WD 32 (nBU 0x14ae17c70d3426b86338f0e71e168ac28978225f726b8472310a9fdcd52ce79189beff4343ad6c07fe88f6087d12f040f) (nRD 0x9170beb4564ce38415c51fa3c512e0897bb45632133cd1d7b703e5bcb98b85e04ff38eb8066c10fe71c312f03ef))))) (WD 49 (WD 62 (nKd 0x90a60949421dc2387fc969aa60b1f) (WD 26 (WD 32 (nAQ 0x4dc2e2c34c13550ce38b38e268a8912e0897f13542c8c0d3faec8c1cd88e07d5ad1e8681df912f752c834f) (jI 2156048 0x26e171fd4b8102b82fe8e0696700a59f4a19716e41f703fdc2e05549e1c19e27a975bd4b8144bc4c75ef4)) (WD 32 (nD5 0xcdc2f1b65b14b718a960b38f1671e040b488978225f021f1d7854d0bc75e31c04e07c08088a54077e44bee96e034f) (nB3 0x66e178fe8f7102c10ab919c78b88e7225e0897c087bf4710c7eefd1ccf18383f3504a897dd9c782df671e2897e6157034f)))) (WD 32 (WD 45 (nF5 0x52c79bd1549f082778a09de25eeb89a2be0d15ff1549e68a479b5872e27d8f3752de5c0afe04d2e81715a09dfa68af840f) (nD0 0x1370b86fa74590e8671c2ce380a271112e044bdd643864b70a57e51084325bb8df831f30f9ce5cf64897081f)) (jI 1161 0x180ec79d39801ff))))) (WD 49 (WD 68 (nCp 0x24b85c1865fef5bf7a44555e1d60f09ac1fbea93c786a061aa4f37bfef53aef5b3dac66fd3f0de7e26f93ac1e07df) (WD 32 (WD 26 (WD 43 (WD 45 (jI 525583 0x14a0420502a1404b806ae0fe91adb8c8f4d4081f) (jI 2151698 0x226291e18ef7a2165e84d5785355e0f3b859c700ce3ee859785c83e1383f9780a0b907dc9fc95ea916e463e75738e081f)) (jI 2561553 0x1c4dc2fc0bf5a845bf784421680c2168002e1411fb6803f6d475bf781b6ee45b907fb77fc743444e6a87e05c454fdb42e3af7f4)) (nHg 0xa26291f060e69221a811b53102a50482a5048184482f79001ef2683587209f3963b58721d4106eff94a844d5a6bef20b86a074)) (jI 2290961 0x126e178370bc78ebc2dadd212c5c2bf44a1dcc203730fe4e605bbfee98b36b74d5a489edab287f410b6b7485fa2507df))) (WD 32 (WD 45 (nF5 0x52c79bd1549f082778a09de25eeb89a2be0d15ff1549e68a479b5872e47d8f3712de5c08fe04d2e81715a09dfa68af840f) (nAQ 0x4dc2e37d3c590f0ce38b38e05139112e0897f590e325b8a57ea2108c96ee4fc18fd0f9dcb9e033e44b840f)) (nRO 0x2ca291e28a47b9ac3803f412490a4221462af75e2665103328bc3f4139bf2644964852b7590a41f3201fe8a47bc90a42bdd783ef)))))) (WD 45 (jI 1801 0x704025dbbff46545ce) (WD 32 (nB2 0x9b85c6e178b21cc18f46d5c5b570289c8897044bfac87192dc544f5108464b730f9db5f831e0e7ca0e033e44b840f) (nHS 0x26e170dc2e8b21c60c791b570b6ae0289c444b8112f7590e192dc2a27944210c96e30f9db5fca2704bf225e650764897081f)))) (WD 32 (WD 49 (WD 76 (jI 393998 0x2cc9241021c94419590dafc013c82be8317) (WD 56 (jI 1671 0x30071bafd14e4) (WD 44 (jI 1836307 0x9b85c320422c871973c4959832b300a271112e044bdd643864b738842192dc61f3b71f973dd283aef2f5c897081f) (WD 26 (WD 42 (WD 43 (WD 45 (nEJ 0x45429389fc4c9540400010467) (nAb 0x126291e3148f88597992bc8a40f15207879dc59c7019c7fa165e2e41f13cefaf0142e41f6ebe4af033ff160c7ce02bf9c7040f)) (nJ5 0xd25c2fc4b85fc127e541bba3b2821b28202902244be0897ee24fca67bd16e41fdb3fb24a18ddd03df22342057d12fae3af7834f)) (nBV 0x64dc2fc370bf449f9486ee86b2830aca0c0a408512f80897f8446842f7a0f11a11db986cffc928337740fff27e59c4be5af66069f)) (nA0 0x153148f8c523ea11489a5bd4ce3c6671f899c7e79c780ce3f021ed61c8f2f876b0e4df36367ff03879c7826fe1125ce3d6d2de834f))))) (WD 44 (nEy 0x298a4718a4787b88455d6329cb129cb109c3119c7098254324a9493d15a095441135a096dfeabac6c92a0b7e308e42a900bfa609040f) (WD 45 (nB3 0x2570b8ae1784a36904edc9c3888970b6ce8946ecaefab73d32bbedbfe09d9ca3705bf9eb5c61a090cb01fe095dd6d9840f) (nB2 0x9b85c6e178b21cc18f46d5c5b570289c8897044bfac87192dc544f5108464b76ebe0c782bf0f9dca0e033e44b840f)))) (nB0 0x3d601f)))) (WD 32 (nAQ 0xa7d90e60c79141c2dab8b6ae05139112e0897f590e325b8a89ea2108c96e61f3b71f063c1ffdc2fa44b840f) (nEt 0x14fb21e631e2a0e0b6af16d5e144e28970225feb21e325bc544faa10864b799f39b8fd1380ffc4b80ffdc2fd897040f))) (WD 32 (WD 76 J6 (WD 49 (nAQ 0x26e171b85e186947271d4041225c112fe61a46ec61513d6c5d1bb19bafb9380afda44033e16a0e494a44b840f) (nAp 0x39b85f1b85f893f240ddd3594115941014812225f044bfe93f2188d011ef4317b3388d06d7e649521bba0afd160010f912f840f))) (WD 76 (nEW 0x2008442069b9ffa909a340) (WD 49 (nB2 0x9b85c6e17861a51c9c750104897044bf98691bb18544f5b1746ec66ebea0201ff225eda44033e16a0e494a44b840f) (nAc 0xd370bf1b85fc49f951bba359418aca0c29022225f8225ffa4fca311a11f7a0ef66388d0b6bf324a829f6eead160207fe9021225f840f)))))) (WD 39 (WD 44 (WD 76 (nKg 0x68b8040aa07408daffabf52346) (WD 32 (jI 2156052 0x426291e0c523c86382890a603b0280d8140478402ce380ce3c731c141720f8ee0281720fb6bfda44530a6158aa88db98159c7030a63e) (jI 2156052 0x426291e0c523c86382890a603b0280d8140478402ce380ce3c731c141720f8ee0281720fb6bfda44530a6158aa88db98159c7023c23e))) (WD 47 (jI 1160 0x180ee7b93a01ff) (WD 45 (WD 32 (nRj 0x21307d76f382abe8070f40385e902c5355c1355e021fb55e173c033333db3daaf3a5f83ebb3a52a1b5010b769bbb54d57040f) (nRk 0x4260faede70557d00e1e8070bd2058a6ab826abc043f6abc2e78066667b67b55e74bf07d7674a5436a0216ed377669aae14d57040f)) (WD 32 (nCo 0x93148f18a47c413be1355e29aaf0ce38b38e0338ff413bc5bede279df595285bede67073a5fe4e009f9f3cb9c7040f) (nAb 0x24c523c6291f104ef84d578a6abc338e2ce380ce3fd04ef16fb789e77d654a16fb799c1ce97f938027e7cf1e71c39c7040f))))) (WD 32 (nAb 0x2014f7dc7a1c1c3a440a327c5193e12bf1671c0671fe7dc78b907c4f3bebc050b907dcaf9c1c07fe291ef3872e71c270703ef) (nAb 0x2014f7dc7a1c1c3a440a327c5193e12bf1671c0671fe7dc78b907c4f3bebc050b907dcaf9c1c07fe291ef3871cafc39c7040f)))) (WD 32 (WD 49 (WD 72 (WD 73 J7 (WD 50 J8 (WD 76 (jI 533519 0x965a23dd040b57086d7f1540b7f0c033e9d040f) (nBj 0x2a6291f18a47e18e0bb490859c78248514298b742945c83f122aad780b0b907edafcabad7214cc23f9e58a3d2615242040f)))) (nF2 0x2273dae39ed78c79bb157590aa4e44d5705527a01f3e70ece347571577fa862c468eae62c876dfe0f9f08feefd772a93840f)) (nB4 0x498a478c523e209dedc9c2671c59c7019c7fa09de2df6f13cefaca942df6f743e707019f4d5789f3cb9c7040f)) (WD 49 (WD 72 (WD 73 J7 (WD 50 J8 (WD 76 (jI 533264 0x272e2780778416dc436bf1a816fc6019eaa28207) (nA0 0x153148f8c523f0c705da4842ce3c12428a14c5ba14a2e41f891556bc0585c83f6d7e55d6b90a6611fcf2c51e930692105242040f)))) (nAB 0x1a6e17e370bf89fe0a79c414768f12f81e7168d4126157631d7b1daf0f1d7b37014dbff505021ff388097d12fe302d97ce2040f)) (nCo 0x126291e3148f88277b727099c71671c0671fe82778b7dbc4f3beb2a50b7dbdd0f9c1c067d355e27cf1e71c39c7040f)))))) (WD 50 (WD 55 (jI 533389 0x80422c490230a13397e45810f010f) (WD 46 (WD 37 (jI 533389 0x80422c490230a133a9d6023c7010f) (WD 35 (WD 32 (WD 49 (WD 48 (WD 36 (WD 52 (WD 26 (nEy 0x125c2e25c2f0fd1ec6ebc3355e3355e112fe4112e6112eae41e712fe30e4e639cee8fe25fdf231ce0cfc0cfc4bf8c4bfdc75e834f) (nDQ 0xc0a282889328e8fe74d033f0b6834f)) (WD 31 (WD 40 (nCA 0x2432dd06cea7e9180a1f) (WD 44 (WD 43 (WD 47 (jI 2282386 0x105c2f0ed7fa7398189bee117d68970bf67c31fff58fff1fa33bcc8c7e8c743a5e3e57ecf18fff809eae37c5fb3c0ff) (jI 2827154 0x5d08a47f1d348998810bb7eb90338fc0b4c2f1d0a5af42960c2df1c4d8de185be1d2e55d681d0a5e4c68f3026ddb26d169698580ff)) (jI 2695953 0x11009f9ed78e7b5ea0cdd0d04ac0b91ab1575aa9aaf89355e3355f8ba01eaa0443ba1229d9f8a241bc28e459ed7017e9aaf81f7)) (WD 26 (WD 41 (WD 42 (WD 77 (jI 2139152 0x295c2f8ae17d7950a3af410db3044bf1225f921b6590db2715a591606b71f7e8f83dffe12a93911c9c850f) (WD 45 (jI 263180 0xd8012e0fc07fe8a688339203ef) (jI 2360335 0x2339ed78e7b5ea1e7108919c176f2c26abe29aaf813fbb79463987163a25e3987743e105ab9575ae4d57852f))) (nRZ 0x1528a47c5148fad22012b2098ce3e1ce3e3671e3671e5446eaed7d7baf9af1b5399503632527575806ff5873834f)) (jI 2290706 0x14dc2f0dc2f4239871d2003d20014880548800a441c3907ea8e61baff68584dc83f369da581e01393801ff488171d7b834f)) (nF5 0x2339ed78e7b5ea1e7108b252176f2b1575a29aaf8a6abe64d5799355fb14960b1d12f14963a3f082d4d355f04ffc44a834f)))) (nB3 0xcdc2f1b85ea1d904e0d83f9d47272ea02448978225fe7f3a2ad084ceabcc8414282e67dc9c81ff0b52e44bc5c9c83ef))) (WD 22 (jI 2098449 0x126291c3148e8bf6730e4e115adc4ad6e0ad6f51e778efd9c2658e932c71c073b9ffd77fde291cead6f3e119059f) (WD 26 (nMv 0x49452385148e87917983938444bf8912fe0897fa8df6e37917bdcceee7ff4757baf43ce897f5eb0e4e32c7059f) (jI 2557200 0x11259ed7c2cf6be5095205412b40c85d66abad126abc29aaf009aafe456be6baa85373ffa1b7fb9d00f9e6abcb642eb069f)))) (WD 31 (nF2 0xa5148e28a4781a8fb072714671e219c71338f89355ed04ee2bd0f14523ad201457a1ee87dc1fe2efd734d5781df19c783ef) (nA0 0x24a291e28a47c6a3e67270b9c7859c7099c7e24d57da09de2bd0f8a291eb48058af43ee87dc1ff177ebcd355f033f9c78f38f03ef))) (WD 44 (WD 31 (WD 36 (WD 47 (jI 2425746 0x85c2e1dafe41ce60c4de6845f5844b82fd9f18ffeb8ffe03f4652f1e10890c0fd18e97bf67063ffe027d71ba5fb380ff) (nHp 0x3a570bf8a6f0b75bdea0cf06cc2b90a25f8512ff8e71fad35c38cde11fb7078cde11d0fa6dd8ce4e42ce3fcda9f9819f897f03ef)) (nFz 0x53148e3148ee55260d15ec3938e338e6338f704ee2bdd6ef38a2bdd6e87c3b5d4ce3cd5adc07f99c7848f)) (nAp 0xa6291c6291dd116c13b9d1355c40b514ce3c4671c0ce3f93b9c5148dde7145148dd0fa133c9e77ea6abc8ce38a6ab83ef)) (WD 36 (WD 40 (jI 2561041 0x4a799de1e6779539801b26d02598fd9f668c6039e180e780abde22af78157bee9663f39cb8f777f550a72b3afea55ef040f) (WD 31 (WD 41 (WD 42 (WD 48 (jI 2102286 0xa570be2b85f503958a3af410db3044bf1225f813f436c98b035d4fc56945fa3fa225f11c9c850f) (WD 45 (jI 263180 0x1b0025def8a8a688339203ef) (jI 2417679 0xe4d66cf1acd9ebabb0747e04ecbb84073e280e7c09fcecbb176a6e2a354ce0b51bb537753e47885c80e7852f))) J9) (jI 2421777 0x29b85e1b85e8239871d2003d200148805488005220f88e61ba3af774bf00cde5a769607804e4e24d0b0ad220040f)) (WD 42 (WD 41 (WD 48 (jI 2102286 0xa570be2b85f503958a3af410db3044bf1225f813f436c98b035d4fc56945fa3fa225f11c9c850f) (WD 45 (nNY 0x6c00977be2a29a20ce28603ef) (jI 2417679 0xe4d66cf1acd9ebabb0747e04ecbb84073e280e7c09fcecbb176a6e2a354ce0b51bb537753e47885c80e7852f))) (nA0 0x26e170dc2e8239851c9c1d7e21afc40d608b75e01baf7c4730ba3af6e97e019b969d8b7631dc9c196826bbaf05c9c03ef)) J9))) (WD 54 (WD 40 (jI 2556943 0x4a4e677c4e677d6730025936a101cfecd03c6eabde355ef5c5d2f9c39e7b9ffabdf01bf8a4b37abdf0a78cf846f) (jI 2151439 0x295c2f8ae17d472a1475e821b67a25e3897ad5272760639ff225fcc569408ff270e44bf17e8f846f)) (jI 2425873 0x93148e18a4747917987270912fe219c70225ff46fb74c13b9dac39b9bfdf6f4e04d3932c700ffbd0f0a8eaf5897f040f))))) (WD 44 (WD 31 (WD 36 (WD 49 (WD 52 JAA (nBH 0xa570be2b85f74c1283f464e4e4fc9c8512f1a25ebc34c31551e75ee31550f00b397fe4e5712f8f9cf00ff5b64fc9c8793903ef)) (nBH 0x14ae17c570bee982507e8c9c9c9f9390a25e344bd7869862aa3cebdc62aa3a1fc02cb12f8f9cf6f27215b64fc9c8793903ef)) (nFz 0x53148e3148ee55260d15ec3938e338e6338f704ee2bdd6ef38a2bdd661daee8fcce3cd5adc07f99c7848f)) (WD 36 (WD 49 (WD 52 JAA (nAB 0x14ae17c570bee982507e8c9c9c9f9390a25e344bd7869862aa3cebdc62aa1e01672ffc9cae25f1f39e01feb6ca793903ef)) (nAB 0x295c2f8ae17dd304a0fd1939393f272144bc6897af0d30c55479d7b8c554743f8059625f1f39ede4e42b6ca793903ef)) (nFz 0x53148e3148ee55260d15ec3938e338e6338f704ee2bdd6ef38a2bdd661daee8fcce3cd5adc07f99c7848f))) (WD 49 (WD 31 (WD 48 (WD 52 JAB (jI 2229267 0x2cc523c6291ea1084125ea03120d1575ae671f1224682246e821fa6c48314523891f5dd148e65e1b72feabad04feabad1338f83ef)) (nF2 0xa5148e28a4781a8fb072714671e219c71338f89355ed04ee2bd0f14523ad201457a1ee87dc1fe2efd734d5781df19c783ef)) (WD 48 (WD 52 JAB (nDN 0x54c523e3148fa90840cbd403120e8abadbe71f0c48d02246f443f46c4838a291e31f5ce8a479de1b397f55d6c13fc48d0e71f03ef)) (nA0 0x24a291e28a47c6a3e67270b9c7859c7099c7e24d57da09de2bd0f8a291eb48058af43ee87dc1ff177ebcd355f033f9c78f38f03ef))) (WD 78 (WD 52 (jI 2290706 0x2570b8570b9f90780063995d304897848978b32b89995fbccae1018e3419fd673036d3fbbbc0cff32b810fbf471e657042f) (nAz 0x195c2f15c2f5004a134a205973439393225f1225f3393907273af8f53597374aef6d7fa1d60cfce4e410fbf47a9c9c840f)) (WD 31 (WD 36 (WD 48 JAC (WD 45 (nHi 0x95c2e15c2ed7917df9cf87f4781fa3f02de8ebdb6bfebee073f00cd8b4572c7300e1a76bc8be389bcef22f8f39f03ef) JAD)) JAE) (WD 36 (WD 48 JAC (WD 45 (nHi 0x2570b8570bb5e45f7e73e1fd1e07e8fc0b7a3af6daffafb81cfc03362d15cb1cc03869daf22f8e26f3fe8f0f39f03ef) JAD)) JAE)))))) (WD 31 (nHp 0x498a470c523a0d47cc39385338f08ce3859c7c29aaeb82770de8786291c7c1fe18a41637a1e74ff355e02bfdfae7338f03ef) (nNH 0x93148e18a4741a8f987270a671e119c70b38f85355d704ee1bd0f0c5238f83fc31482c6f43ce9fe6abc057fbf5c6671e3338f03ef)))) (WD 35 (WD 32 (WD 37 (jI 262927 0xe414a189005f58e9fa067cd714207) (WD 39 (WD 44 (WD 49 (WD 48 (WD 22 (nHe 0x49452385148e8791798393815e87857a1e044bf88338e0897f90df6e9413b94658e9ab17b9ffd1d5c6df6fda25fe7ac39059f) JAF) (WD 31 (nF2 0xa5148e28a4781a8fb072714671e219c71338f89355ed04ee2bd0f7a4028af43dcffa6abc5c1fe2efd774523819f19c783ef) (nB2 0x26e171b85e176f444bc43ce544bc48973225ee0071ce3dff811ce3dcffa25e344f8f20eee73ea25f689783ef))) (nHp 0x126291c3148e8f22f30e4e06f43c37a1e0897f10ce38112ffa37dba609dca658e16b0e6e97f0269aefb780afa8eaf5897f040f)) (WD 47 (nBU 0xa570be3322586e61b3220c625f0c4be0f38848978d12f5bfc8c51d7b2aac313808e77e25f2f9c450c48047ecb4046f) (WD 42 (WD 36 (WD 48 (WD 26 (nNM 0xc9b85f066f0884e58284167a14167a0a44108897c0606f649e7e266b84f720fee7fed0b0c239380a79fb19850af81bc5c75ef069f) (nG 0x834854)) (WD 49 (WD 31 (WD 45 (nH6 0x2a6a013c04980743a1022d14813f) (nNK 0x22452382291d4d15e019c7068af8209dcb04ee0f22f05fb38a1c85879178e7fa09df06017e0c79bc8727106a3e468af01ff)) (jI 2155412 0x970b85c2ece4e1d8dc044b83f460c34ab0d208e61165c94702c23984e7fc34c18e0a1ee2202bb9380d9f11fa2363700ff)) (nNT 0x34ae17c29bc244e5811059e0c16780a44110897c181bd2279f929ae13a3af7ba5f8066f30e4e0679fa31850808fe8584ac0de040f))) (nAz 0x7370be33784e0ad61554562b06444be0c88281f81335c2312a22bc36f12a264dbae87c727047e0409fbb7039910040f)) (nNR 0x1726291fc2e9a4651f81053f2807c09f426abf85355fc045221671f80671ff0611510a54299d845447545e743fabad25f027e79c7e081f)))) (nQ8 0x10047c07ce58f3762aeb0ba01c5d00e04d57226ab826abfb1e6e3436f1577fa82444686de624b7763f9ed7d26ab840f))) (WD 44 (WD 37 (WD 73 (jI 533517 0x108284257a9d0cdb9fc05bebb9b1e042f) (WD 49 (jI 394253 0x441221345599ee87e8995a9d042f) (WD 79 (WD 42 (WD 45 (nKZ 0x895689b5fcad023fa8d08296b2a081f) (nRm 0x225ccee1733b96019a2d0bb0d95ef50abde12af78c55ee1caf7b16adadb9f09b75936b747fab6b733e4f0eeb29acaf7a73c671b2bde842f)) (nD6 0x3370bc6e17a804a2b2e68e4e4d12f8a25f3225e1c9cc087c75e98ebcd97c95dda809047ee4e6c645ad013762d3a55255c9c840f)) (nRX 0x249148f12291eecb1807147a338e1501039c78738f1b38e0ce3dc38a3dd46a9b69f17bae0bfd9c75d06eb9f3bc05fd9c7040f)))) (WD 31 (WD 22 (WD 48 JAG (nMn 0xa6291c6291e18e0915758c471444714487244671c1a06506912524f45c83dc70145c83dd1fa40899a44991556aaeb4aaeb090e483ef)) JAF) (WD 22 (WD 48 JAG (jI 2155541 0x126291e3148f86382a2aeb4d1c50a38a187242ce381a0668d222524f62e41f770142e41f747e90233d224715535575b3a06061c903ef)) JAF))) (WD 49 (WD 37 (WD 73 (jI 656396 0x900d04298ea4c8de7d00b7e22902fe874042f) (WD 48 (WD 26 (WD 39 (WD 47 (jI 263182 0x181a45112415d5fa68aa68e042f) (WD 42 (WD 77 (nRM 0x2128a47828a478a6b0412eb42255d606ce3c0b38f06671c02aeb677ec11ed065b65fd7baf1de0723abac47c0e8369445eaeb0bd61cf4) (WD 43 (WD 45 (nH8 0x8aab8cf408fd6b3a205091204fd040f) (nOY 0x22042214250148c8e9ff10a4e27a0e8085f)) (nGN 0xa683c38c130dc7c06bf41a60b6c10f))) (nF4 0x494523c704c962378975a18671e1671e1535a1338e150e0c755426870164331d3fb5546694298a9ad4c95e734380f4381bac39834f))) (jI 2291218 0x2226b0412eb42255d606ce3c0b38f06671c02aeb677ec11ed065b6dfde0723abac357baf0fc0e83694425148f36aeb0bd61cf4)) (nRm 0x94f33bc3ccef2a7300364da077848d17c40aaf7c2abdf1957bc31496629fc7328a4b2a842eae9fe7f1ccd3c67c0afa292cba292cec5d2f834f)) (nGO 0x122134559122978973ff468b02be9d042f))) (WD 31 (WD 26 (WD 36 (WD 48 JAH (nB2 0x1370b8dc2f0c34a3938ea020912e0897f30d237630a89eb62e8dd8ce87da441c9280afb938216a3b9382a0203ef)) (nEy 0x53148e3148f0f7108abace13862338e1304a864952927a2b41221548eb41269022e8fd925408faaeb094e5baaeb084e1ca208834f)) JAI) (WD 26 (WD 36 (WD 48 JAH (nB2 0x1370b8dc2f0c34a3938ea020912e0897f30d237630a89eb62e8dd8ce87da441c9280afb938216a3912e2a0203ef)) (nEy 0x53148e3148f0f7108abace13862338e1304a864952927a2b41221548eb41269022e8fd925408faaeb094e5ba609084e1ca208834f)) JAI))) (WD 79 (WD 42 (WD 45 (nH8 0x8aaa26f7e417fa023f440a33ad5040f) (jI 2556944 0x21267b5e267b5eb12fe249a1f89aaf0cd578d355c69aaeb534cf7a095b747f355e1caf7b755d60876b808fa3987846f)) (WD 73 (WD 37 (jI 2561299 0x84b99dc1733b8b00cd0b42ec1b2bde8a7c9e0957bc12af7862af7072bdee3baca0d64dadbafdab6b416ff56d6df3e1369657bd1cf19c3657bd085f) (jI 2360340 0x4cb99de2e677a81c044ec2da23c42655ef8957be62af784788686418dac9b52b26d365f20d3c20fb20c660c8b9a205328f10996b72a8f10840f)) (nHn 0x924523c48a47a9ac11175a14abac3671e1671e3338e02aeb605bdac39b75f781c047f575973e4fd7c0e8da510ff60b4bdd7ad5d6040f))) (WD 48 (nNT 0x452cf6be2cf6bea1a820a825682dcb5a26abc2781d0cd57c3355f1a6abc1355f72dcb59ce264e77d355eb9fc7318e61f03fe9aaf040f) (WD 73 (nRZ 0x1248a4789148f8d15e639381671e1671e3338e01fe413bceb5b8dac39b69f225ff6671c0b7d9c78702698d527060f) (nHn 0xa6e1786e17940250acb991c9c8d12f8512f8c89783939b98b49d1d7bb69f6944b5012047ee4e5700125680980af95492b939040f))))))) (WD 31 (WD 36 (WD 39 (WD 47 (jI 533391 0x48168b12a092c6c239fd6a00af06700ff) (WD 45 (jI 2290578 0x2413b5338eb49ac044b8225f0338ed530c37a98a30ee2a11b1530c73fb38f28276335c149919af2aec89780ff) (nNK 0x22452382291d4d15e019c7068af8209dcb04ee0f22f05fb385805f8739cb0f22f1cff413be839388351f031e6f368af01ff))) (jI 2426129 0x94351f1872705338f04671c1671f05355cb827706f43c18a470f83fc18a4161bd0f39ffcd57ab148e3f7eb8e671e07df)) (WD 73 (nF0 0x498a470c523a1a2bcc3938719c77c13b8625fc2ad6e3464f0e00a8625fdb8fc671c16fcce3f6671e1552708df) (WD 37 JAJ (WD 32 (nCo 0x126291e3148f8801fb7270976f1671c05dbf212bae09de2e41f13f47af0142e41f73fe4af01bf4aff8bb5cb76f040f) (nEy 0x298a4718a4786382455d6721c9119c706819e493d1720f122aa51c051720f6e3e34880d7cd22408faaeb088e28a408aaaeb090e483ef))))) (WD 36 (WD 39 (WD 47 (jI 533392 0x1205a2c4a824b1b08e7f5a802bc18c300ff) (WD 45 (jI 2290579 0x1209da99c75a4d60225c112f819c76a9861bd4c518771508d8a98639fd9c79413b19ae0a4c8cd7957244bc489780ff) (jI 2426003 0x448a4704523a9a2bc0338e0d15f0413b9609dc1e45e0bf670b00bf0e73961e45e39fe8277d0727106a3e063cde2d15e168af01ff))) (nNM 0x250d47c61c9c14ce3c119c7059c7c14d572e09dc1bd0f06291c3e0ff06290586f43ce7ff355eac5238fdfae199c786671e07df)) (WD 37 JAJ (nEA 0x12b85e2b85f176f244bc23ce2c4bc28971a25d6801e2ce3e3ce71a89f8e8218b38fb9ff89780cfc4bc6e41ef12f03ef))))))) (WD 35 (WD 32 (WD 22 (WD 51 (nAz 0x92e1712e17875f736fb722ec61897f1897f0784f208970112fe75f73144fb720f733edf6e07fede5d4225c09fc75e82cf) (nBV 0x26e1706e17211cc2472703afc41afc406b042225c06ebd92ec62586915a7625c83ee67ee4e02bb1bead04cbbaf271d7b059f)) (WD 26 (nHe 0x49452385148e8791798393815e87857a1e044bf88338e0897f90df6e9413bbeac5ee6fedf6fed1d5ca897f5eb0e4e32c7059f) (nA0 0x153148f8c523f10e42b7272152014548050f38859c780f38b425496d61c89c232ed61c9d410737e95280ef98b05f389704ef834f))) (WD 44 (WD 39 (WD 81 (WD 72 (WD 73 (jI 533773 0x20814104ada8e8336c7f8f815837fcac085f) (WD 49 (nN4 0x42048413429653db1fd4682df94aaa085f) (WD 79 (WD 82 (jI 533773 0x20814104ac3168e8336c3f935837fcac085f) (WD 42 (WD 45 (nH8 0x8aa814f4d97d29b40b7ec853ad5040f) (nF5 0x119cf6bc73daf50f388459290bb7961355f14d57cc9aaf326abef889518a4b26292c6e7e9aaf835f2aeb458e89023e105a846f)) (nHj 0x4ae170570b8fc83c0018e1e657095d30244bc1225e1889705995f0eeef5673036c7fccae8b777e0dfe833f8f7db9afd1c3ccae085f))) (WD 48 (jI 2229264 0x598a478c523ddac380d15f61c9c899c7c4ce3e6338f319c7dc13bdb8f8f38b4ce3e0b7fac84301e9756b7858f) (nRZ 0x249148f12291f1a2bcc72702ce3c2ce3c6671c6671d6413bddac39b69f225fface3c0b7f02698d5273d6b7058f))))) (WD 49 (WD 83 (WD 36 (WD 48 (WD 22 (nJr 0xe0dbe12e170970ba1d0fc6e2de22d0e0c4bf8625fc0f09e20897008978806dd6ebeeb720f0b907b5bfbc27845fdbcb9c581ee0dbf38ebd059f) JAK) (WD 51 (WD 22 (nJr 0x1c1b7c25c2e12e1743a1f8dc5bc45a1c1897f0c4bf81e13c4112e0112f100dbadd7dd6e41e1720f737f784f68b03c6de5ca0dbf38ebd059f) JAK) (WD 42 (WD 45 (nCs 0x4a6804f0d8073ba284411a8127) (jI 2020373 0x276df86e17c6e17e2ce0cd984479c5179c50d410a25e044bf21b7aee98c63af66ab0c5c046b7fa8204bf95f05607c08fa950adbf040f)) (WD 22 (nJr 0xe0dbe12e170970ba1d0fc6e2de22d0e0c4bf8625fc0f09e20897008978806deee41e1720f6b7f784f09bf16071bafbb6de5ca0dbf38ebd059f) JAK)))) (WD 22 (nHa 0xe6df04b85e12e17a1d0fe3716f88b43a4784f8912e044bc20db96ebef5b907c2e41f6b7f784f84dfd81cf897f86de5e536fa71d7b059f) JAK)) (WD 48 (WD 22 (WD 43 (WD 84 (WD 85 (WD 47 (jI 394505 0x120999148953a9fc0a380adf) (jI 2823188 0x41c9185111ae13dce9961dd498087da14246144d355e14d57846b84f126ab81355e421f68407fc55c07e5a135bfac3b6425f8d709ee914f3ef53da48c28840f)) (WD 45 (nCR 0x81c371ff81268042a42) (WD 86 (nMu 0x43bc0ec73dae39ed772615845f210229069aaf14d5799355c1355e43c0eba9eb8cf32de3e6233ccb6afedef20a7ef2de11003815f08a4040f) (jI 2229267 0x2273dae39ed772615854f5d09aae69aaf14d5799355c1355fd53d719e65bc7cc467996d5fc9aae147c781c2b6cf11003815f26ab840f)))) (WD 47 (jI 263438 0x80804203483d6c3f2e82ffc10e54081f) (WD 42 (WD 45 (nKZ 0x895489e9b0fd5e82ffb2819099a081f) (jI 2622483 0x419be22f1be22f508f98107fcc0adb6142372f346e5f146e5f32372f046e5feadb6118b37198b3716b7e46e5e137c6e1b45075b4422ca40af91b97840f)) (WD 45 (nRk 0x212d709eee99613752754d571cd57866abc2d709e29aae09aaf018f3cb436bbe9aae093ed709e70fb422ca57e3229e737a9fd4d57040f) (jI 2229523 0x2139ed70e7b5ce4c2b054f5c84d571a6abc29aaf19355c09aaf84f32cf1f310cf32dadfc9aae137e3c0e0adb3c220070d4f5e64d57081f))))) (WD 82 (WD 84 (WD 85 (WD 47 (nJs 0x736f825c2f0dbcbd0e87f2603c1b68e91e13e244b8112f0836e5bafbcae6ef4b907dacfe25e08bfb7978625ffd36fa71d7b059f) (jI 2557204 0x439074786f75c706a3068eac0ed7f1083a3c208c8099c782671e0deeb82338e019c789dafe9f13a8b229e6abf97a8f097fbdd73cce3cd20e8f081f)) (WD 45 (nCR 0x81c371ff81268042a42) (nRK 0x21d49f05148f0a291e7658c0360fc8a4f879c7839c786ce3819c784293967147be799774bf3b701210bc25eebd549f4e8d53059f))) JAL) (WD 36 (WD 47 (jI 1671 0x30071b1fe32a4) (WD 77 (nF4 0x494523c5148f5358225d6852aeb0d9c7859c78cce381575b4781c9fd825694456832c5a0cb6bbf57592bdd7cf81d04ffabac027fac3982cf) (jI 2422292 0x3125c2fc12916a4113631112f83897e0625f8128080512f80897e3889b196e41fc1720fed77f44be272893b2808172a20129c5aaa25f271d7bec))) (nQw 0x125c2f04b85e414fec4aa4811380744b802a9388cb113d4b1ee41f6b7fd5249e58db9e740fe8c6c4bc3d5249c75eec)))) JAF) (WD 53 (WD 42 (WD 45 (nCs 0x253402786c035dd01de9a11044157) (nBH 0x47527c3148f18a47c360fd149f1e71e1ce3c6ce38338f10a4eb71478bc27df5050bc27dd0fa57e1cb1ca76e05085e05fd49f040f)) (WD 36 (WD 45 (jI 2016276 0x1db7c2b85e2b85f236e37f077714718970112f90dbb5d7ddee98c5d7ddaefb8a3843f7dc71dea75dec0960780ff4ee776df040f) (nBH 0x47527c3148f18a47c360fd149f1e71e1ce3c6ce38338f10a4ed784fbea0a1784fba1f4afc396394edc0a10bcdc51e04fd49f040f)) (WD 47 (jI 1671 0x30071b1fdd16f) (WD 45 (nHY 0x1f6f8570beaa7936f9d70bc444bc0897c8dbb5bbbde790c5bbbdd0fb4578ddbf8ae179b8808c41f9f075912fbedf040f) (nAb 0x23d27c3148f18a47c360fd293e9ce380ce3e45276bc27dcd4162f09f743f2bf09963d5db8142179b8a3ecce3ef49f040f))))) (WD 82 (WD 84 (WD 85 (WD 47 (WD 22 (jI 2147603 0xf12e0970bc34ccf43afbc912e0d38b48f09f144b80225f73afbcac7ff4b907daafe25c0ffe225f5bc27ef6f2f2c4ba71d7b059f) (nAL 0xc020041a36fff3a4262c)) (nF4 0x1eac585c51aa67992ac58440d15c518444b8089792679add7d9ee9885d7d9acfe256e0ffc8979df71877a985c51807f8a8b6d58b040f)) (WD 45 (nCR 0x81c371ff81268042a42) (nHn 0x89fddf873daf8e7b5f53504106720af7169eefd24d57c1355f91eef5db96b19fc7333f8e5ccfa6abf922ca6b64b42abc4c0bffbbf040f))) JAL) (nBU 0x24c523c6291f0e28f4671c2a021d9c70671ee71478bc27df5050bc27daffb38e073f9c79d2bf0e58e7f3bc05fd9c7040f))))) (WD 84 (WD 85 (WD 47 (nRF 0x39b7c22e178a999f0743fa1b7c2a55e8c4bc312f01e13e4897044bc41b759d7dea62478a3af6e97e019b33c27c0bfade5ea6df040f) (jI 2557204 0x439074786f75c706a3068eac0ed7f1083a3c208c8099c782671e0deeb82338e019c789dafe9f13a9adfe5ea3c23fe453c3bdd73cce3cd20e8f081f)) (WD 45 (nCR 0x81c371ff81268042a42) (nBH 0x47527c3148f18a47bb2c606c1fa293e3ce3c39c78d9c70671e2149d6e28f15eebbea0a15eebba1f801ce76e05085e05fd49f040f))) (WD 45 (nBV 0x4dc2e0dc2e280ee1741622151c6897828978644b810a8f274167cd560c75edaffd0a8f7741782dfff3ace65627fa38a8547081f) (nHk 0x119cf6bc73daf506a08448ce0b72d509aaf34d57c5355f326abc1355feb72d46398798e61dadf9355e117c8b2971e0745389902fe4d57840f))))) (WD 55 (nG 0x86e8a2) (WD 49 (WD 48 (WD 22 (WD 43 (WD 42 (WD 45 (nKZ 0x112a913d39bfa4d1b2819099a081f) (nE8 0x829be22f0df1179423e6020ff980adb61211b978d1b97c28dcbe32372f02372fbab6d843166e298b37172bf2372f98dc3685075b421165352372f081f)) (nHj 0x225148f0a291e5358212eb424abac1b38f059c786671c055d6c8f038f69444b4196e47f57589f03a1af75ebfd829d5d64f5873059f)) (nRK 0x24970be12e17ca025045973939390e25f0625f0d12f00e4e7250124e2d27b8aa2e47fc9c9250138d549274a2579394e3af7059f)) JAF) (WD 36 (WD 51 (WD 22 (nHZ 0x92e170970ba1d7dc6df6e22ec60c4bf8625fc0f09e2089700897b9d7ddee41ee47e112e7784f68a27c6de5ca112f38ebd059f) JAK) (WD 42 (WD 45 (nCs 0x4a6804f0d8073ba284411a8127) (nAB 0x24c523c6291f0e28f4671c79c78738f1b38e0ce3dce28f1784fbea0a1784fb95f671d695f872c72a8081f3bc05fd9c7040f)) (nB2 0x1370b8dc2f0c34a3938ea020912e0897810fbb19ec5d1bb19caf912eea021b48839253a89e6c34d85a8e44b840f))) (nBU 0x498a478c523e1c51e8ce3854043b38e0ce3dce28f1784fbea0a1784fb95f671d695f872c73f9de01ff9c79d9c7040f))) (nAB 0x14ae17c570bea025074a202cb9d39391c4be1897c689781c9ce9404a71693a577dccff272950138fc7ac0dfbf47d7939040f)))) (WD 87 (WD 49 (nCQ 0x1e006abf25b1) (WD 84 (WD 36 (WD 85 (WD 83 (nDN 0x739cec4523cedb38a18b0512ff144bfc3c278844b8089790a27a7afb9d1d7b6bbfb89c7e13c10fe019b027eb85ceb797a9ce7040f) (WD 48 (nJ5 0x8f5add6ab17c0ae37a56b70d0f40b38f0b38f199c70338f23cef4f1474f590b6afe6eefcd4a77849f9e65e047c8a47ed6b7040f) (WD 42 (jI 398223 0x5005dab003f0024d6f92a08badaab0107) (nHk 0x10e8213d8985610553a2084e2796f09355e24d57989aae04d57a16d9f69e65ba3e6229e65b55f0801cfdf670abea9ebab3dafa8213840f)))) (WD 45 (nCR 0x81c371ff81268042a42) (nA0 0x83fbbeb2615c288bf4f77c69aaf8a6abe64d57826abe47bbaea7af19e65de3e6319e65daafc00e0a7f64b058c8f9cf6bf7ddf040f))) (WD 88 (WD 47 (nAD 0x8410cc222442a6b7fc4f45e46) (WD 45 (nJs 0x87a4f837baf39a8c1a3ab84a4e1d27c7bdd78738e019c7c45275789d6d57e671f09bf914f8ef75e3ee4287ca9ef338f9e93e081f) (nBj 0x20feefac98570a22fd3ddf49355e09aaf91eeeba9ebc6799778f98c679976abf003829fd92c16323e73daf54d57dfddf040f))) (nBj 0x107f77d64c2b85117e9eef86c9639355e09aaf91eeeba9ebc6799778f98c679976a7f9ed78c00e0abec64780ff4d57dfddf040f))) (nBU 0x804fd963038a3d19c70a8081ce3c39c78d9c70671ee71478af75df5050af75dadfb38e08bf003a7cef4c523f59c7040f))) (WD 36 (WD 88 (WD 81 (WD 48 (WD 72 (nHe 0x39a3af4060981a03d0451220912fc244bf18897c301e90a8d51703ed7ce605a8fcfd1eb407a468d520dfef4944ae17d680f4085f) (WD 22 (WD 82 (WD 84 (WD 85 (WD 47 (nHa 0x736f86f09f43a1fc86df06957a18978312f01e13e244b8112f0836e5bafbcac48f4b907dcffede5e1784fbcb85ed36fa71d7b059f) (jI 2557204 0x439074786f75c706a3068eac0ed7f1083a3c208c8099c782671e0deeb82338e019c789dafe9f13a8b229e69ff338f165ea3c25fef75dd20e8f081f)) (WD 45 (nCR 0x81c371ff81268042a42) (nHn 0x113fbbf49a820c8ce057b8b4f77e34d57e29aafcc9aaf826abf23ddebb72d631cc3e6c4b189165374ff64b42abc4e73dafefbbf040f))) JAL) (nHg 0x24404a04597389c9c83897c0c4be0d12f0072738940489c5a47b8aa2d47fd2884f2724ca027bd549225c2f9bc9c938ebdec)) JAF)) (WD 51 (WD 22 (nJs 0x736f98e87f316874312ff0c4bfc0f09f1225c0897841b725c5be175f7bdc83ee67ef09f6d81c92e179ede5e536fa71d7b059f) JAK) (WD 42 (WD 45 (jI 394121 0x129a373c023e94411a8127) (nAb 0x23d27d8d83f4a4f8cce3e2671f3ce380ce3e45275b8a3c5c83efc050b907daaf98fc137ccb1eaedc0a10be6291fb49f040f)) (nAc 0x47a4fb139968826d337c04df012c968e71c0671f2293b5c83efc050b907daafd47011fcb25aafa31742179a9c6d6291fb49f040f)))) (nBU 0x804fd963038a3d19c70a8081ce3c39c78d9c70671ee71478af75df5050af75ce00735df671c127fcef4c523f59c7040f)) (nAB 0x11d49f5b2c606c1fa293e13b7039c78738f1b38e0ce3c4293adc51e2bdd77d4142bdd73801cd3fe291e15fd085e05fd49f040f)) (WD 88 (WD 48 (WD 85 (WD 47 (nRE 0x744b8cf09f83afbd112e1538b50f09f244b8225ee3afbd4c7ff1475ede019b6abe897049f5bcbc4f09f01fe2e17ac4bce897040f) (jI 2557203 0x10e41d1e1bdd71c1a8c1a3ab03b5fc420e8f082320b7bae08ce380671e276bfa7c4ea2c8a79a7fcce3c597a8f097fbdd754ce3c720e8f081f)) (WD 45 (nJw 0x5013fcb1c0aefff671e0338fcb38f5b8a3e2a354cccbb628f98b53f6a086ce3f84ff2e142ad6fcc523ea671f848f) (nBj 0x53d27ebcb1c0d83fa527e9ce3c0671f9149eb7147c546a999976c51f316a7ed41029fbb7214217e6291f5338fde93f040f))) (WD 47 (nCn 0x276df8f5048b38346df856a0d350428978112fc86debba6318ebd9aac317011d1fea08b18c4dc2faa25f8a950adbf040f) (nAc 0xcfb7f0bb7150c834dbf9ddb81225f8225fc8dbeb8d218c75ee6ab0e3c05353fb50026fae3d45db8566fccd4c15512fefb7f040f))) (nJ5 0x89fddfa4d410646702bdc5a7bbf0d92d39355f04d57e47bbd76e5ac63987cd8963122ca6d47f3daf857f55e2603fd355fbfbbf040f))))) (WD 49 (WD 81 (WD 48 (WD 72 (WD 73 (jI 656908 0x2100340422626a432369fd07a018da97d010bf) (WD 26 (WD 82 (jI 656908 0x2100611310504a0148646cffa138da97d010bf) (WD 39 (WD 47 (jI 263438 0x280d1122112056dbf2282ffa14a54085f) (WD 42 (WD 77 (nRM 0x2128a47828a478a6b0412eb42255d606ce3c0b38f06671c02aeb677ec11ed065b5bfeaeb095eebc7781cb7c0e8b69445eaeb0bd61cf4) (WD 43 (WD 45 (nKZ 0x8955bd7d4502dfd1b280a09099a081f) (jI 2561299 0x493ccef0799de2a73001b26d01de122157be0aaf7c32af7831496614fe394a292c862e97c6842eada7e8a4b319fc7305ff4f19f2c5f11745259085f)) (nGN 0xa683c38c130da76f4e0638698ac10f))) (jI 2360852 0x449148e394a121175a040671e08671e09148e08338e0f4d220bda204ba6902ad468da7f74d211f6886d78c0410ce3c12291c9a9f85174d20d6b0e74))) (WD 43 (WD 45 (jI 533773 0x50914b6f5f9180b7eb0a433280a429ac081f) (nRv 0x3a023eeb210485d2103e1b2e2039f0c073e34073c680e7ad18a6b6fff01cf817fc03c8ea8f108449550914966e566cf84ef)) (nHg 0x24404a04597389c9c83897c0c4be0d12f0072739d8b48f71545adffc9c91a02569404e1aa92274a20e5c2f9bc9c8b8ebdf4)))) (jI 656908 0x4200c22620a0940a46d3fa118da97d06a74))) (WD 26 (WD 43 (WD 84 (WD 85 (nAL 0xc020041a36fff3442e40) (WD 73 (WD 45 (nT 0x68106c3fc00a1b0b21) (WD 90 (WD 91 (nAL 0xc0203c6c7fe6d8042e40) (WD 92 (nT 0x68106a7f00c0102721) (nNd 0x209f8b7e1be22f8df117d51f3013fe6029a7c69c5bf1a372fc51b97e646e5f046e5ff56db0c62cdc6291dbb78b371b4bfa37e812f9c5bc0efd165202bfc5bf040f))) (jI 2622483 0x419be22f1be22f508f98107fcc0adb6142372f346e5f146e5f32372f046e5feadb6118b371141d6d78b37169fe46e5e167c6e1b4c22ca40af91b97840f))) (WD 45 (nOT 0x92b74ff66556a0190a60440a56) (WD 90 (WD 93 (nOY 0x1102110a1280a4646a3f8950147e938ae8085f) (WD 86 (WD 92 (nOB 0x38c1008041a9fc167421) (nNd 0x413f16fc37c45f1be22faa3e6027fcc0534f8d38b7e346e5f8a372fcc8dcbe08dcbf238b7aeb6d863166e3148eddbc59b8da5fd1bf4187d165202bfc5bf040f)) (jI 2561299 0x493ccef0799de2a73001b26d00bd75e48f1086abdf0557be1957bc047887722da5b55fe418cd8f10b2c831031fed7e39e6d260a2f89d63c42081f))) (nKI 0x3a92b367c4acd9f575908242e908206556880e78e039f0c073e34073c101cfb9032ab6b7e80e7829fc59b8ea6418854b25093f8e6057d01cf040f))))) (WD 45 (jI 533773 0x50914b246e3f97582dfa433280a429ac081f) (nKI 0x3a92b367c4acd9f575908242e908206556880e78e039f0c073e34073c101cfb9032ab6cfe80e7823fc59b8ea6418854b25093f8e6057d01cf040f))) (WD 84 (WD 77 (WD 85 (nAL 0xc020041a36fff3442e40) (WD 45 (jI 2287121 0x1370b81b85c280ee0c8970e8978144bc1912e010a8f088971edfb8b37dbdaaff0a8f9ffa3893a0bf527a865475ef4) (nRh 0x103bddf04cf6bc267b5e5f09e1234ff91eef8626abe11355f1cd57004d57c43ddcb488ef79a8ffb65fa398783ffac960552baef77cba095b069f))) (WD 39 (WD 94 (WD 47 (nON 0x1a00cc432485128151834ffccd024fcce334085f) (nGN 0x5341e1c609869ff013dec0778698ac10f)) (WD 69 (WD 85 JAM (WD 45 (nT 0x4020106c3fcf170b21) (nDM 0x8ea4f85148f14523dd96301b07e8a4f8f38f0e71e3671c19c78852759c51e64217bcf32e33ccbba7f3b7065eeb815f527d746a9834f))) (WD 45 (nQ3 0x4dc2e06e170a03b82e82c22151c344bc0a25e0c897010a8f13a0b32df6f687fba0bf142a3d3fa38532b00cd565d0a8e5c75ef4) (nA0 0x54c523e3148fbe58e07147d338f199c7e2671f9e71e0338ff9c51f151aa44f3bf751aa4d1f316ebf9c7817fd01236a08057f38f040f)))) (WD 69 (WD 85 (nAL 0xc020041a36fff3442e40) (WD 45 (nT 0x4020106c3fcf170b21) (nHn 0x113fbbf49a820c8ce057b8b4f77e34d57e29aafcc9aaf826abf23ddebb72d631cc3c55789bd8963122ca6e9fec96af3dafefbbf040f))) (jI 2287121 0x228714788ce38150100e71e0738f06ce380ce3c71c51e1f9de2eac5f6cbfe58e3d9c766784f8e8a479ace38bd61cf4)))) (WD 45 (nQ3 0x4dc2e06e170a03b82e82c22151c344bc0a25e0c897010a8f13a0b32df6f6affa151d77417dffa38532b00cd565d0a8e5c75ef4) (nNR 0x20933daf099ed795e13c2488ef226ab87355e0cd57869aae04d579c911def351ff6aff4d57047fa398794f038139cf5d355cba095b069f)))) (WD 82 (WD 84 (WD 43 (nFE 0x53ccfe41b1e0561b4) (WD 95 (WD 77 (jI 2553363 0x101deef8133daf04cf6bc5f09e091a7fc47bbe0564b011355f044d57c39aae004d57c21eee6cd47fda0ff412b71a3987841fd52b977bbe2d223bf4) (WD 85 (nAL 0xc020041a36fff3442e40) (WD 94 (nGP 0x825048891a7fb299821f329881af) (WD 45 (nRJ 0x4dc2e0dc2e280ee1912e3a25e0a25e1912e02151e2225cf6fdcb37dbda0fd1d7b09d05f18547c24fff47149ea10b5f) (nRh 0x447f77e0b3daf859ed7ca6a081504ad02bdc593ddf864d57e126abf189aaf809aafc47bbcf2af135cfe39b9ffc730f96c96b3eefcb5b96b069f))))) (WD 39 (WD 47 (jI 2282772 0x39b7c1170bc2a667a0e87f21b7c152af4312f0625e01e13e244b8112f0836e9a3af678066dcffd6f2f09e13e53123ee6df2cebef069f) (WD 77 (jI 2283028 0xc3edfc0ae17e0aa60a3a957a02190626dfc1912fe0912fe0bb7008897e0112fe11b7c799bf25c8b82d07f2d41e377217b76e1ddbf8b4690f4) (WD 45 (jI 2020373 0x1cdbe171479fb88436e336f8e25e189785c51c512e08978836eddc486755df71268bf74c608fd837c1dfb8a39c690daa2da6df040f) (nBH 0x23a93e18a478c523dd9630360fd149f1e71e1ce3c6ce38338f10a4ed5eeb8a10bdd7bae70039a0fea0a0c7e76e00cfa93eb7147834f)))) (WD 36 (WD 83 (nRE 0x736fb0e87f616874512ff144bfc0f09f244b8225e20dba4e2df5b038d1d7b78066dacf9e13e117d6f2f023e2e17e9b7d675f7834f) (WD 45 (jI 2012179 0x7dbeb6f53136e37f07771471112f0225f236ed6a212c0f76a2360df683f74c605fdc51c25f8decdae17aa773bedf040f) (nAB 0x23a93eb658c0d83f4527c79c78738f1b38e0ce3c4293b57bae2842f75eeb9c00e683fa82831f9db8b8a47ea93eb7147834f))) (nCo 0x8f49f5e58c0d83f4a4f85db87ce380ce3e45276af75c5085eebdd732007b41f350586ff8a47a99c7de93eb7147834f))))) JAL) (WD 95 (nRM 0x2128a47828a478a6b0412eb42255d606ce3c0b38f06671c02aeb623c0e32d065b41ff587366aeb13f03abd7baf1da5117abac2ff60b4) (WD 36 (WD 83 (nF4 0x95c2e15c2e8ebee65d8c144bfc512ff0f09e2112e0225ecdf6e5289e3475ece019b18066dadff84f08897043f5bcbc0ff88975f5f7034f) (WD 77 (nQr 0x12b85e15c2f3aec6830d2272707a02028970225e9513c786910c348b43fac5dde8080a25c956850a3f16a0e8972f0d2069f) (WD 27 (nG 0x8368be) (WD 45 (jI 394379 0x1146b01a4f969501ff10a081bf) (nBV 0x113148f0c523cecb180e28f2338e1e71e0e71e1b38e0671e82f75c3e778efde70c00e687fd4159671c127ea0232ce396e28f069f))))) (nHc 0x44c523c3148f3bc27c0e28f2338e0a8083b38e0671e979de5eeefda0ff505659c7043fdeebef9c78ece396e28f069f)))))) (WD 39 (WD 43 (WD 47 (jI 394505 0x120999148bb1fa2a087c08df) (WD 45 (nJn 0x1f6f85c51ecdb8f6f8c897c4897c5c51c444bc0897c8dbb5d7dc6755d6e98c5d7ddd0fbee38ef538b8a39c690d8a8beedf040f) (WD 86 (WD 92 (nAL 0x38d010381e353fe0b9d242) (nNd 0x413f16fc37c45f1be22faa3e6027fcc0534f8d38b7e346e5f8a372fcc8dcbe08dcbf238b7aeb6d863166e3148eddbc59b8da5fd1bf4187d165202bfc5bf040f)) (nAB 0x126291e3148f87147a338e3ce3c39c78d9c70671ee71478bc27c7cef2ea0a1784fb57f671c127d2bf0e58e55010067d9c7040f)))) (WD 26 (WD 36 (WD 51 (WD 69 (WD 96 (jI 263694 0xf1206020409340c697f9a91cfc1810bf) (nHj 0x10fd37c14523c28a47a198bf274df0778e02ce3c1671e1a485e09217c474dcb74cbdf562fb3fff84f067f9e27457baf2f4df2f5873069f)) (nAp 0x92e1712e17875f736fb722ec61897f1897f0784f208970112fe75f73144fb720f6ebe112e08fde13c0ffdbcba844bdc75e834f)) (WD 47 (jI 1159 0x180f07993824f) (WD 45 (nMq 0x9f6fc2e28fb36f1edf8c897e244bf1714788897c0897e46ded475e8ceabdd1d7a7c0473ffbd4f171479c690ccba62e2a2fddbf040f) (nA0 0x23a93e14523c5148f8360fd149f1e71e1ce3c6ce38338f10a4eb38a3cc842fbab17dcffe58e53b706784f815f527d7ac39834f)))) (WD 83 (nAb 0xe6df0970bc4b85f0e87f3716f9168751e13e4897044bc41b75bafbcec0eb720fb59f784f85df897f8dbcbd4dbeb8ebd834f) (WD 53 (WD 42 (WD 45 (jI 394121 0x129a37bd01dea440804157) (nBj 0x8ea4f85148f14523e0d83f4527d2ce38338f10a4eb38a3cc842fbab17dcffe58e53b706784fee71e7527d7ac39834f)) (nAb 0x1cdbe12e178970be34424ade1ddb8144b8225e20db807fd81d6e41f6b3eedc045f29b2c9687477b2b1291cdbeb8ebd834f)) (WD 47 (jI 2143507 0x1f6f825c2f0d333d0e87f26df06957a4784f88225e0112f88db96ebef7b907dcafc44beb784f95891f1b797976f971d7b069f) (WD 45 (jI 2143251 0xfb7c25c2faa9e4dbe72e178844bc044be46dd7c1c6883fb720fb95f112fcaedfc4b85e6710133777815fdbeb8ebd834f) (nBj 0x47527c28a478a291f06c1fa293e9671c19c78852759c51e64217dd58bee57f38f4e58e53b706784f815f527d7ac39834f)))))) (WD 95 (WD 47 (nHa 0x39b7c12e1786999e8743f90dbe0d2af4312f0625e03c27c48970225e106ddb720fb41fc75ec2ffde13e56247c6de5e536f96ebef069f) (WD 45 (jI 2143508 0xfb7c12e17aaa789b7c3112f8444be12e1784225e0112f88db9e883f5b907da0fe3af6177ebb7f0970bc6710119bbbebb7cbe0e069f) (nRK 0x10ea4f828a4785148f41b07e4527c3ce3c1ce3c3671c0ce3c2149cf210bd7562fb41feb0e6177f9638a76e06784fd549f2ce28f069f))) (WD 82 (WD 84 (WD 85 (nAL 0xc020041a36fff3442e40) (WD 47 (jI 2290965 0x12b85c15333d047dc3b6ce14316048978244bc0f09e1089700897858ffd3475ec700cd86019b6affc7ffc36d9c127fe13d75bcbc76d9cdebee069f) (WD 45 (jI 2155541 0x1c6df0dc2ea153c836f8d12f0a25e1b85c244b8112f1036eddddc2883f3d15c7bbb9a2fc1bcc2efaedfc6e171f100033e36fac707034f) (nAc 0x11e93e18a478c523e1b07e949f199c7c4ce3e79c7019c7c8a4ed784f8a10bce57e3784fb45f47c585df32c7abb70067e93eb7147834f)))) JAL) (nQ3 0x426291e0c523c8714788ce38150100e71e0738f06ce380ce3c83c27c1f3bc1a57e0de13ed17f47c5b2ce3821ff9639f671c5b8a3f4))))) (WD 36 (WD 51 (WD 26 (nAb 0xe6df63a1fcdc5be45a1d1897f8c4bfc1e13e4897044bc41b75bafbcec0eb720fb99f784f817f2e17bdbcbd4dbeb8ebd834f) (nCn 0x4edbf659c19b30852be0bce28bce286a08512f0225f90dbdb1d7a2b03ef1d7a6e02399fd4100bfdc2fba950adbf5dd31834f)) (WD 42 (WD 45 (nCs 0x4a6804f0d8073ba284411a8127) (nAB 0x47527d8d83f4527c79c78738f1b38e0ce3c4293adc51e2f09f14217aea0a1784fba1f4afc396394edc5c523f549f040f)) (WD 83 (WD 95 (nJs 0x39b7cc743f8dc5be22d0e8625fe1897f81e13e244b8112f0836e7d81cb720fb41fc75eeef09f0a3f75f794b85e7b79794dbe081f) (nHU 0xedbecab3e668e28560b6af16d5e144e28970225f21b76c96f1581ef25bccf9cd07d08405fe89c147ec87adc2fd6df040f)) (nQP 0x38dbf8d10a2b786129084a4276e0912e08979036fb6870ac0eb2be8da1cd77cedc087ea8e0d3656decadc2fa36f840f)))) (WD 83 (WD 26 (nCo 0x736fb1d0fe6e2df22d0ea3c27c912e08978836eb75f79d81d6e41f6b3ef09f0afe5c2f5897f8dbcbd4dbeb8ebd834f) (nEA 0x4edbf659c19b30852be26a08512f0225f90dbdb1d7a2b03ef1d7a6e02359fd4102bfdc2fabce28a950adbf5dd31834f)) (WD 53 (WD 42 (WD 45 (nCs 0x253402786c035dd01de9a11044157) (nCo 0x11e93ec6c1fa527d39c7019c7c8a4eb71478bc27c5085ea6a0b1784fba1f95f84cb1eaedc5c523d4ce3ef49f040f)) (nB2 0xe36fe34428ade39db8244b8225e40dbeda1c2b03acafa368735df3b7021faa3834d95b7b2b70ba84a4e36f840f)) (WD 47 (nD6 0x5c6df9bce28b3828c07c67d0a1a822225e0897c81b7ddd3118ebd31d78c701359f44be11fde71290d29b85ee295146df840f) (WD 45 (nHY 0xfb7c2b85f553c9b7ceb85e2225e044be46dd7c1c2ddde3107eb3c862dddee67c897dda2bc6edfc570bcdc4040cfedf040f) (nCo 0x11e93ec6c1fa527d39c7019c7c8a4eb71478bc27c5085ea6a0b1784fb99f338fbcafc2658f576e2e291fb49f040f)))))))) (WD 55 (nG 0x86e8a2) (WD 26 (WD 43 (WD 42 (WD 45 (nH8 0x22aa89d5fa9b2050913ad5040f) (nE8 0x829be22f0df1179423e6020ff980adb61211b978d1b97c28dcbe32372f02372fbab6d843166e2141d6d3c59b8b95f91b97cc6e1b461165352372f081f)) (WD 48 (nRm 0x94f33bc3ccef2a7300364da02f5d7a478846abdf0aaf7c655ef023c43a320c4eafe3c429c8318f6bf1de6d26145f13145b4b027f1e21040f) (nBV 0x226291e18a47a1c51e4671c150101ce3c1ce3c3671c0ce3d0784f87cef1750505e13ee57ece39695f8396396e28f9b38e081f))) (nAb 0x4970bc4b85f053fb4aa4844e018978625e344b80aa4e8cb14f52c679d5b907dc8fd52539636fe8c057ea92b8ebd834f)) (WD 48 (WD 95 (nHj 0x1128a4785148f29ac10975a1255d60d9c782ce3c3338e02aeb64781ccb4196d07fac3984ffd5d627c0e86bdd79da512f5758bfd82069f) (nAB 0x93148f18a47bb2c607147a338e1501039c78738f1b38e0ce3c043d7bae3e779d7bae70039a0fea0a09fece3816fb38eb7147834f)) (nAB 0x126291e3148f87147a338e1501039c78738f1b38e0ce3c043de13e3e77975050bc27dcafb38eb4afc396380ffb38eb7147834f))))) (WD 40 (jI 398088 0xd017e3561976bd4287) (WD 45 (WD 38 (jI 2143251 0xfb7c25c2f70ee336e3dbe3112f88897cc225e0225f236e027f1d7b74bffceb748708af7fddd05e65c2f53f47aedf040f) (WD 47 (nRF 0x39b7c22e178a999f0743fa1b7c2a55e8c4bc312f01e13e4897044bc41b759d7dee8ebdba5f8066ccf09f53123c08fade5ea6df040f) (nAc 0x736f84b85eed1f186dc66df1c4bc312f09fa3c512e08978836e027f1d7b74bf7e5b33f479bd8844cce741779c4bd66df040f))) (WD 80 (nBH 0x23a93e18a478c523dd9630360fd149f2e71e3671c19c7885275b8a3c57bae2842f5d4142bdd76c7f9c781efc00e73b70067d49f040f) (WD 91 (nAL 0xc0203c6c7fe6d8042e40) (WD 97 (nBj 0x26e170dc2e836afe112ff144bc0784f9112e044bc444bacebef3739c68ebdb45f3c27ee25f053f8066dd3cfd027eb797846f) (WD 92 (nJn 0x3edf0ae178ae17bb7a989b71edf2912f8b8a3888978112f91b76b5109607add318b51341f714798d2102fe9dce0f7d837c10fedf040f) (nND 0x227f77e1cf6be39ed7d4d410646702bdc5a7bbf1a6abf14d57e64d57c1355f91eef5db96b18e61e2abc4de3987b4bfb25a0abe4594c10ffbbf040f)))))))))) (WD 72 (WD 55 (WD 39 (WD 47 (jI 525585 0xd00662192428940a84420350e845b9fe410fd1e7b4085f) (jI 664722 0x152813c32604100914429086e7cf021f9c383347021f)) (nFz 0x2029ed15ec39382671e2671e6338e6338f704ee312fe2ad6e68c9e3802a312fedcfcce3c20fc523baa93846f)) (WD 32 (WD 36 (WD 31 (WD 71 (WD 73 (nIL 0x38444c98392037a9128d4e916e3d0c9809fd01f7) (WD 74 (nIL 0x38444c983925005f52251a9d22dbfc390a3d01f7) (WD 44 (nIL 0x1c22264c1c92802fa91aa748b73f2601af4033d01f7) (WD 49 (nIL 0x1c22264c1c92802fa91295c8b73f26015f5047d01f7) (WD 75 (nA0 0x9b85c370ba08e614727075f886bf1035822225c06ebdf30d27475edb8f968262e4e06ec602df2ec6c6019b969d805ff75e040f) (jI 398221 0x286060054680db755023e400ff)))))) (WD 76 J6 (WD 49 (jI 2290834 0x4970bc170bd4f100044bc1e204135c0b35c008e618597314702e08e619b5f393834d70c0b7b1c17867800da749bc4001ff) (nAp 0x39b85f1b85f893f240ddd3594115941014812225f044bfe93f2188d011ef4317b3388d06d7e649521bba0afd160010f912f840f)))) (WD 76 (jI 132619 0x8044441a6e7fe9138c0be) (WD 49 (jI 2155412 0x4b85c2e1767270ec6e0225c1fa3061a55869047308b2e4a381611cc26e7e1a6021dc9c5638280ced9f03dc449fa2363700ff) (nAc 0xd370bf1b85fc49f951bba359418aca0c29022225f8225ffa4fca311a11f7a0ef66388d0b6bf324a829f6eead1602087c897e2ddd03ef)))) (WD 49 (WD 76 (nDT 0x64b8040305c08daffcd636c6) (nBj 0x2a6291f18a47e18e0bb490859c78248514298b742945c83f122aad780b0b907edafcabad7214cc23f9e58a3d2615242040f)) (nB4 0x498a478c523e209dedc9c2671c59c7019c7fa09de2df6f13cefaca942df6f743e707019f4d5789f3cb9c7040f))) (WD 49 (WD 31 (WD 76 JAN (nAz 0x195c2f15c2f819e0c225f1112f144bf1338fb4d701748013f925b487174806d7e3938ece3e0b7de5880dfc668b912f83ef)) (WD 76 JAN (nAp 0x195c2f15c2f819e0c225f1112f144bf1338fb4d701748013f925b487174806d7e3938ece3e0b7de5880dfc6689912f9912f83ef))) (WD 31 (WD 76 JAO (WD 44 JAP (WD 73 JAQ (nMn 0x298a4718a4787b88455d6329cb129cb109c3119c709825e493d15a0910aa43441135a096e3e649408fd575a592546308c10faaeb084e183ef)))) (WD 76 JAO (WD 44 JAP (WD 73 JAQ (nMn 0x298a4718a4787b88455d6329cb129cb109c3119c709825e493d15a0910aa43441135a096e3e649408fd575a592546308c10fa609084e183ef)))))))) (WD 71 (WD 56 (WD 31 (WD 36 (WD 44 (WD 32 (WD 49 (WD 57 Jz (nD0 0x1370b86e174545e62b582ce3859c70112e2225c0897baa2f0c7de7040431f78c63f71bf0f9f2a27dc897081f)) (nAQ 0x4dc2e37d3c590ec5cf0b38e2ce38144e444b8225fd6438c96ee2108c96ee4fc18fd0f9e52bf02fe44b840f)) (WD 69 (WD 68 (WD 39 (WD 59 (jI 2426386 0x24b85c0aa93f3eabf8222aaf07583c13583f2f137c1d52783338f02c66fc1e9d860d5279bcff89be077a9c8a4d0fcf137c18897be) (WD 58 (nGA 0x125c2e0a86df7cce702225e08897808aabc3ac1e13583f5eb0787549e1912f82c66fc3d3b0c3549e6f3fd60f577a9c34555e0b7fac1e085f) (WD 49 (nGA 0x125c2e0a86df7cce702225e08897808aabc3ac1e13583f5eb0787549e1912f870d40c3549e6f3fd60f077a9d74555ed6337e07ffac1e085f) (WD 79 (WD 90 (jI 2557459 0x70f6fdee0970bf829b526a05c2827eda01fb6a08b7ef4b2dfbd048ebdc923af769ffdbf7baa3530a4e8681fe448d380b13b7723d9e0c4f881be) (WD 45 (jI 525583 0x550110ea1404b81adfd2a409fea14c90412ad4081f) (jI 1673 0x31e6abf84a20301f))) (nNF 0x49b85e0d0dbf7a673b0a25f0512f811557c2d60fc5ac1fd6d60fc71d783897e2c75e365fa1a819b583f0b7a9fbc555f68e0201ffb583f085f))))) JAR) (WD 59 (jI 394123 0x1990161d0023b393e016f1b100ff) (WD 22 (WD 98 (nHa 0xf49f04b85e147890cfbb2527c736558512e044bc229396da0b091e0923c06c949677fa13a84df9292fa7d3bbd27c1897a2f9b3059f) (jI 2426389 0x60ebb1bc150a9e0a53b32576341aec6f0de13c0bc278118cd02e9e2c0e9e2e12ec68dd1140726221744501d59819dffeb8d7b65e7688c66b55d8de9d16eac)) JAK))) (WD 49 (WD 57 Jz (nAB 0x295c2f8c75ee14b7299c78522f288168912f044bee52dc8a3af4c9ed2a3af4ce02375fce3c05fca540e51a05ff9c78625f03ef)) (nHS 0x4dc2e1e0fd1643908970a86c144bc289780a271112e044bdd643864b738842192ddbcfc897c944ed0f9d2513dc897081f)))) (WD 58 (nCp 0x24b85c1865fef5bf7a44555e1d60f09ac1fbea93c56337e1e9d861aa4f38ffef5386f5b3eff0de7e26f93ac1e07df) (WD 59 (WD 60 (nCp 0x24b85c1865fef5bf7a44555e1d60f09ac1fbea93c56337e1e9d861aa4f38bfef5382f5b3fbf0de7e26f93ac1e07df) (WD 61 J0 (WD 49 (WD 62 J1 (WD 63 (WD 64 (WD 65 (WD 66 (WD 32 (nAQ 0x4dc2e370bc590ec5cf0b6ae2ce38144e444b8225fd6438c96e2a27a8842325b987cedefc18f087e44b840f) (nMT 0xea4f8dc2e370bc4ebe8a4f8c07c2dab9144e444b8225e4293dd90e325b8b2eea2108c96e61f3b7bf6d5c21fa93e289783ef)) (nHJ 0x1273ff0141e4)) (WD 26 (WD 32 (nEv 0x4ae178e1a510f1719c70e71c2d150a25c112f743c58e4602a7f6eff7629b12dffeb5a1743507fe8975aa59834f) (nAc 0xf49f0970bc51e2867dda527ce6cab144b8225e2293adb416247809f4edda4762c9496ffe4a4b1a13a83ffa4f8625e97cd9834f)) (WD 32 (nD5 0xcdc2f1b65b174c58a960b38f1671e040b488978225f021f1d7854d0bd56111c04dffc08088a5407fe44beee98834f) (nD6 0x5d49f8dc2f1fd1ee20582970a293f15c7ce44bc112f90a4fd7e8e2423deebc09e30703e6a08512f83df527e2897e6e98834f)))) (nB3 0x4ae171c98f2225d50f10912f1225e0dabc844b8112f2112e6897e5d7dbdd31175f6e0ff7a98b6af037efb8e4ce3858f)) (WD 26 (WD 32 (nAQ 0x4dc2e2c34c13550ce38b38e268a8912e0897f13542c8c0d3faec8c1cd88e07d5ad1e8681df912f752c834f) (jI 2561044 0xc3f73cc295cde2dcb349dcf07dcf33a59f38dd3000ba6064773c69b9643f4c739b96471ff06e07ef5061837b53828401bff73cc2df6f4d863d834f)) (WD 32 (nD5 0xcdc2f1b65b14b718a960b38f1671e040b488978225f021f1d7854d0bc75e31c04e07c08088a54077e44bee96e034f) (nBH 0x9e93f0ae17c63af7091194a4fc3f361102d1225e0897c4527b51d7a20309d1d7a67011c1f94a85ca340d7e93f0c4be952dc834f))))) (WD 63 (WD 67 J2 (WD 65 (WD 32 (nAQ 0x26e171be9e2c8762e7859c71671c0a272225c112feb21c64b714afd4421192ddc0f831e07fc3e7043e44b840f) (nND 0xd3a417f1a153e3eafcd44f90444d821c61a2417f1617a6980245e13c0784fca417ae64918bd5f997abf2e07d50a981ff831a043e905fc4f09f83ef)) (WD 32 (nBU 0x14ae17c70d3426b86338f0e71e168ac28978225f726b8472310a9fdcd52ce79189beff4343ad6c07fe88f6087d12f040f) (nDM 0x9e93f0970be28f1a2e802527e73655c512f044be2293d7c68048f109f4ee6f9b3991e26fbea13a99292e07ff85fb043f49f8625f03ef)))) (WD 32 (nEv 0x95c2f1c34a13548ce38738e168a8512e0897b93541c8c054fecd52ccf23070bf5ad1ba1a817fa23d043e897040f) J3))))) (WD 32 (WD 49 (WD 68 (nCp 0x24b85c1865fef5bf7a44555e1d60f09ac1fbea93c786a061aa4f37bfef53aef5b3dac66fd3f0de7e26f93ac1e07df) (WD 26 (WD 45 (nNA 0x292fd83aa197f4413be18277c2571b854ccf05333ee865fc2827785ec2f3a09de375f7dbbfcee478bf60fb3f5ab2a667ae0e69069f) (nD0 0x1370b86fa74590e8671c2ce380a271112e044bdd643864b70a57e51084325b8c3e771ff063ea5cf64897081f)) (nHg 0xa26291f060e69221a811b53102a50482a5048184482f79001ef2683587209f3963b58721d4106eff94a844d5a6bef20b86a074))) (WD 45 (nNA 0x292fd83aa197f4413be18277c2571b854ccf05333ee865fc2827785ec2f1c1cd23413bdc6fdfb0709dc8f1f9924e7eb5654ccf081f) (nAQ 0x4dc2e37d3c590f0ce38b38e05139112e0897f590e325b8a57ea2108c96ee4fc18fd0f9dcb9e033e44b840f))) (WD 49 (WD 69 (WD 70 (WD 39 (WD 68 (nGA 0x24b85c150dbef99ce0444bc1112f01155787583c26b07ebd60f0ea93c786a061aa4f379feb0783bd4eba2aaf6b19bf4912fabac1e085f) (WD 43 (WD 57 (jI 533775 0x30c21a4c9c07882dee1ffab708be783e0807df) (WD 42 (nN8 0x5cae002a337ff9507fb03250a2407df) (nJr 0xcecaf61b85f0b902a2acfc8caf6344bf0a25f8519642fdb40fdb510caf363af42a8fa78ebd18e02b77fae3d4519640ffccd683893d3657b081f))) (nNF 0x9370bc1a1b7ef4ce76144be0a25f022aaf85ac1f8b583fadac1f8e3af131d7831c046e7f6f53e16b07f98aabf7897e0a1a819b583f085f))) (jI 1836304 0x5a8ee8ab3cccaf0512f0a25e051de5567869df090de5630434efb77f912fb51dda5c7cee1709df)) (WD 26 (nMu 0x1bb4dec570be2644584ebfa34dedd31b22c39a0c39a90d37ada4bc2322211c7eb8c888e63acdcfd4274057ca8320d7da6f6244bf9b935834f) (jI 2286613 0x14f8c186291f1a28ce201bf4c60c266b5899c7e2671f861122f79007bc9918c0d6b0e4496c376b0e4ea08373f295006ff08902ffc60d70d40834f))) (jI 1161 0x180e77e5b9801ff)) (WD 69 (WD 68 (WD 85 (nAL 0xc020041a36fff3442e40) (jI 2360852 0x485c2e0aa93e4955fc522aae09ac1e13583e0955fc4adfbc19549e08eedc1b19be0f4ec209549ed67faafedf5bf78137a9d749a1ed5bf783044bfe)) (jI 2426388 0x61f4dec0dc2f816445113afe134dec3cc6c81c39a00c39ac234de17a4bc04c88809c7e835c9ae199111bdff42744550649d4885874dec0a25fbe)) (nNM 0x898a47043e7c8aa4f11148f8446b05bdd707457c068afeeaa4f1dac39b7dfa291f9bd53836f2e8e04d3c87cf8e8a47c2865e07df))))))) (WD 32 (nEr 0x1370b8df4f1643b173c85139112e0897f590e325b8a57ea2108c96e61f3b8ff063c13fb38ee44b840f) (WD 69 (WD 68 (WD 85 (nND 0x839229f167b5e308d7e1e45fa1229f14649a9cb5c4e73c1ce7c95dfd2c66fc5562fbd4110aac5f6b3ef7a7c10f9387017fe5ae04fe4d57dc914f840f) (jI 2426388 0x31370be0572e5a9750a055cd0157348199ce13e2060667380ede901aa1d07967005ff8c83b7a46b3fcce777fc40c0bcca17ba854e897e17c40c10bf)) (WD 49 (WD 70 (WD 57 JAS (nEB 0x126291c3611ef408c2132384bb7c4bb7eb2edf1b907857d3ca380a1720f6eff48a70976fdf19bc24c8e09fe671e52edf085f)) (WD 26 (nAB 0x8f47786291e3148f8806fa51de18cb0f99581995e451dae2aae2bdd71b71cebdd73e5acdcfd963043fce3cf477af089034f) (nDM 0x53e30618a47c68a338806fd3183099ad698448bde401ef26463035ac39125b0ddac393a820dcfca5401bfc22409fcce3f7c60d70d40834f))) (nAB 0x11e8ef0c523c6291f100df4a3bc31961f32b0332bc8a3b5c555c57bae36e38f0891af75dbdfb2c604bed3eb033f9c79e8ef040f))) (nEt 0x9b85e3c1fe2c87a44b85436a5138a25c0897fac878c96f1a272a10864b799f39bafc4b80cfd13813fa25f7897040f)))) (WD 32 (WD 36 (WD 44 (WD 49 (WD 57 Jz (jI 2274581 0x91e0383ccef8799df46753a480e09b7a217e62c2fcc580a1cb1157be055efc4404bcf284364daa6c9b519183ae37e33a8e59843b953b6180e07df)) (nAQ 0x4dc2e37d3c590ec5cf0b38e2ce38144e444b8225fd6438c96ee2108c96ee4fc18fd0f9e52bf02fe44b840f)) (WD 69 (WD 68 (nGA 0x4970b8353408d57f0355fc022aaf0eb0784d60fd6b7ef47549e0bbb706c66fc3d3b0c3549e6f3f5bf7a1dea75dee200b7eb7ef43339c081f) (WD 49 (WD 70 (nGA 0x4970b8353408d57f0355fc022aaf0eb0784d60fd6b7ef47549e0bbb70b0d40c3549e6effdea7056fdee5ee20d6337e07feb7ef43339c081f) (WD 26 (WD 43 (jI 787471 0x57a29d621aba2c06245588e0fd8067e689daeb9a3583ef) (nDN 0x47e91e14523c5148f8ec3e4e91e154185671e1bc4605e23c8e91ad268732b6ebab17db9fc45b035f8a4602bf03fc3d23d3ac39834f)) (jI 2548757 0x3a7d5ac359b3e359b3f14d3a69ab5849fb2c57b28c57b28c07958c89abc413578c8d5a6c2e908a3b11bc2e9098d22cb73fcea012fc940ec756b4d4244834f))) (WD 59 JAT (nHe 0x74dc2fc2fd6a45bf791085a0c216800b8511fb680fdb575bf78302e20b6ee466a631c0b89bdfc7435139aa4de474087e7eda081f)))) JAU)) (nEr 0x1370b8df4f1643b173c85139112e0897f590e325b8a57ea2108c96e61f3b8ff063c13fb38ee44b840f)) (WD 36 (WD 44 (WD 69 (WD 68 (WD 39 (WD 59 (jI 2426386 0x24b85c0aa93f3eabf8222aaf07583c13583f2f137c1d52783338f02c66fc1e9d860d5279bcff89be077a9c8a4d0fcf583c18897be) (WD 58 (nGA 0x125c2e0a86df7cce702225e08897808aabc3ac1e13583f5eb0787549e1912f82c66fc3d3b0c3549e6f3fd60f577a9c34555e0b7fac1e085f) (WD 49 (nGA 0x125c2e0a86df7cce702225e08897808aabc3ac1e13583f5eb0787549e1912f870d40c3549e6f3fd60f077a9d74555ed6337e07ffac1e085f) (WD 79 (WD 90 (jI 2557460 0x387b7ef704b85fc14da93502e1413f6d00fdb5045bf7a596fde82475ee491d7bb4ffedfbdd51a985274340ff22469c0589dbb91ecf0617c40c1f881be) (WD 45 (jI 525583 0x550110ea1404b81adfd2a409fea14c90412ad4081f) (jI 1672 0xc79aafe128811f))) (nNF 0x49b85e0d0dbf7a673b0a25f0512f811557c2d60fc5ac1fd6d60fc71d783897e2c75e365fa1a819b583f0b7a9fbc555f68e0201ffb583f085f))))) JAR) (WD 59 (jI 394123 0x1990161d0023b393e016f10300ff) (WD 22 (WD 98 (nHa 0xf49f04b85e147890cfbb2527c736558512e044bc229396da0b091e0923c06c949677fa13a84df9292fa7d3bb8dbc1897a2f9b3059f) (jI 2426389 0x60ebb1bc150a9e0a53b32576341aec6f0de13c0bc278118cd02e9e2c0e9e2e12ec68dd1140726221744501d59819dffeb8d7b65e7688c66b55d8de9d16eac)) JAK))) (WD 49 (WD 57 Jz (nAB 0x295c2f8c75ee14b7299c78522f288168912f044bee52dc8a3af4c9ed2a3af4ce02375fce3c05fca540e51a05fe8978625f03ef)) (nHS 0x4dc2e1e0fd1643908970a86c144bc289780a271112e044bdd643864b738842192ddbcfc897c944ed0f9d2513dc897081f))) (WD 69 (WD 68 (WD 85 (nAL 0xc020041a36fff3442e40) (jI 2360852 0x485c2e0aa93e4955fc522aae09ac1e13583e0955fc4adfbc19549e08eedc1b19be0f4ec209549ed67faafedf5bf78137a9d749a1ed604383044bfe)) (WD 49 (WD 70 (WD 39 (WD 59 (nNM 0x92e1705549fbeabf844555e1d60f09ac1faf137c3aa4f1e1a8186a93cddffbd4e0e26fa69343e6c66fd2671eaeb0786225e07df) (WD 43 (WD 57 (jI 533775 0x30c21a4c9c07882dee1ffab708be783c0807df) (WD 42 (jI 398607 0x2e57001519bffca83fd8192850a0c07df) (nJr 0xcecaf61b85f0b902a2acfc8caf6344bf0a25f8519642fdb40fdb510caf363af42a8fa78ebd18e02b77fae3d4519640ffccd683893d3657b081f))) (nNF 0x9370bc1a1b7ec6b07e24ce76144be0a25f022aaf85ac1f8b583fbe3af131d7831c046e7f6f53e16b07f98aabf7897e0a1a819b583f085f))) (jI 1836304 0x5a8ee8ab3cccaf0512f0a25e051de5567869df090de5630434efb77f912fb51dda5c7cee1709df)) (WD 26 (WD 43 (jI 787471 0x57a29d621aba2c06245588e0fd8067e689daeb9a2e83ef) (nDN 0x47e91e14523c5148f8ec3e4e91e154185671e1bc4605e23c8e91ad268732b6ebab17db9fc45b035f8a4602bf03fc2ce3d3ac39834f)) (jI 2286613 0x14f8c186291f1a28ce201bf4c60c266b5899c7e2671f861122f79007bc9918c0d6b0e4496c376b0e4ea08373f295006ff08902ffc60d70d40834f))) (WD 59 JAT (jI 2290965 0x18f95ec15c2fc3c8148559fc995ec3897e0c4bf0632c83fb6807edac46578b624f436d881a8fa1b35ae3b6c46f7fb8f48c6594f0705043fcaf6081f)))) JAU)) (WD 69 (WD 68 (WD 85 (nND 0x839229f167b5e308d7e1e45fa1229f14649a9cb5c4e73c1ce7c95dfd2c66fc5562fbd4110aac5f6b3ef7a7c10f9387017fe5ae04fe4d57dc914f840f) (nQ3 0x1370b8153bf900200b51dc3551c2595e0356781a77c0c39c0cb8f0322881a77cd67faa3bbecaf01225cbcb4eb6a8e06897be)) (WD 49 (WD 70 (WD 57 JAS (nEB 0x126291c3611ef408c2132384bb7c4bb7eb2edf1b907857d3ca380a1720f6eff48a70976fdf19bc24c8e09fe671e52edf085f)) (WD 26 (nAB 0x8f47786291e3148f8806fa51de18cb0f99581995e451dae2aae2bdd71b71cebdd73e5acdcfd963043fce3cf477af089034f) (nDM 0x53e30618a47c68a338806fd3183099ad698448bde401ef26463035ac39125b0ddac393a820dcfca5401bfc22409fcce3f7c60d70d40834f))) (nAB 0x11e8ef0c523c6291f100df4a3bc31961f32b0332bc8a3b5c555c57bae36e38f0891af75dbdfb2c604bed3eb033f9c79e8ef040f))) (nEt 0x9b85e3c1fe2c87a44b85436a5138a25c0897fac878c96f1a272a10864b799f39bafc4b80cfd13813fa25f7897040f))))) (WD 36 (WD 74 (WD 32 (WD 45 (jI 1967379 0x12b85d4b21d125bc325bc0289c4225c044bd8be9c2b21c292dc3099ca1084292dc60f9db5fd7d3823fae17aa408c8897081f) (nB2 0x9b85c6e178b21e1b5716d5c0a272225c112fc063c6c87192dc544f5108464b730f9db5f831e0e7ca0e033e44b840f)) (WD 45 (WD 69 (WD 88 (WD 85 (nKf 0x10a0801091b4fe0b2a91978103f) (nT 0x4020106c3fcf170b21)) (nHU 0xedbecab3ed0ac16d5e2dabc289c512e044be436e93470d90f192de2b03d5084325bccf9cd3fee1781bfa27053f6df040f)) (jI 2016532 0x4ae17a9643d125be192df05138512e0112fb17d3c2b21e1496f0c267950841496f19f39b5fdc1fd312ecae17d52047312e081f)) (nHV 0x76df0dc2f1b85f1567e1b578b6af0a27144b8112f90dba4d1c3643c64b78ac0f54210c96f33e736bfa27039f856019f6df040f))) (WD 32 (WD 44 (jI 1836307 0x9b85c320422c871973c4959832b300a271112e044bdd643864b738842192dc61f3b71f973dd283aef2f5c897081f) (WD 76 (jI 132106 0x1028a34dcfe6384ff040f) (WD 26 (WD 42 (WD 43 (WD 45 (nN3 0x8964e278481cec4002a4127) (nAb 0x126291e3148f88597992bc8a40f15207879dc59c7019c7fa165e2e41f13cefaf0142e41f6ebe4af033ff160c7ce02bf9c7040f)) (nJ5 0xd25c2fc4b85fc127e541bba3b2821b28202902244be0897ee24fca67bd16e41fdb3fb24a18ddd03df22342057d12fae3af7834f)) (nBV 0x64dc2fc370bf449f9486ee86b2830aca0c0a408512f80897f8446842f7a0f11a11db986cffc928337740fff27e59c4be5af66069f)) (nA0 0x153148f8c523ea11489a5bd4ce3c6671f899c7e79c780ce3f021ed61c8f2f876b0e4df36367ff03879c7826fe1125ce3d6d2de834f)))) (WD 44 (WD 45 (WD 88 (WD 99 (nHJ 0x126bff29f2ec) (jI 1797 0x335dfedd9da)) (nHU 0x76df6559f3347142b05b578b6af0a27144b8112f90dbaec878c96f74210c96f33e734ffb85e087e89c0d7d607817f6df040f)) (nHV 0x76df0dc2f1b85f1567ccd1c8dabc5b5785138a25c0897c86dd7643c64b7ba10864b799f39b8fd13819fc2b05607817f6df040f)) (WD 49 (WD 38 (WD 84 (WD 85 JAM (WD 47 (jI 2155796 0x4dc2e7a57e0bcbc2144e1112e0225e1590e5d90e0c96e388420c96e187ce6abfb21f863ef4f6af035fa06be2dddf1cafe2c7de085f) (WD 45 (nJn 0x7dbe15c2fa559f362bf492df192df0144f2112f0225f236eb590f1496f1883f58421496f37ce6e3ee0fe0bfd70bcd2e040cfedf040f) (nHV 0xedbe1b85f5567ccd1c8dabc5b5785138a25c0897c86dd7643c64b78ac0f54210c96f33e7371fa27033f8566dc2fb6df040f)))) (nQP 0x26e17ab21cc18f228385b5716d5c0a272225c112feb21c64b71513d4421192dcc3e76afe44b819f289c20fdc2f644b840f)) (WD 55 (WD 94 (WD 76 (jI 393998 0x2653249040974419590dafc013c82be8317) (jI 394258 0xaa1120538bb42042b10d1ff823f5240ffbb407fd842f)) (WD 84 (WD 85 (nKg 0x301001048dbffc9b0e88c1640) (WD 100 (WD 45 (jI 2426387 0x92e17025c2e31eb67889343c149a1e022aaf07583c13583f3ea93c0f97b8586a060d52799dffbd4e7f583cca2aafad8cdf8ef7105f583c10bf) (jI 2290709 0x20eb8fc39ed78e7b5f1814f9c49724361e30d87872d7139cf0739f10b8f5e337e3562f8b579eb50443562fb3bf270e073fcb5c0cfe19f00cfae3f040f)) (WD 95 (WD 42 (WD 45 (jI 263437 0x471e08044353f9deb039f85170608df) (jI 2229779 0x8753bf828a4705148e4201bc4b2ab8ebdd705a2be068afc214ef96aa4f3eac5ecdff5bcb93ac39a57bafc989d0128639e8a471d4efe103f)) (WD 45 (nNM 0x44c52383148e49387877bae3deeb83a2be03457f168af9ead6e5aac5f66ffb79725ac39cf457fd6f75c0e7e8a142d52797148e091f) (jI 2229267 0x4ea77f145238a291e100de9655775eeb8b457c3457e429df037f562f66feb7979d61c829f5eeb839f313a09431cd549f68a47753bf840f))) (WD 26 (nG 0x8348be) (WD 45 (nBV 0x1370b8370b9244b87c518fc518244b808978444b9bd7d82e7387f7187d7d9a2fe70573897d5e28c0e7ea66233b982dea708df) (jI 2491412 0x3ae4e12c6b3678d66cf70f2b0128d2d09c259a039f14073e6619781865e904e12d76a6e28ab8debd0b09c4de673e2123836f8fead033e4e12ee78af034f)))))) (WD 26 (WD 42 (WD 43 (WD 45 (nON 0xe0e6292235dfccd2660e7e414088556674081f) (nHa 0x898a4786291e885978c95e22903c2a40f079dc2ce380671f742cbc2e41f09e77cbc0505c83ed6ff9c767cee067ff16063e75738e081f)) (jI 2291220 0x84a291e0a291e47b880957581a9cb02a72c089c302671c0260962324a1324f418aa417562fb43ff24a9398244c4e1bdb412566090bd61cf4)) (nJr 0x93148e18a4743dc411575865396129cb084e184671c1304a4324a5ad04842a90eb41234811687f64959a6094c270c1ffd24f669824b4411069f)) (nQ1 0x19370bf0dc2fd1601d218b00c4100b28dc2ca37040b6144be02cb4c852a171d7b0a3754f1d7b1b80a687f52a53b2d19816c137f65a174b73069f)))) (WD 31 (nB0 0x3d601f) (jI 1667 0xf5df)))) (WD 75 (nDM 0x38dbe1b85c370ba0e87f338b7cad0e0a25fe2897f81e13e444b8112f1036eb3afbcd6071a3af6dc7d6f2f73c27c15fc0336087c6df040f) (WD 76 (jI 397964 0x801384a9a06d785004b8093) (WD 42 (WD 45 (jI 906 0x1671380073834127) (nHV 0x76df0dc2f1b85f1567ccd1c8dabc5b5785138a25c0897c86dd7643c64b78ac0f54210c96f6ebf44e057e7ce7856019f6df040f)) (WD 45 (nCn 0x736f8570bc570be03964c079e25e144b8225e20dbb6e165651b3b859b5fc45b9c4bc0c7efbcdd72c45729cc706027e6df040f) (jI 2016277 0x4fb7e1b85f1b85f516a089b02a0ae180fc580fc36fc444be0897e46ded8c4f1527378c4f6ebfb7e057f2b27e7d2d785813fdbf040f))))))))) (WD 32 (nAQ 0x26e17190222c87b289c8897044bf0b9e1b21c64b7179794421192dcc3e76e3e5cf01df283813fcacce44b840f) (WD 45 (nQm 0xfb7c15c2f52acfac513c4225e0225f11b7258afc2b21e1496f0c41f96108292de37ce6e3f707feae17d52e06325be7dbe081f) (nHU 0xedbe1b85e370be2acfdd138a25c0897c86dd268e1b21e325bc5607aa10864b799f39b8fd13819fc2b008fb6af76df040f))))) (WD 32 (nD6 0x66e178dc2f88e048e4e4c84209084123b4244bc275ea162e961a631d7849383c75e31c04dbfd62e8b93908fe882153af040f) (WD 44 (WD 39 (WD 51 (WD 36 (WD 76 (jI 393998 0x2653249040974454710dafc063c80df02c7) (WD 49 (WD 45 (jI 2016276 0x1db7c2b85e2b85f236e37f077714718970112f90dbb5d7ddee98c5d7ddbafb8a382bf7dc77dec0960780ff4ee71dea756df040f) (nHV 0xedbe1b85e370be2acf99a391b578b6af0a27144b8112f90dbaec878c96f74210c96f33e7399fa275c2b05607817f6df040f)) (WD 42 (WD 45 (nA0 0x1c6df0dc2e1b85d2435799189effa3848970225e206dc047d431f1475edb7fade5f3fa3815fc0336e8a88a9067f770b9c6df040f) (nHV 0xedbe1b85e370be2acf99a391b578b6af0a27144b8112f90dbaec878c96f74210c96f73bf44e33e73c2b05607817f6df040f)) (WD 45 (nCn 0x736f8570bc570be03964c079e25e144b8225e20dbb6e1635ca71651b3b859b5fc45bcc4bc0afefbcdd72c54706027e6df040f) (jI 2016277 0x9f6fc370be370bea2d4113605415c301f8b01f86df88897c112fc8dbdb189f3189ee77f6fc72b27e7d0a9399d785813fdbf040f))))) (WD 75 (WD 56 (nAc 0x13b6fc2b85f19912c2ce0d0c07e29f434d410a25e0225f90dbd6ba631475e9c348a8ebd37011b4fa950e44bf03be79c505fedbf040f) (WD 22 (jI 2143763 0xfb7c0970bc121021d0fe1cf3f47784f84112f0044be11b716ebef3dc83eda7fb797ca5a1d26957a6a18b4fb68e8fb7c9c75eec) JAK)) (WD 53 (WD 42 (WD 45 (nGP 0x451a904830036df0d011f4e0882af) (nHU 0x1db7c370bc6e17c559f33473d138a25c0897c86dd7643c64b7ba10864b799f39ccfd13ae1582b03c07fb6af76df040f)) (nQP 0x38dbe370b8dc2f0d10a2b78e76e0912e08979036fb6872aa383d4d0da1cdb7e9b273b701afac0e6decd84a4e36f840f)) (WD 56 (nHY 0x7dbe15c2f192df8559f4301f1475d4144f2112f0225f236eb590f1496f3a9e38421496f37ce6e3e44be077cdabc17fedf040f) (nQP 0x38dbe370b8cb8115679973ce5139112e08979036f76438c96ee2108c96e61f3b8ff215963ae349fb5e5e02fe36f840f))))) (WD 76 (nKg 0x68b8040aa07408daffabf52346) (WD 87 (WD 49 (nCQ 0x1e006abf25b1) (WD 53 (WD 42 (WD 45 (nRK 0xe36f8370b8370b9243578c8c4f3fe8e0912e0225e1036e8a863e1475edb7fd6f2f05bfb85c3fd1c38066ce8a8894833f98dbe081f) (nAc 0x23d27c3148f18a47c360fd293e3338f899c7cf38e0338f9149d6e28f1784facafc28f8b1784fba9f76e05085e047ccb1eb49f040f)) (WD 45 (nCn 0x736f8570bc570be03964c079e25e144b8225e20dbb6e1635ca71651b3b859b5fc45b831f8978efbcdd72c54706027e6df040f) (nNd 0x3e3ec47c36afcf1b57e7aac6ec54842f4d88f8d0eb3e28759f321d67821d67c8d88ed88849abfe647110936abebeed053f9c1005021fe755cbf027fb11f040f))) (WD 45 (nCn 0x736f8570bc570be03964c079e25e144b8225e20dbac7061b858d729c5946cee166d7f116e0c7e25e3bef375cb1033e6df040f) (jI 2692371 0x1f0fb11f06d5f9e1b57e795637615210bc9b11f248759e043acf88d88e5d572fc3110932bfe64388849b55fafbb410fe8759f7ce08014087fdf623e081f)))) (WD 56 (nHY 0xfb7c2b85e325bf0ab3e8603e28eba8289e4225e044be46dd6b21e292de753c7084292de6f9ce3fcdabe4897c12fedf040f) (WD 53 (WD 42 (WD 45 (jI 394121 0x129a373c021e8aa11d011f) (nAc 0x23d27c3148f18a47c360fd293e3338f899c7cf38e0338f9149d6e28f1720fbf0142e41f6abe63f053f76e05085e047ccb1eb49f040f)) (jI 2151445 0x8f49f0c523c6291f09ccb4413699be026f80964b4738e0338f9149dae41f7e0285c83ed57ea3808fe592dd42179a9c6f5f462b49f040f)) (WD 45 (nRF 0x11e93e154f5eca4e3a4f9d53d71ce380671f2293b4e41f7e0284e41f6abe3ee383df54f5d4671f01fed3b28bb00f3fa33d37eeb49f040f) (nJs 0x10f49f06291e18a47a1b07e4a4f939c700ce3e229396e28f0b907cfc0505c83ed57e63f043f99c7deedc05085f132c79693e081f))))))) (WD 69 (WD 36 (WD 47 (WD 100 (jI 2426386 0x169343ccc4df0555fc11155783ac1e09ac1f9f549e0cce3c0b19bf07a76183549e677fef53b9112f07ac1ead26879e5c2e2f583c10bf) (nRF 0x8e793f990293e4f1f8f8af66978a5e3e12f1f9793da720f989a4a7c0509c83ecefcfb8f073f6aa282ff205007fa291eb37128e337ea793f840f)) (jI 2151445 0xcfb7f0bb7150c834dbf8d12fe2897f176e04897e0897f236fae348634abd527dc8c13046957ae97ddb8566fccd4c15d71eabb7f040f)) (nCo 0x11e93ec6c1fa527c2edc3e71c0671f2293adc51e2f09f595f851f162f09f757e842f98a47a99c7c4cb1eb49f040f)) (nBU 0x2014f7147a338e1501039c78738f1b38e0ce3dce28f1784faa57e147c58bc27dbcfb38e063fe77a6291ef963959c7040f))) (WD 49 (WD 55 (WD 94 (WD 76 (nDT 0x64b8040305c08daffcd636c6) (jI 263695 0x933052c0404170468fff194a5cda1a10bf)) (WD 82 (WD 84 (WD 85 (nAL 0xc020041a36fff3442e40) (WD 100 (WD 42 (WD 45 (nDQ 0xc09b0c117119df807fc08bf38a6a6042f) (nBH 0x47527c3148f18a47c360fd149f1e71e1ce3c6ce38338f10a4eb71478bc27c5085eba8285e13ee87d2bf39db8027f9639549f040f)) (WD 36 (WD 45 (jI 1967379 0x12b85c2b85d2225c6e28cee28c2225c044bc4225daebec2739cb74c42ebedacfd12fedc5182bfbee3394cc8a7730ef5308df) (nBH 0x8ea4f86291e3148f86c1fa293e3ce3c39c78d9c70671e2149daf09f14217aea0a1784fba1f4afce76e15c51fb9639549f040f)) (WD 45 (jI 2098190 0x298a4718a478577f041f242e2ad6eb384a3242ecefc671c32fb00bb82e12abbfd99c78b32b846f) (nAb 0x23d27c3148f18a47c360fd293e9ce380ce3e45276bc27c5085ea6a0b1784fba1f95f9ddb857147d99c7c4cb1eb49f040f)))) (WD 53 (WD 26 (WD 43 (WD 45 (jI 668941 0x18747a0c013142c1a3fe3b3ee811fe9e4340adf) (jI 525838 0xd191d414024202c1a3fe9cac6a78826092a6103f)) (WD 36 (nRM 0xf3f200ae1702b85c4aec60739608ee99783fa3c03f47e12ec637c83ccdffebee775a91b74cbf565c03db0cf05549f167e40b475ef4) (WD 45 (nJy 0x894523c28a47a2bbf9cccac0ccae1332b2d15571d6b72eac5f66ff32c6eb32be13fe17083bdd66b38f4f5873069f) (nBj 0x47a3bc28a478a291f0806fa51de9ccac0665791476b4555cedc75d58becdfd96306df8cb065eebee71e7a3bd7ac39834f)))) (WD 95 (jI 2290964 0x21cb79028a4785148f44c12125410ece3c1bc4602f11e28e606c52305fe20f148c34361d9bfe22d9297a9ce0ba1db38f04df96f22d2687069f) (nNI 0x2ceb79618a47e3148fe1304ba254177ce3f0b95f0395f442de4d869823fe263f6621c34c1677e173c9abbfa0bff38fc11fe0ba1aade5ad473e834f))) (WD 75 (WD 26 (jI 2405906 0x83dc2024523c12291e40ba8512e1092485e02485f088c549674cbc3143d25aac5f66ff8f09f762b90a65eebeb0ce3f4dc216d61cf4) (nA0 0x14e5c286291f18a47e1750b42e1524e128270964428ceb58722a1e9bb5872750419bfb50403befead83ff338fc11fe11252e156fd12834f)) (WD 45 (nAp 0x298a4718a478351f4338f7338f119c70338f219c7b4ee71897f156b7579c51897f6b3ece3e04fe22ddcce3c15fa327b8b7905af) (nBH 0x11e75f0c523c6291f0b8ff45aefbe71e1c4dc0c4df2275d6ccaf1720f8deae570142e41f677ebb7818facebdf38f033f41b0067e75f040f)))))) JAL) (WD 26 (WD 45 (jI 1967636 0x2570b82b85c84b6223bf51c89782225c0ab162222d241c1825c2c92e161aceb687fc45b5d562aa44bf314e408ddd5d56296ca374) (nHk 0x119cf6bc73daf506a08403390b72d509aaf34d57c5355f326abc1355feb72d467f1c14e265e7f1c6bfe4d57849f1e07409f91652a4d57840f)) (jI 1967381 0x5370bc370bd11c088e4e4642102421024768244bc13af4858b971d78249c0f1d7863809a1fd62edd3af548ed047fa2082a75e5b0d3069f)))) (jI 1967125 0x19b85e370be238123939321082421048ed0912f09d7a858ba58698c75e124e0f1d78c70136ff58ba247680ffa75e04fe882153af040f)) (WD 82 (WD 84 (WD 39 (WD 75 (WD 94 (WD 47 (jI 525585 0xd00341310c92145a84420350e845a3fe668127e7b4085f) (jI 664850 0x5a164019e1cb418124688690c68ff3e7824fc3c1cd1e085f)) (WD 69 (WD 85 (nAL 0xc020041a36fff3442e40) (WD 45 (nCR 0x81c0f1b0ffcf8bc2e42) (nAc 0x23d27c3148f18a47c360fd293e3338f899c7cf38e0338f9149d6e28f1784f8a10bce57e147c58bc27dd4fbb7004fccb1eb49f040f))) (WD 42 (WD 36 (WD 45 (jI 263182 0xe74941aefa0b7d3017f821b68aa040f) (nHk 0x119cf6bc73daf506a08403390b72d509aaf34d57c5355f326abc1355feb72d467f1c14e265e7f1c6f3e4d5782ff1e07409f91652a4d57840f)) (WD 45 (jI 2156050 0x1370b81b85c280ee0ba0b08854724897010a8f13a0b231d7b697fba0be5fd1c5a151e7fe758e656019aac7a25e1d0a8e103f) (nRO 0x4673daf1cf6bd41a82100ce42dcb5426abe49aaf04d57fadcb519fc705389979fc71bcf9355e0bfc781d023e9aaf891652a4d57840f))) (WD 79 (WD 101 (WD 45 (nKZ 0x895489a7fcb6f49dad02ff80aba081f) (nE8 0x414df11786f88bca11f30107fcc056db0908dcbc68dcbe146e5f191b97811b97e1166e2141d6d3c59b8b65f84594cc8dcbc17fc6e1b4b5b6c332372f081f)) (nD6 0x19b85e370bd402515973472726897c512f9912f0e4e68a026e3af4c75e673ec5a7680981df2576e5526dc9c827f1916087dc9c840f)) (nJ4 0x1124523c24523d038a3c8ce382a02039c7839c786ce3819c7a5e7786d61cdb4fc784fcd9c7027fe04d368e28f6e58e2b38e081f))))) (WD 53 (WD 69 (WD 85 (nAL 0xc020041a36fff3442e40) (WD 45 (nT 0x4020106c3fcf170b21) (nAc 0x11e93e18a478c523e1b07e949f199c7c4ce3e79c7019c7c8a4eb71478bc27c5085e72bf0a3e2c5e13edb7ccb1e0efddb8033f49f040f))) (WD 42 (WD 45 (nGP 0x451a904830036df0d011f4e0882af) (nAB 0x498a478c523e1c51e8ce38f38f0e71e3671c19c7b9c51e2f09f1f3bc695f851f162f09f6dbf963ad9c702ff5010067d9c7040f)) (nQr 0x4ae178570bd1869139383d010144b8112f417634344f0f4880c6a2857635b6fd9254f4040d12e03ff16a2b8694d12e081f))) (WD 56 (nQm 0xfb7c15c2f0c96fa1567c8603e1475d20a278844bc044be236e5ac878525bcf0841496f6ebf225fe9b57b5f39353d7dbe081f) (WD 45 (jI 2147348 0x3b6f84e28f636e36df39c51c625c0225f21b769d7dc53aae67dc719c1589d7ddb6fb7a9c12f9c51d444be03fd1a437516d6df040f) (nJs 0x87a4f83148f0c523d0d83f2527c9ce380671f1149cb714785e13e142178e57e0a3e2c2f09f6dbf32c782bf99c7deedc6693e081f))))) (WD 36 (WD 89 (nAc 0x23d27c3148fa6c1fa527c2edc099c7c4ce3e79c7019c7c8a4eb71478bc27c5085e72bf0a3e2c5e13ed47e291e1afccb1eb49f040f) (WD 47 (jI 1671 0x300733f5c21e4) (WD 45 (jI 2155541 0xe36fb41b718dbe344bc2897878a30912e044bc40dbb7afb0a755cfee30ce0ac7afb351fe28c14ff8a31a3486ee173b7a9d46df040f) (nAb 0x23d27d8d83f4a4f8cce3e2671f3ce380ce3e45275b8a3c5e13e2842f395f851f162f09f753eedc5c523dccb1eb49f040f)))) (WD 89 (nAb 0x11e93e18a47d360fd293e176e1f38e0338f9149d6e28f1784f8a10bce57e147c58bc27da8fc523c34f99c7c4cb1eb49f040f) (WD 75 (WD 47 (nRE 0xe6df19e13f0743fa1b7c2a55ea1e13e4897044bc41b759d7dee8ebdb71f5bcbc19fc03366784fa9891f22e17ac4bce6df040f) (WD 45 (nBH 0x1c6df6836e31b7cfc51848970225e206ddbd7d853aae7f718670563d7d9a8ff1460a7fc518d1a43770b9512f0b7a9d46df040f) (nCo 0x11e93ec6c1fa527d39c7019c7c8a4eb71478bc27c5085e72bf0a3e2c5e13eea7ddb8b8a47a99c7c4cb1eb49f040f))) (nB2 0xe36fe34428ade39db8244b8225e40dbdb7b236870ac0e6a8e0f534368736dfa6c9cedc07ff70ba84a4e36f840f))))) JAL) (WD 53 (WD 42 (WD 45 (nHj 0x12b85c15c2e41a2b1147573bf470444b80c8c792de5a28ebdb63fe4634d6f2f0bf47023fae171e019b3ad04063bd87067d3c8c6081f) (nHk 0x119cf6bc73daf506a08403390b72d509aaf34d57c5355f326abc1355feb72d467f1c14e265e7f1c6bfe4d57849f1e07409f91652a4d57840f)) (nHS 0x26e170dc2e8a7f48aa4842700a25e144bc644b82a9321962b7e8c23ce8d02d1bf46d7feaa4cd96305bf8d45aea5cd549081f)) (nB2 0x4dc2e370bc53fa8aa4884e0e44b855268658cba962fd188f3a68169bf46d7fd549027ecb1825f44bde351043eaa4840f)))))))))))
  ⟨⟨⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨q3,⟨q4,q5⟩⟩⟩,⟨⟨q6,⟨q9,q10⟩⟩,⟨q11,⟨q12,q13⟩⟩⟩⟩,⟨⟨⟨q14,⟨q15,q16⟩⟩,⟨q17,⟨q18,q19⟩⟩⟩,⟨⟨q20,⟨q22,q25⟩⟩,⟨⟨q26,q27⟩,⟨q28,q29⟩⟩⟩⟩⟩,⟨⟨⟨⟨q30,⟨q31,q32⟩⟩,⟨q34,⟨q37,q39⟩⟩⟩,⟨⟨q40,⟨q41,q42⟩⟩,⟨⟨q43,extra44⟩,⟨extra45,extra46⟩⟩⟩⟩,⟨⟨⟨extra47,⟨extra48,extra49⟩⟩,⟨extra50,⟨uiW,ukR⟩⟩⟩,⟨⟨uey,⟨extra54,extra55⟩⟩,⟨⟨extra56,extra57⟩,⟨extra58,extra59⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨uig,⟨extra61,extra62⟩⟩,⟨extra63,⟨extra64,extra65⟩⟩⟩,⟨⟨extra66,⟨extra67,extra68⟩⟩,⟨extra69,⟨uj4,uju⟩⟩⟩⟩,⟨⟨⟨extra72,⟨extra73,extra74⟩⟩,⟨extra75,⟨extra76,extra77⟩⟩⟩,⟨⟨extra78,⟨extra79,extra80⟩⟩,⟨⟨extra81,extra82⟩,⟨extra83,extra84⟩⟩⟩⟩⟩,⟨⟨⟨⟨extra85,⟨extra86,extra87⟩⟩,⟨extra88,⟨extra89,extra90⟩⟩⟩,⟨⟨extra91,⟨extra92,extra93⟩⟩,⟨⟨extra94,extra95⟩,⟨extra96,extra97⟩⟩⟩⟩,⟨⟨⟨extra98,⟨extra100,extra101⟩⟩,⟨extra102,⟨extra103,extra104⟩⟩⟩,⟨⟨extra105,⟨extra106,extra107⟩⟩,⟨⟨extra108,extra109⟩,⟨extra110,extra111⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem uBRs {j:ℕ} {i b v k r e w g a z u n D m t xx0 yn H feeY:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:4<=j) (mid:Middle69 i v k r e w g a)
 (ml: -i<=m) (tl: -i<=t) (rt:t+2*xx0=r) (xx:0<=xx0)
 (yn₀:0<=yn) (yn₁:yn<=1) (factor:a+m=2*t+yn)
 (special:0<g -> e=0 -> a=0 -> r<2*g -> k<r -> (r-k)%2=1 -> 2<=m)
 (par:(m-w)%2=0)
 (pay:u55 i r e w g a z u D H xx0 yn)
 (tw: -((e+u)%4)<=feeY) (nw:u=0 -> 4*((e+n)/4)<=e+feeY) :
 0<=29200*i-36542*v+16200*k+16200*r-7400*e-2800*w-15425*g+4400*D-2200*m+11800*feeY:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have gd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd:16∣z:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ms,mt,mz,ma⟩:=mid
 norm_num at ord cs
 unfold u55 at pay
 obtain ⟨_,_,_,_,qh,qlo,qodd,qrel⟩:=pay
 dsimp only at qrel
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine uDyB (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (feeY:=feeY) (remY:=((e+u)%4)) (remN:=((e+n)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - en; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - ki; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - ml; omega
  ·clear * - tl; omega
  ·clear * - xx; omega
  ·clear * - yn₀; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - ms; omega
  ·clear * - mz; by_contra! nope; have :=mz (by omega) (by omega) (by omega); omega
  ·clear * - g0; omega
  ·clear * - wi; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - zl; omega
  ·clear * - ; omega
  ·clear * - tw; omega
  ·clear * - mt g0 iv ii vn; by_contra! nope; have :=mt g0 (by omega); omega
  ·clear * - mt g0 iv ii vn; by_contra! nope; have :=mt g0 (by omega); omega
  ·clear * - qrel; omega
  ·clear * - qrel; omega
  ·clear * - qrel; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
 ·refine uDyC (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (feeY:=feeY) (remY:=((e+u)%4)) (remN:=((e+n)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - en; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - xx; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - ve iv ii; omega
  ·clear * - far; omega
  ·clear * - far; omega
  ·clear * - far; omega
  ·clear * - ; omega
  ·clear * - tw; omega
  ·clear * - qlo; omega
  ·clear * - qrel; omega
  ·clear * - qrel; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
 ·refine uDyD (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (feeY:=feeY) (remY:=((e+u)%4)) (remN:=((e+n)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - en; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - ki; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - zn; omega
  ·clear * - ml; omega
  ·clear * - xx; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - ord; omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - ve iv ii; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near iv ii; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - nw; by_contra! nope; have :=nw (by omega); omega
  ·clear * - qlo; omega
  ·clear * - qrel; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
 ·refine uDyE (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (feeY:=feeY) (remY:=((e+u)%4)) (remN:=((e+n)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - en; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - zn; omega
  ·clear * - ml; omega
  ·clear * - tl; omega
  ·clear * - xx; omega
  ·clear * - yn₀; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - ve iv ii; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high iv ii; omega
  ·clear * - high iv ii; omega
  ·clear * - ; omega
  ·clear * - tw; omega
  ·clear * - qlo; omega
  ·clear * - qrel; omega
  ·clear * - qrel; omega
  ·clear * - qrel; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsHPayYes73
end
