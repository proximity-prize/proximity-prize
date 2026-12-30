import ProximityPrize.SubmissionBinaryLower.ProjectU73
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 6500
set_option maxHeartbeats 4500000
namespace ProximityPrize.SubmissionBinaryLower.ucG.QH78
open Polynomial ucw A73
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
private theorem twice {a b l:F[X]} {x:F} (dl:(derivative l).eval x≠0)
 (dv:(Polynomial.X-C x)^2∣a^32*l+b^32):
 a.eval x=0 /\ b.eval x=0:=by
 have roots (u:F[X]) (hu:(Polynomial.X-C x)^2∣u) : u.eval x=0 /\ (derivative u).eval x=0:=by
  obtain ⟨z,rfl⟩:=hu
  rw[pow_two]
  simp[derivative_mul]
 obtain ⟨e,h⟩:=roots _ dv
 simp only[map_add,derivative_mul,u0E,zero_mul,zero_add,add_zero,eval_mul,eval_pow] at h
 have az:a.eval x=0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_right dl)
 simp only[eval_add,eval_mul,eval_pow,az,zero_pow (by decide:(32:ℕ)≠0),zero_mul,zero_add] at e
 exact ⟨az,eq_zero_of_pow_eq_zero e⟩
private theorem height [IsAlgClosed F] {a b d f l M:F[X]} {m:ℕ}
 (da:a.natDegree<=m) (db:b.natDegree<=m) (dd:d.natDegree<=m) (df:f.natDegree<=m)
 (dn:a*f-b*d≠0)
 (prim:∀x:F,a.eval x=0→b.eval x=0→d.eval x=0→f.eval x=0->False)
 (dl:∀x:F,(derivative l).eval x≠0)
 (mn:M≠0) (inN:M∣a^32*l+b^32) (inT:M∣d^32*l+f^32):
 M.natDegree<=2*m ∧ M∣a*f-b*d ∧ (∀x:F,M.rootMultiplicity x<=1):=by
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
  .have vanish {u:F[X]} (d:M∣u):u.eval x=0:=by
    obtain ⟨r,rfl⟩:=d;rw[eval_mul,z,zero_mul]
   have v:(a*f-b*d).eval x=0:=by
    have s:=vanish inN
    have t:=vanish inT
    simp only[eval_add,eval_mul,eval_pow] at s t
    apply eq_zero_of_pow_eq_zero (n:=2^5)
    rw[eval_sub,eval_mul,eval_mul,sub_pow_char_pow _ _ 5,mul_pow,mul_pow]
    change a.eval x ^32*f.eval x ^32 - b.eval x ^32*d.eval x ^32=0
    linear_combination (a.eval x)^32*t-(d.eval x)^32*s
   have pd:=(rootMultiplicity_pos dn).mpr (show (a*f-b*d).IsRoot x from v)
   have:=cap x
   omega
  rw[rootMultiplicity_eq_zero z];simp
 refine ⟨?_,sub,cap⟩
 exact (natDegree_le_of_dvd sub dn).trans ((natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))))
private theorem linDeg {a b l:F[X]} (dl:l.natDegree=16) (nn:a^32*l+b^32≠0):
 32*a.natDegree<=(a^32*l+b^32).natDegree /\
 32*b.natDegree<=(a^32*l+b^32).natDegree /\ (a^32*l+b^32).natDegree%16=0:=by
 have ln:l≠0:=by intro z;rw[z,natDegree_zero] at dl;omega
 by_cases z:a=0
 .simp [z,natDegree_pow];omega
 have a1:=natDegree_mul (pow_ne_zero 32 z) ln
 rw[natDegree_pow,dl] at a1
 have b1:=natDegree_pow b 32
 rcases lt_or_gt_of_ne (show (a^32*l).natDegree≠(b^32).natDegree by omega) with h|h
 .rw[natDegree_add_eq_right_of_natDegree_lt h];omega
 rw[natDegree_add_eq_left_of_natDegree_lt h];omega
private theorem rise {l y a b d f:F[X]} (s:Shape l y) (sd:s.δ≠0) (nn:a^32*l+b^32≠0):
 (a^32*l+b^32).natDegree+8≤(y*(a^32*l+b^32)+(d^32*l+f^32)).natDegree:=by
 let w:=C s.δ*s.t+s.z
 have wc:(C s.δ*s.t).natDegree=8:=by
  rw[natDegree_C_mul sd,s.dt]
 have wn:w.natDegree=8:=by
  unfold w
  rw[natDegree_add_eq_left_of_natDegree_lt (by rw[wc,s.dz];decide),wc]
 have nz:w≠0:=by intro z;rw[z,natDegree_zero] at wn;omega
 let n:=a^32*l+b^32
 have ne:n≠0:=nn
 have dn:=linDeg s.dl nn
 let t:=(C s.γ*a^32)*s.t
 have dt:t.natDegree<n.natDegree+8:=by
  by_cases h:a=0
  ·simp[t,h]
  have ln:l≠0:=by intro z;have:=s.dl;rw[z,natDegree_zero] at this;omega
  have ha:=natDegree_mul (pow_ne_zero 32 h) ln
  rw[natDegree_pow,s.dl] at ha
  have lt:(a^32*l).natDegree≤n.natDegree:=by
   unfold n
   rw[dom67 (by rw[ha,natDegree_pow];omega)]
   exact le_max_left _ _
  unfold t
  apply lt_of_le_of_lt (natDegree_mul_le)
  have h1:=natDegree_mul_le (p:=C s.γ) (q:=a^32)
  rw[natDegree_C,natDegree_pow] at h1
  rw[s.dt];omega
 let c:=(C s.β*(C s.γ*a^32)+C s.γ*b^32+d^32)
 let r:=(C s.γ*a^32*s.q+f^32)
 have ca:Block (C s.γ*a^32):=(Block.sc (show Block (a^32) from ⟨_,rfl⟩) _)
 have cb:Block (C s.γ*b^32):=(Block.sc (show Block (b^32) from ⟨_,rfl⟩) _)
 have hc:Block c:=((ca.sc _).add cb).add ⟨_,rfl⟩
 have hr:Block r:=(ca.mul s.dq).add ⟨_,rfl⟩
 have div:(c*l+r).natDegree%16=0:=by
  obtain ⟨u,hc⟩:=hc
  obtain ⟨v,hr⟩:=hr
  rw[hc,hr]
  by_cases z:u^32*l+v^32=0
  ·rw[z,natDegree_zero]
  exact (linDeg s.dl z).2.2
 have eq:y*(a^32*l+b^32)+(d^32*l+f^32)=(w*n+t)+(c*l+r):=by
  unfold n w t c r

  linear_combination (a^32*l+b^32)*s.high+C s.γ*a^32*s.low
 have de:(w*n+t).natDegree=n.natDegree+8:=by
  rw[natDegree_add_eq_left_of_natDegree_lt (by rw[natDegree_mul nz ne,wn];omega),natDegree_mul nz ne,wn,add_comm]
 change _ ∧ _ ∧ n.natDegree%16=0 at dn
 rw[eq,dom67 (p:=w*n+t) (q:=c*l+r) (by omega),de]
 exact le_max_left _ _
private theorem uC8c (x:BF64) (n:ℕ):BF64.powTwoPow x n=x^(2^n):=by
 induction n generalizing x with
 | zero=>simp [BF64.powTwoPow]
 | succ n ih=>rw[BF64.powTwoPow,ih,<-_root_.sq,<-pow_mul,pow_succ']
def detCheck (i j k:ℕ):BF64:=
 let h:=fun i=>atIndex rowH (i+5)
 let y:=fun i=>BF64.powTwoPow (atIndex rowY i) 5
 let l:=fun i=>BF64.powTwoPow (atIndex low3 i) 5
 h i*(y j*l k-y k*l j)-h j*(y i*l k-y k*l i)+h k*(y i*l j-y j*l i)
private theorem nk:detCheck 2 3 4≠0:=by decide +kernel
private theorem noDet (η:BF64  →+* F) {x y z:F} (nz:x≠0)
 (eq:∀ i:ℕ,2≤ i → i≤4 → 
  x*η (atIndex rowH (i+5))+y*(η (atIndex rowY i))^32=z*(η (atIndex low3 i))^32):False:=by
 let t:=fun i=> (η (atIndex rowY i))^32
 let w:=fun i=> (η (atIndex low3 i))^32
 apply mul_ne_zero nz ((map_ne_zero η).mpr nk)
 have sq (x:BF64):BF64.powTwoPow x 5=x^32:=uC8c x 5
 simp only[detCheck,sq,map_add,map_sub,map_mul,map_pow]
 linear_combination (((η (atIndex rowY 3))^32*(η (atIndex low3 4))^32-(η (atIndex rowY 4))^32*(η (atIndex low3 3))^32))*(eq 2 le_rfl (by decide)) -
  ((η (atIndex rowY 2))^32*(η (atIndex low3 4))^32-(η (atIndex rowY 4))^32*(η (atIndex low3 2))^32)*(eq 3 (by decide) (by decide)) +
  ((η (atIndex rowY 2))^32*(η (atIndex low3 3))^32-(η (atIndex rowY 3))^32*(η (atIndex low3 2))^32)*(eq 4 (by decide) le_rfl)
private theorem coeffPowQ (p:F[X]) (i:ℕ):
 (p^32).coeff (32*i)=(p.coeff i)^32:=by
 have eq:p=∑ n∈p.support,monomial n (p.coeff n):=p.sum_monomial_eq.symm
 conv_lhs => rw[eq,show (32:ℕ)=2^5 by decide,sum_pow_char_pow,finsetSum_coeff]
 rw[Finset.sum_eq_single i]
 ·rw[monomial_pow,coeff_monomial,mul_comm i,Finsupp.single_eq_same];rfl
 ·intro j _ hj
  rw[monomial_pow,coeff_monomial,Finsupp.single_eq_of_ne (by norm_num;omega)]
 ·intro h
  have z:p.coeff i=0:=not_not.mp (fun n=>h (mem_support_iff.mpr n))
  rw[z,map_zero,zero_pow (by decide:(2^5:ℕ)≠0),coeff_zero]
private theorem topCoeffQ {u v:F[X]} {i j:ℕ} (lo:j≤ i)
 (one:∀ r s:ℕ,r+s=i → u.coeff r≠0 → v.coeff s≠0 → r=j):
 (u*v).coeff i=u.coeff j*v.coeff (i-j):=by
 rw[coeff_mul,Finset.sum_eq_single_of_mem (j,i-j) (Finset.mem_antidiagonal.mpr (by omega))]
 rintro ⟨r,s⟩ mem ne
 have eq:r+s=i:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_contra z
 have h:=one r s eq (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)
 exact ne (Prod.ext h (show s=i-j by omega))
private theorem finalQ (η:BF64  →+* F) {a b d f:F[X]} {v:F}
 (an:a≠0) (aa:a.natDegree=0) (db:b.natDegree=64) (dd:d.natDegree≤70) (df:f.natDegree≤70)
 (eq:C v*(a^32*linear η low3+b^32)=a*linear η rowH+d)
 (eq2:C v*(d^32*linear η low3+f^32)=(b+linear η rowY*a)*linear η rowH+(f+linear η rowY*d)):False:=by
 obtain ⟨a,rfl⟩:∃u:F,a=C u:=⟨_,eq_C_of_natDegree_eq_zero aa⟩
 have hd: (f+linear η rowY*d).natDegree≤86:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by rw[(unt η).dy];omega)))
 have hb: (b+linear η rowY*C a).natDegree≤64:=(natDegree_add_le _ _).trans
  (max_le db.le (natDegree_mul_le.trans (by rw[(unt η).dy,natDegree_C];decide)))
 have lh:(linear η rowH).coeff 2048=1:=by
  rw[show 2048=(2:ℕ)^11 by decide,uek,show atIndex rowH 11=1 by decide +kernel,map_one]
 apply noDet η (x:=a) (y:=v*a^32) (z:=v*(v*(d.coeff 64)^32)^32) (C_ne_zero.mp an)
 intro i lo hi
 have rg:4≤2^i ∧ 2^i≤16:=by interval_cases i <;> decide
 have eq3:=congrArg (fun r:F[X]=>r.coeff (32*2^i)) eq
 try dsimp only at eq3
 rw[coeff_C_mul,coeff_add,<-map_pow,coeff_C_mul,coeff_eq_zero_of_natDegree_lt (show (linear η low3).natDegree<32*2^i by rw[(unt η).dl];omega),mul_zero,zero_add,coeffPowQ,coeff_add,coeff_C_mul,coeff_eq_zero_of_natDegree_lt (show d.natDegree<32*2^i by omega),add_zero,show 32*2^i=2^(i+5) by rw[pow_add,mul_comm];rfl,uek] at eq3
 have u:(d^32*linear η low3).coeff (2048+2^i)=(d.coeff 64)^32*η (atIndex low3 i):=by
  rw[topCoeffQ (j:=2048) (by omega) (by
   intro r s rs rn sn
   have dd:=le_natDegree_of_ne_zero sn
   rw[(unt η).dl] at dd
   obtain ⟨k,h,_⟩:=uiL d 5 r rn
   norm_num at h;omega),Nat.add_sub_cancel_left,uek]
  rw[show (2048:ℕ)=32*64 by decide,coeffPowQ]
 have z:(f^32).coeff (2048+2^i)=0:=by
  by_contra h
  obtain ⟨k,hk,_⟩:=uiL f 5 _ h
  norm_num at hk;omega
 have w:=congrArg (fun r:F[X]=>r.coeff (2048+2^i)) eq2
 try dsimp only at w
 rw[coeff_C_mul,coeff_add,u,z,add_zero,coeff_add,coeff_eq_zero_of_natDegree_lt (show (f+linear η rowY*d).natDegree<2048+2^i by omega),add_zero,mul_comm (b+_),topCoeffQ (j:=2048) (by omega) (by
  intro r s rs rn sn
  have h:=(le_natDegree_of_ne_zero sn).trans hb
  have g:=le_natDegree_of_ne_zero rn
  rw[degH67 η] at g
  obtain ⟨k,hk⟩:=ueW η rowH r (by omega) rn
  by_cases h0:k≤10
  ·have h1:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) h0
   norm_num at h1;omega
  have h1:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show 11≤k by omega)
  norm_num at h1;omega),lh,one_mul,Nat.add_sub_cancel_left,coeff_add,coeff_mul_C,uek] at w
 have r:=congrArg (fun z:F=>v*z^(2^5)) w
 try dsimp only at r
 rw[add_pow_char_pow _ _ 2,show (2:ℕ)^5=32 by decide,mul_pow,mul_pow,mul_pow] at r
 linear_combination -r-eq3
private theorem descend {a b d H Q L l:F[X]}
 (dl:l.derivative.natDegree=0) (ln:l.derivative≠0)
 (dh:H.natDegree=2048) (dh':H.derivative.natDegree=0)
 (da:a.natDegree≤70) (dd:d.natDegree≤70) (dq:Q.natDegree≤24) (dL:L.natDegree≤140)
 (an:a≠0) (LL:L≠0) (cap:32*a.natDegree+2*L.natDegree<2048)
 (eq:(a^32*l+b^32)*L=Q*(a*H+d)):
  a.natDegree≤7 ∧ (a*Q*L).derivative=0:=by
 let N:=a^32*l+b^32
 have eq1:N*L^2=a*Q*L*H+d*Q*L:=by
  unfold N
  linear_combination L*eq
 have hN:N.derivative=a^32*l.derivative:=by
  unfold N;rw[derivative_add,derivative_mul,u0E,u0E,zero_mul,zero_add,add_zero]
 have h:=congrArg Polynomial.derivative eq1
 try dsimp only at h
 rw[derivative_mul,derivative_pow,show ((2:ℕ):F)=0 by simp[CharTwo.two_eq_zero],map_zero,zero_mul,zero_mul,mul_zero,add_zero,hN,
   derivative_add,derivative_mul] at h
 have ld:(a^32*l.derivative*L^2).natDegree=32*a.natDegree+2*L.natDegree:=by
  rw[natDegree_mul (mul_ne_zero (pow_ne_zero 32 an) ln) (pow_ne_zero 2 LL),
     natDegree_mul (pow_ne_zero 32 an) ln,natDegree_pow,natDegree_pow,dl];omega
 have ub {x:F[X]} (dx:x.natDegree≤70):(x*Q*L).natDegree≤234:=
  natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (by omega)) dL)
 have t1:(a*Q*L*H.derivative).natDegree≤234:=natDegree_mul_le.trans (by rw[dh',add_zero];exact ub da)
 have t2:(d*Q*L).derivative.natDegree≤234:=(natDegree_derivative_le _).trans (by have:=ub dd;omega)
 have t3: (a*Q*L*H.derivative+(d*Q*L).derivative).natDegree≤234:=
  (natDegree_add_le _ _).trans (max_le t1 t2)
 have hz:(a*Q*L).derivative=0:=by
  by_contra ne
  have hn:H≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
  have lt:=natDegree_mul ne hn
  rw[dh] at lt
  rw[add_assoc] at h
  have hu:=congrArg natDegree h
  rw[natDegree_add_eq_left_of_natDegree_lt (by omega)] at hu
  omega
 rw[hz,zero_mul,zero_add] at h
 rw[h] at ld
 exact ⟨by omega,hz⟩
private theorem align [IsAlgClosed F] {C₀ M a Q L:F[X]}
 (an:a≠0) (da:a.natDegree=0) (mn:M≠0) (ln:L≠0)
 (cp:∀x:F,M.rootMultiplicity x≤1)
 (eq:Q*C₀=M*L) (h:(a*Q*L).derivative=0):
 M∣C₀:=by
 classical
 have ha:=derivative_of_natDegree_zero da
 rw[mul_assoc,derivative_mul,ha,zero_mul,zero_add] at h
 have hz: (Q*L).derivative=0:=(mul_eq_zero.mp h).resolve_left an
 have e:Q*L*C₀=M*L^2:=by linear_combination L*eq
 have d:=congrArg Polynomial.derivative e
 try dsimp only at d
 rw[derivative_mul,hz,zero_mul,zero_add,derivative_mul,derivative_pow,
   show ((2:ℕ):F)=0 by simp[CharTwo.two_eq_zero],map_zero,zero_mul,zero_mul,mul_zero,add_zero] at d
 have k:M*C₀.derivative=M.derivative*C₀:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 ln)
  linear_combination C₀*d-C₀.derivative*e
 apply (IsAlgClosed.splits _).dvd_of_roots_le_roots mn
 apply Multiset.le_iff_count.mpr
 by_cases cn:C₀=0
 ·subst C₀
  exfalso;apply mul_ne_zero mn ln;rw[←eq,mul_zero]
 intro x
 rw[count_roots,count_roots]
 by_cases z:M.eval x=0
 ·obtain ⟨S,hS⟩:=dvd_iff_isRoot.mpr (show M.IsRoot x from z)
  have sn:S.eval x≠0:=by
   intro bad
   have dv:(Polynomial.X-C x)^2∣M:=by
    obtain ⟨T,hT⟩:=dvd_iff_isRoot.mpr (show S.IsRoot x from bad)
    exact ⟨T,by rw[hS,hT];ring⟩
   have:= (le_rootMultiplicity_iff mn).mpr dv
   have:=cp x
   omega
  have d0:M.derivative.eval x≠0:=by rw[hS,derivative_mul];simpa using sn
  have v:=congrArg (Polynomial.eval x) k
  rw[eval_mul,eval_mul,z,zero_mul] at v
  have v0:C₀.eval x=0:=(mul_eq_zero.mp v.symm).resolve_left d0
  exact (cp x).trans ((rootMultiplicity_pos cn).mpr v0)
 rw[rootMultiplicity_eq_zero z];omega
private theorem core [IsAlgClosed F] (η:BF64 →+* F)
 {e p a b d f:F[X]} {m:ℕ}
 (cp:IsCoprime e p) (en:e≠0) (top:1900<=e.natDegree)
 (dp:p.natDegree<=2001) (de:e.natDegree<=2001) (dm:m<=300)
 (da:a.natDegree<=m) (db:b.natDegree<=m) (dd:d.natDegree<=m) (df:f.natDegree<=m)
 (nz:a≠0\/b≠0)
 (prim:∀x:F,a.eval x=0→b.eval x=0→d.eval x=0→f.eval x=0->False)
 (low:(a*p+b*e)*linear η rowH+(d*p+f*e)=0)
 (high:p*(a^32*linear η low3+b^32)=
  e*(linear η rowY*(a^32*linear η low3+b^32)+(d^32*linear η low3+f^32))):False:=by
 let l:=linear η low3
 let y:=linear η rowY
 let h:=linear η rowH
 let N:=a^32*l+b^32
 let T:=d^32*l+f^32
 have dl:l.natDegree=16:=udv η low3 4 (by decide) (by decide +kernel)
 have dy:y.natDegree=16:=udv η rowY 4 (by decide) (by decide +kernel)
 have dh:h.natDegree=2048:=degH67 η
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 obtain ⟨ns,_,_,_,eq⟩:=u5Y (unt η) 0 a b
 obtain ⟨ts,_,_,_,_⟩:=u5Y (unt η) 0 d f
 simp only[zero_pow (by decide:(32:ℕ)≠0),zero_mul,zero_add] at ns ts eq
 have nn:N≠0:=by intro z;obtain ⟨_,u,v⟩:=eq z;exact nz.elim (· u) (· v)
 have nzδ:(unt η).δ≠0:=(map_ne_zero η).mpr
    (show elt 8615348176850615613≠0 from by decide +kernel)
 have grow:N.natDegree+8<=(y*N+T).natDegree:=rise (d:=d) (f:=f) (unt η) nzδ nn
 have wn:y*N+T≠0:=by intro z;rw[z,natDegree_zero] at grow;omega
 change p*N=e*(y*N+T) at high
 change (a*p+b*e)*h+(d*p+f*e)=0 at low
 have pn:p≠0:=left_ne_zero_of_mul (show p*N≠0 from high.symm ▸ mul_ne_zero en wn)
 have hdp:=congrArg natDegree high
 rw[natDegree_mul pn nn,natDegree_mul en wn] at hdp
 have gap:e.natDegree+8<=p.natDegree:=by omega
 have hp:1900<=p.natDegree:=by omega
 have openrow {r s:F[X]} (ds:s.natDegree<=300) (e0:r*p+s*e=0):r=0/\s=0:=by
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
  .have q:a*h+d=0:=by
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
 obtain ⟨mm,div,cap⟩:=height (m:=u) (by unfold u;omega) (by unfold u;omega)
  (by unfold u;omega) (by unfold u;omega) det prim dl' mn ⟨e,mx.trans (mul_comm _ _)⟩
   ⟨p-y*e,mt.trans (mul_comm _ _)⟩
 have dn:N.natDegree=e.natDegree+M.natDegree:=by rw[mx,natDegree_mul en mn]
 have dt:T.natDegree<=2017+M.natDegree:=by
  have t:(y*e).natDegree<=2017:=natDegree_mul_le.trans (by omega)
  have h:(p-y*e).natDegree<=2017:=(natDegree_sub_le p (y*e)).trans (max_le (by omega) t)
  rw[mt];exact natDegree_mul_le.trans (Nat.add_le_add h le_rfl)
 have dn1:32*a.natDegree<=N.natDegree /\ 32*b.natDegree<=N.natDegree /\ N.natDegree%16=0:=linDeg dl nn
 have dt1:32*d.natDegree<=T.natDegree /\ 32*f.natDegree<=T.natDegree /\ T.natDegree%16=0:=by
  by_cases z:T=0
  .have d0:d=0 /\ f=0:=by
    obtain ⟨_,_,_,_,ez⟩:=u5Y (unt η) 0 d f
    simp only[zero_pow (by decide:(32:ℕ)≠0),zero_mul,zero_add] at ez
    exact (ez z).2
   simp [d0.1,d0.2,z]
  exact linDeg dl z
 have bound:u<=70:=by
  clear * - mm dn dt gap dp dn1 dt1
  unfold u at *
  omega
 have lead:=natDegree_mul live hn
 rw[eq_neg_of_add_eq_zero_left low,natDegree_neg] at lead
 have sz:a.natDegree≤70 ∧ b.natDegree≤70 ∧ d.natDegree≤70 ∧ f.natDegree≤70:=by unfold u at bound;omega
 have lim: (d*p+f*e).natDegree≤2071:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 have small:(a*p+b*e).natDegree≤24:=by omega
 have an:a≠0:=by
  intro az
  have bn:=nz.resolve_left (not_not.mpr az)
  rw[az,zero_mul,zero_add,natDegree_mul bn en] at small
  omega
 have bn:b≠0:=by
  intro z
  rw[z,zero_mul,add_zero,natDegree_mul an pn] at small
  omega
 have same:a.natDegree+p.natDegree=b.natDegree+e.natDegree:=by
  by_contra v
  have both:=dom67 (show (a*p).natDegree≠(b*e).natDegree by
    rw[natDegree_mul an pn,natDegree_mul bn en];exact v)
  rw[natDegree_mul an pn,natDegree_mul bn en] at both
  omega
 have bdeg:32*b.natDegree=e.natDegree+M.natDegree:=by
  have h1:=natDegree_mul (pow_ne_zero 32 an) (show l≠0 by intro z;rw[z,natDegree_zero] at dl;omega)
  rw[natDegree_pow,dl] at h1
  unfold N at dn
  rw[natDegree_add_eq_right_of_natDegree_lt (by rw[natDegree_pow];omega),natDegree_pow] at dn
  exact dn
 obtain ⟨L,le⟩:=div
 have ln:L≠0:=by intro z;apply det;rw[le,z,mul_zero]
 have ls:M.natDegree+L.natDegree≤140:=by
  rw[←natDegree_mul mn ln,←le]
  exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 let Q:=a*p+b*e
 obtain ⟨C₀,ce⟩:e∣a*h+d:=cp.dvd_of_dvd_mul_right ⟨-(b*h+f),by linear_combination low⟩
 have ce2:p*C₀=b*h+f:=by
  apply mul_left_cancel₀ en
  linear_combination low-p*ce-(e*(b*h+f))*CharTwo.two_eq_zero (R:=F[X])
 have cross:Q*C₀=M*L:=by
  unfold Q
  linear_combination le+a*ce2-b*ce+(b*(a*h+d))*CharTwo.two_eq_zero (R:=F[X])
 have deq:(a^32*l+b^32)*L=Q*(a*h+d):=by
  change N*_=_
  rw[mx,ce]
  linear_combination -e*cross
 obtain ⟨l0,l0n,l0e⟩:=u1v η
 have ld:l.derivative.natDegree=0:=by unfold l;rw[l0e,natDegree_C]
 have hl:l.derivative≠0:=by unfold l;rw[l0e];exact C_ne_zero.mpr l0n
 have hd:h.derivative.natDegree=0:=by unfold h;rw[u0G,natDegree_C]
 obtain ⟨tiny,hz⟩:=descend ld hl dh hd sz.1 sz.2.2.1 small (by omega:L.natDegree≤140) an ln (by omega) deq
 have big:(y*N).natDegree<T.natDegree:=by
  by_contra! bad
  have:=natDegree_add_le (y*N) T
  have:=natDegree_mul_le (p:=y) (q:=N)
  omega
 rw[natDegree_add_eq_right_of_natDegree_lt big] at hdp
 have sm:a.natDegree=0 ∧ b.natDegree=64:=by
  clear * - mm bound dt1 dn dn1 same hdp tiny top dp bdeg gap
  have gl:e.natDegree+50≤p.natDegree:=by omega
  have gu:p.natDegree≤e.natDegree+70:=by omega
  have gm:p.natDegree=e.natDegree+64:=by clear * - gl gu hdp dt1 bdeg dn;omega
  omega
 have cn:C₀≠0:=by intro z;rw[z,mul_zero] at cross;exact mul_ne_zero mn ln cross.symm
 have mc:M.natDegree=C₀.natDegree:=by
  have hh:=natDegree_mul an hn
  have cc:=congrArg natDegree ce
  rw[natDegree_add_eq_left_of_natDegree_lt (by omega),natDegree_mul en cn] at cc
  omega
 obtain ⟨V,ve⟩:=align an sm.1 mn ln cap cross hz
 have vn:V≠0:=by intro z;exact cn (by rw[ve,z,mul_zero])
 have vd:V.natDegree=0:=by rw[ve,natDegree_mul mn vn] at mc;omega
 obtain ⟨v,rfl⟩:∃v:F,V=C v:=⟨_,eq_C_of_natDegree_eq_zero vd⟩
 apply finalQ η (v:=v) an sm.1 sm.2 sz.2.2.1 sz.2.2.2
 ·change C v*N=_
  rw[mx,ce,ve];ring
 change C v*T=_
 rw[mt,←mul_assoc,show C v*(p-y*e)*M=(p-y*e)*C₀ by rw[ve];ring]
 change _=(b+y*a)*h+(f+y*d)
 linear_combination ce2+y*ce-(y*(a*h+d))*CharTwo.two_eq_zero (R:=F[X])
private theorem unU {m:ℕ} {a:F[X]} {x:F} (u:a.eval x=0) (d:a.natDegree<=m):
 ∃r:F[X],a=(Polynomial.X-C x)*r /\ r.natDegree<=m-1 /\ (a≠0->0<m):=by
 obtain ⟨r,e⟩:=dvd_iff_isRoot.mpr (show a.IsRoot x from u)
 refine ⟨r,e,?_⟩
 by_cases zr:r=0
 .simp [zr] at e
  simp [zr,e]
 rw[e,natDegree_mul (X_sub_C_ne_zero x) zr,natDegree_X_sub_C] at d
 exact ⟨by omega,fun _=>by omega⟩
private theorem minimal [IsAlgClosed F] (η:BF64 →+* F)
 {e p a b d f:F[X]} {m:ℕ}
 (cp:IsCoprime e p) (en:e≠0) (top:1900<=e.natDegree)
 (dp:p.natDegree<=2001) (de:e.natDegree<=2001) (dm:m<=300)
 (da:a.natDegree<=m) (db:b.natDegree<=m) (dd:d.natDegree<=m) (df:f.natDegree<=m)
 (nz:a≠0\/b≠0)
 (low:(a*p+b*e)*linear η rowH+(d*p+f*e)=0)
 (high:p*(a^32*linear η low3+b^32)=
  e*(linear η rowY*(a^32*linear η low3+b^32)+(d^32*linear η low3+f^32))):False:=by
 induction m using Nat.strong_induction_on generalizing a b d f with
 | ind m ih=>
  by_cases prim:∀x:F,a.eval x=0→b.eval x=0→d.eval x=0→f.eval x=0->False
  .exact core η cp en top dp de dm da db dd df nz prim low high
  push Not at prim
  obtain ⟨x,za,zb,zd,zf,_⟩:=prim
  obtain ⟨A,ea,ua,ha⟩:=unU za da
  obtain ⟨B,eb,ub,hb⟩:=unU zb db
  obtain ⟨D,ed,ud,_⟩:=unU zd dd
  obtain ⟨E,ee,ue,_⟩:=unU zf df
  have pos:0<m:=nz.elim ha hb
  apply ih (m-1) (by omega) (by omega) ua ub ud ue
  .exact nz.imp (fun q z=>q (by rw[ea,z,mul_zero])) (fun q z=>q (by rw[eb,z,mul_zero]))
  .apply mul_left_cancel₀ (X_sub_C_ne_zero x)
   rw[ea,eb,ed,ee] at low
   linear_combination low
  apply mul_left_cancel₀ (pow_ne_zero 32 (X_sub_C_ne_zero x))
  rw[ea,eb,ed,ee] at high
  simp only[mul_pow] at high
  linear_combination high
theorem reject (η:BF64 →+* F)
 {e p a b d f:F[X]}
 (cp:IsCoprime e p) (en:e≠0) (top:1900<=e.natDegree)
 (dp:p.natDegree<=2001) (de:e.natDegree<=2001)
 (da:a.natDegree<=300) (db:b.natDegree<=300) (dd:d.natDegree<=300) (df:f.natDegree<=300)
 (nz:a≠0\/b≠0)
 (low:(a*p+b*e)*linear η rowH+(d*p+f*e)=0)
 (high:p*(a^32*linear η low3+b^32)=
  e*(linear η rowY*(a^32*linear η low3+b^32)+(d^32*linear η low3+f^32))):False:=by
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
 apply minimal (m:=300) (a:=φ a) (b:=φ b) (d:=φ d) (f:=φ f)
   (σ.comp η) (cp.map φ) (nn en) (by rwa[hd]) (by rwa[hd]) (by rwa[hd])
   le_rfl (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (nz.imp nn nn)
 .simpa only[map_add,map_mul,map_pow,map_zero,hl] using congrArg φ low
 simpa only[map_add,map_mul,map_pow,hl] using congrArg φ high
private theorem step78 {x y a r:F[X]} (cp:IsCoprime y x)
 (dy:19200<y.natDegree) (da:a.natDegree<=19200) (k:ℕ) (e:a*x^k+r*y=0):
 a=0 ∧ r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have wa:y∣a:=(cp.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra ne
  exact (not_le.mpr dy) ((natDegree_le_of_dvd wa ne).trans da)
 have ny:y≠0:=by intro q;rw[q,natDegree_zero] at dy;omega
 rw[z,zero_mul,zero_add] at e
 exact ⟨z,(mul_eq_zero.mp e).resolve_right ny⟩
private theorem pair78 {A B D E a b d f x y:F[X]} (cp:IsCoprime y x)
 (top:19200<y.natDegree)
 (dA:A.natDegree≤9600) (dB:B.natDegree≤9600) (dD:D.natDegree≤9600) (dE:E.natDegree≤9600)
 (da:a.natDegree≤9600) (db:b.natDegree≤9600) (dd:d.natDegree≤9600) (df:f.natDegree≤9600)
 (eq:(A*x+B*y)*(d*x+f*y)-(D*x+E*y)*(a*x+b*y)=0) (l:F[X]):
 (A*l+B)*(d*l+f)=(D*l+E)*(a*l+b):=by
 have sm {u v w z:F[X]} (hu:u.natDegree≤9600) (hv:v.natDegree≤9600)
     (hw:w.natDegree≤9600) (hz:z.natDegree≤9600):
     (u*v-w*z).natDegree≤19200:=(natDegree_sub_le _ _).trans
       (max_le (natDegree_mul_le.trans (Nat.add_le_add hu hv)) (natDegree_mul_le.trans (Nat.add_le_add hw hz)))
 let mid:=A*f-E*a+(B*d-D*b)
 have m:mid.natDegree≤19200:=(natDegree_add_le _ _).trans
  (max_le (sm dA df dE da) (sm dB dd dD db))
 obtain ⟨r,s⟩:=step78 (r:=mid*x+(B*f-E*b)*y) cp top (sm dA dd dD da) 2
  (by unfold mid;linear_combination eq)
 obtain ⟨t,u⟩:=step78 (r:=B*f-E*b) cp top m 1 (by linear_combination s)
 unfold mid at t
 linear_combination l^2*r+l*t+u
end
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open uoI
private theorem filterMul (i:ℕ) (p q:F[X]):
  residue 32 i (p*q^32)=residue 32 i p*q^32:=by
 ext n
 rw[coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 .apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem
  have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^32).coeff v=0
  .rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=uiL q 5 v z
  norm_num at hk
  rw[coeff_residue,ite_eq_left (show u%32=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro ⟨u,v⟩ mem
 have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^32).coeff v=0
 .rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=uiL q 5 v z
 norm_num at hk
 rw[coeff_residue,ite_eq_right (show u%32≠i by omega),zero_mul]
private theorem rootAux [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 32 i p=Polynomial.X^i*q^32:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp
  obtain ⟨b,eb⟩:=hq
  exact ⟨a+b,by rw[residue_add,ea,eb,show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases eq:n%32=i
  .have h:residue 32 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    .subst j;simp[coeff_residue,eq]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[5]) c
   have d:z^32=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 5
   refine ⟨C z*Polynomial.X^(n/32),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/32*32=n by omega]
  refine ⟨0,?_⟩
  rw[zero_pow (by decide:(32:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  .subst j;simp[coeff_residue,eq]
  simp[coeff_residue,coeff_monomial,k]
private theorem root [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 32 i p=Polynomial.X^i*q^32/\32*q.natDegree<=p.natDegree:=by
 obtain ⟨q,e⟩:=rootAux i p
 refine ⟨q,e,?_⟩
 by_cases zero:q=0
 .simp[zero]
 have bound:(residue 32 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at bound
 omega
private theorem uvW {A B:F[X]} (nz:A≠0\/B≠0):
 ∃ i:ℕ,residue 32 i A≠0\/residue 32 i B≠0:=by
 have aux (x:F[X]) (nx:x≠0):residue 32 (x.natDegree%32) x≠0:=by
  intro z
  have w:=congrArg (fun p:F[X]=>p.coeff x.natDegree) z
  simp only[coeff_residue,ite_true,coeff_zero] at w
  exact leadingCoeff_ne_zero.mpr nx w
 rcases nz with h|h
 .exact ⟨_,Or.inl (aux _ h)⟩
 exact ⟨_,Or.inr (aux _ h)⟩
private theorem project {A B a b:F[X]} {i:ℕ} (p e:F[X])
 (ea:residue 32 i A=Polynomial.X^i*a^32)
 (eb:residue 32 i B=Polynomial.X^i*b^32):
 residue 32 i (A*p^32+B*e^32)=Polynomial.X^i*(a*p+b*e)^32:=by
 rw[residue_add,filterMul,filterMul,ea,eb]
 rw[show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2]
 ring
private theorem minor [PerfectRing F 2] (η:BF64 →+* F)
 {A B D E p e:F[X]}
 (dA:A.natDegree<=9600) (dB:B.natDegree<=9600)
 (dD:D.natDegree<=9600) (dE:E.natDegree<=9600)
 (dp:p.natDegree<=2001) (de:e.natDegree<=2001) (large:1900<=e.natDegree)
 (en:e≠0) (cp:IsCoprime (e^32) (p^32))
 (live:A*linear η low3+B≠0)
 (eq:(A*p^32+B*e^32)*(linear η rowH)^32+(D*p^32+E*e^32)=0)
 (mix:p*(A*linear η low3+B)=
  e*(linear η rowY*(A*linear η low3+B)+(D*linear η low3+E))):False:=by
 obtain ⟨i,hi⟩:=uvW (A:=A) (B:=B) (by by_contra! h;simp [h.1,h.2] at live)
 obtain ⟨a,ea,da⟩:=root i A
 obtain ⟨b,eb,db⟩:=root i B
 obtain ⟨d,ed,dd⟩:=root i D
 obtain ⟨f,ef,df⟩:=root i E
 let h:=linear η rowH
 let y:=linear η rowY
 let l:=linear η low3
 have low:(a*p+b*e)*h+(d*p+f*e)=0:=by
  have q:=congrArg (residue 32 i) eq
  have rz:residue 32 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,filterMul,project _ _ ea eb,project _ _ ed ef,rz,mul_assoc,<-mul_add] at q
  have v:=(mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
  apply eq_zero_of_pow_eq_zero (n:=2^5)
  rw[add_pow_char_pow _ _ 2,mul_pow]
  exact v
 have up:=congrArg (fun z:F[X]=>z^(2^5)) low
 rw[add_pow_char_pow _ _ 2,mul_pow,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,
   mul_pow,mul_pow,mul_pow,mul_pow,zero_pow (by decide:(2^5:ℕ)≠0),show (2^5:ℕ)=32 by decide] at up
 let N:=a^32*l+b^32
 let T:=d^32*l+f^32
 have top:19200<(e^32).natDegree:=by rw[natDegree_pow];omega
 have rel:(A*l+B)*T=(D*l+E)*N:=by
  apply pair78 cp top dA dB dD dE
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
  change (A*p^32+B*e^32)*h^32+(D*p^32+E*e^32)=0 at eq
  linear_combination (A*p^32+B*e^32)*up-(a^32*p^32+b^32*e^32)*eq
 have link:p*N=e*(y*N+T):=by
  change p*(A*l+B)=e*(y*(A*l+B)+(D*l+E)) at mix
  apply mul_left_cancel₀ live
  change (A*l+B)*_=(A*l+B)*_
  linear_combination N*mix-e*rel
 have nn:a≠0\/b≠0:=by
  rcases hi with u|v
  .exact .inl (by intro zz;apply u;simp [ea,zz])
  exact .inr (by intro zz;apply v;simp [eb,zz])
 have small:IsCoprime e p:=(IsCoprime.pow_iff (by decide:0<(32:ℕ)) (by decide:0<(32:ℕ))).mp cp
 exact reject η small en large dp de (by omega) (by omega) (by omega) (by omega) nn low link
theorem eliminate [PerfectRing F 2] (η:BF64 →+* F)
 {A B e p:F[X]} (an:A≠0) (bn:B≠0) (en:e≠0)
 (cp:IsCoprime (e^32) (p^32)) (dp:p.natDegree≤2001) (de:e.natDegree≤2001)
 (lo:1900≤e.natDegree) (size:A.natDegree+B.natDegree≤7400)
 (eq:(linear η high3*e+p)*B=(linear η low3*e^32+p^32)*A):False:=by
 let h:=linear η rowH
 let y:=linear η rowY
 let l:=linear η low3
 let U:=A*(e*B)
 let V:=A*((y*e+p)*B)
 let xv:=U.derivative
 let zv:=V.derivative
 let yv:=xv*l+l.derivative*U
 let wv:=zv*l+l.derivative*V
 have ld:l.natDegree=16:=(unt η).dl
 have yd:y.natDegree=16:=(unt η).dy
 obtain ⟨v,vn,vl⟩:=u1v η
 have ll:l.derivative.natDegree=0:=by unfold l;rw[vl,natDegree_C]
 have ln:l.derivative≠0:=by unfold l;rw[vl];exact C_ne_zero.mpr vn
 have du:U.natDegree≤9401:=by
  have:=natDegree_mul_le (p:=e) (q:=B)
  exact natDegree_mul_le.trans (by omega)
 have dv:V.natDegree≤9417:=by
  have:=natDegree_mul_le (p:=y) (q:=e)
  have:=natDegree_add_le (y*e) p
  have:=natDegree_mul_le (p:=y*e+p) (q:=B)
  exact natDegree_mul_le.trans (by omega)
 have dx:xv.natDegree≤9401:=(natDegree_derivative_le U).trans ((Nat.sub_le _ _).trans du)
 have dz:zv.natDegree≤9417:=(natDegree_derivative_le V).trans ((Nat.sub_le _ _).trans dv)
 have dy:yv.natDegree≤9600:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 have dw:wv.natDegree≤9600:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 have rel:h^32*U+V=(l*e^32+p^32)*A^2:=by
  rw[high67 η] at eq
  unfold U V h y l
  linear_combination A*eq
 have diff:h^32*xv+zv=l.derivative*e^32*A^2:=by
  have hd:=congrArg Polynomial.derivative rel
  rw[derivative_add,derivative_mul,u0E,zero_mul,zero_add] at hd
  conv_rhs at hd => rw[derivative_mul,
    derivative_add,derivative_mul,u0E,u0E,mul_zero,add_zero,add_zero,derivative_pow,
    show ((2:ℕ):F)=0 by simp[CharTwo.two_eq_zero],map_zero,zero_mul,zero_mul,mul_zero,add_zero]
  exact hd
 have xy:xv*l+yv=l.derivative*U:=by unfold yv;rw[←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have zw:zv*l+wv=l.derivative*V:=by unfold wv;rw[←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 apply minor η (A:=xv) (B:=yv) (D:=zv) (E:=wv) (by omega) dy (by omega) dw dp de lo en cp
 ·rw[xy];exact mul_ne_zero ln (mul_ne_zero an (mul_ne_zero en bn))
 ·change (xv*p^32+yv*e^32)*h^32+(zv*p^32+wv*e^32)=0
  unfold yv wv
  linear_combination (p^32+l*e^32)*diff+l.derivative*e^32*rel+
     ((p^32+l*e^32)*l.derivative*e^32*A^2)*CharTwo.two_eq_zero (R:=F[X])
 change p*(xv*l+yv)=e*(y*(xv*l+yv)+(zv*l+wv))
 rw[xy,zw]
 unfold U V
 linear_combination -(e^2*y*l.derivative*A*B)*CharTwo.two_eq_zero (R:=F[X])
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
variable {K I:Type} [Field K] [Fintype K] [Fintype I] (D:I → K) (j:Function.Injective D) (hi:Fintype.card I=2097152) (cK:Fintype.card K=2^192)
include j hi in
private theorem fqRoot {P:K[X]} (n:P≠0) (small:P.natDegree<2097152):
 ∃i,P.eval (D i)≠0:=by
 classical
 by_contra! h
 have sub:(Finset.univ.image D)⊆P.roots.toFinset:=by
  intro x hx
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
  exact Multiset.mem_toFinset.mpr ((mem_roots n).mpr (h i))
 have le:=(Finset.card_le_card sub).trans (Multiset.toFinset_card_le _)
 rw[Finset.card_image_of_injective _ j,Finset.card_univ,hi] at le
 exact (not_le.mpr small) (le.trans (card_roots' P))
include cK in
private theorem fqOne {z:K} (h:z^31=1):z=1:=by
 have n:z≠0:=by intro f;rw[f,zero_pow (by decide:(31:ℕ)≠0)] at h;exact zero_ne_one h
 have s:=FiniteField.pow_card_sub_one_eq_one z n
 rw[cK] at s
 have p:31*(((2^192-1)*10+1)/31)=(2^192-1)*10+1:=by decide
 have r:=congrArg (fun i:ℕ=>z^i) p
 try dsimp only at r
 rw[pow_mul,h,one_pow,pow_succ,pow_mul,s,one_pow,one_mul] at r
 exact r.symm
include j hi cK in
theorem constantQ {A B G J U:K[X]} (jn:J≠0) (jb:J=G*A) (ub:U=G*B)
 (ad:A.natDegree=0) (bd:B.natDegree=0)
 (dj:J.natDegree=65536)
 (h:∀i,U.eval (D i)=(J.eval (D i))^32):False:=by
 obtain ⟨a,rfl⟩:∃v:K,A=C v:=⟨_,eq_C_of_natDegree_eq_zero ad⟩
 obtain ⟨b,rfl⟩:∃v:K,B=C v:=⟨_,eq_C_of_natDegree_eq_zero bd⟩
 have an:a≠0:=C_ne_zero.mp (right_ne_zero_of_mul (show G*C a≠0 by rw[←jb];exact jn))
 have jp:J*C b=U*C a:=by rw[jb,ub];ring
 have v (i) (ne:J.eval (D i)≠0):
     b=J.eval (D i)^31*a:=by
  have e:=congrArg (Polynomial.eval (D i)) jp
  rw[eval_mul,eval_C,eval_mul,h,eval_C,show (32:ℕ)=31+1 by decide,pow_succ'] at e
  apply mul_left_cancel₀ ne
  rw[e,mul_assoc]
 obtain ⟨i,ni⟩:=fqRoot D j hi jn (by omega)
 let c:=J.eval (D i)
 have p:J-C c≠0:=by intro z;rw[sub_eq_zero.mp z,natDegree_C] at dj;omega
 obtain ⟨k,nj⟩:=fqRoot D j hi (mul_ne_zero jn p) (by
  rw[natDegree_mul jn p]
  have hh:=natDegree_sub_le J (C c)
  rw[natDegree_C] at hh;omega)
 rw[eval_mul,eval_sub,eval_C] at nj
 have m:=v k (left_ne_zero_of_mul nj)
 have e:=mul_right_cancel₀ an (m.symm.trans (v i ni))
 have eq:J.eval (D k)/c=1:=fqOne cK (by rw[div_pow,e,div_self (pow_ne_zero _ ni)])
 exact right_ne_zero_of_mul nj (sub_eq_zero.mpr ((div_eq_one_iff_eq ni).mp eq))
end
end ProximityPrize.SubmissionBinaryLower.ucG.QH78
