import ProximityPrize.SubmissionBinaryLower.Wdegree81
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE.A73
open Polynomial Fq
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2] [IsAlgClosed F]

private lemma flsz {a c d f g e p M l w:F[X]}
 (dl:∀x:F,(derivative l).eval x≠0)
 (an:a≠0)(en:e≠0)(dd:d.natDegree≤53)(df:f.natDegree≤53)(dg:g.natDegree≤53)
 (da:a.natDegree≤53)(dc:c.natDegree≤53)(de:e.natDegree≤1202)
 (dn:A67.baf a 0 c d f g≠0)(prim:bil a 0 c d f g)
 (ce:c=a*w^2) (wd:w.natDegree=16)
 (mn:M≠0) (mx:a^32*l^2+c^32=e*M)
 (mt:d^32*l^2+f^32*l+g^32=p*M) (le:l.natDegree=16):
 a.natDegree≤11 ∧ d*w^2+f*w+g≠0:=by
 classical
 let Q:=d*w^2+f*w+g
 have qn:a*Q≠0:=by
  intro h
  apply dn
  unfold A67.baf
  rw[ce]
  unfold Q at h
  linear_combination (norm:=ring_nf) (a*(d*w^2+f*w+g))*h-CharTwo.two_eq_zero (R:=F[X])*(a^2*((d*w^2+g)*(f*w)+2*d*w^2*g))
 have cap:∀x:F,M.rootMultiplicity x≤2:=by
  apply (ihj (m:=53) da (by simp) dc dd df dg dn prim dl mn ?_ ?_).1
  ·simp only[zero_pow (by decide:32≠0),zero_mul,add_zero,mx];exact dvd_mul_left _ _
  simp only[mt];exact dvd_mul_left _ _
 have sub:M∣(a*Q)^2:=by
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots mn
  apply Multiset.le_iff_count.mpr
  intro x
  rw[count_roots,count_roots,pow_two,rootMultiplicity_mul (mul_ne_zero qn qn)]
  by_cases z:M.eval x=0
  ·have vanish:(a*Q).eval x=0:=by
    have m:=congrArg (eval x) mx
    have t:=congrArg (eval x) mt
    simp only [ce,eval_add,eval_mul,eval_pow,z,mul_zero,mul_pow] at m t
    rw[eval_mul]
    by_cases ax:a.eval x=0
    ·rw[ax,zero_mul]
    have u:l.eval x=w.eval x^32:=by
     have eq:a.eval x^32*(l.eval x+w.eval x^32)^2=0:=by
      linear_combination m+CharTwo.two_eq_zero (R:=F)*(a.eval x^32*l.eval x*w.eval x^32)
     have h:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp eq).resolve_left (pow_ne_zero 32 ax))
     exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
    rw[u] at t
    have v:(Q.eval x)^32=0:=by
     unfold Q
     simp only[eval_add,eval_mul,eval_pow,show (32:ℕ)=2^5 by rfl,add_pow_char_pow,mul_pow]
     convert t using 1
     ring
    rw[eq_zero_of_pow_eq_zero v,mul_zero]
   have pd:=(rootMultiplicity_pos qn).mpr (show (a*Q).IsRoot x from vanish)
   have:=cap x
   omega
  rw[rootMultiplicity_eq_zero z];simp
 have size:=natDegree_le_of_dvd sub (pow_ne_zero 2 qn)
 rw[natDegree_pow,natDegree_mul an (right_ne_zero_of_mul qn)] at size
 have q:Q.natDegree≤85:=by
  unfold Q
  apply(natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by omega)
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  apply natDegree_mul_le.trans;omega
 have L:(a^32*l^2).natDegree≤32*a.natDegree+32:=by
  apply natDegree_mul_le.trans;rw[natDegree_pow,natDegree_pow];omega
 have C:c.natDegree=a.natDegree+32:=by
  have wn:w≠0:=by intro hz;rw[hz,natDegree_zero] at wd;omega
  rw[ce,natDegree_mul an (pow_ne_zero 2 wn),natDegree_pow,wd]
 have E:=natDegree_mul en mn
 rw[←mx,natDegree_add_eq_right_of_natDegree_lt (by rw[natDegree_pow];omega),natDegree_pow] at E
 exact ⟨by omega,right_ne_zero_of_mul qn⟩


private lemma spC {p:F[X]} (k:F)(s:aa5 p):aa5 (C k*p):=by
 intro i hi hn
 rw[coeff_C_mul] at hn
 exact s i hi (right_ne_zero_of_mul hn)
private lemma splitSp {p q:F[X]} (hp:aa5 p)(hq:aa5 q)(n:ℕ)
 (dp:p.natDegree≤2^(n+1))(dq:q.natDegree=2^(n+1)) :
 ∃ k:F, aa5 (p+C k*q) ∧ (p+C k*q).natDegree≤2^n:=by
 have qn:q≠0:=by intro z;rw[z,natDegree_zero] at dq;exact (ne_of_gt (by positivity)) dq.symm
 have l:q.coeff (2^(n+1))≠0:=by rw[←dq,coeff_natDegree];exact leadingCoeff_ne_zero.mpr qn
 let k:= -p.coeff (2^(n+1))/q.coeff (2^(n+1))
 have s:=hp.add (spC k hq)
 refine ⟨k,s,natDegree_le_iff_coeff_eq_zero.mpr ?_⟩
 intro i hi
 by_contra hz
 obtain ⟨j,rfl⟩:=s i (by exact lt_trans (by positivity) hi) hz
 have hj:n<j:= (Nat.pow_lt_pow_iff_right (by decide:1<2)).mp hi
 apply hz
 rw[coeff_add,coeff_C_mul]
 by_cases e:j=n+1
 ·rw[e,div_mul_cancel₀ _ l,add_neg_cancel]
 have m:2^(n+1)<2^j:=Nat.pow_lt_pow_right (by decide) (by omega)
 rw[coeff_eq_zero_of_natDegree_lt (dp.trans_lt m),coeff_eq_zero_of_natDegree_lt (dq.trans_lt m),mul_zero,zero_add]


private lemma stepP {a d f Q h P N:F[X]} (an:a≠0)(fn:f≠0)(qn:Q≠0)
 (da:a.natDegree≤11)(dd:d.natDegree≤53)(df:f.natDegree≤53)(dq:Q.natDegree≤85)
 (dh:h.natDegree=2048)(dn:N.natDegree=1024)(sh:aa5 h)(sn:aa5 N)
 (eq:(a*h+d)*P^2=f*P*a^32*N+Q*a^64*N^2):
 ∃ u:F,u≠0 ∧ C u*P=a^31*f:=by
 have nn:N≠0:=by intro z;rw[z,natDegree_zero] at dn;omega
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have pn:P≠0:=by
  intro z
  simp only[z,zero_pow (by decide:2≠0),mul_zero,zero_mul,zero_add] at eq
  exact mul_ne_zero (mul_ne_zero qn (pow_ne_zero 64 an)) (pow_ne_zero 2 nn) eq.symm
 have size:(a*h+d).natDegree=a.natDegree+2048:=by
  rw[natDegree_add_eq_left_of_natDegree_lt (by rw[natDegree_mul an hn];omega),natDegree_mul an hn,dh]
 have nz:a*h+d≠0:=by intro z;rw[z,natDegree_zero] at size;omega
 have r:=natDegree_mul nz (pow_ne_zero 2 pn)
 rw[eq,size,natDegree_pow] at r
 have v:=natDegree_add_le (f*P*a^32*N) (Q*a^64*N^2)
 have t:=natDegree_mul (mul_ne_zero (mul_ne_zero fn pn) (pow_ne_zero 32 an)) nn
 have j:=natDegree_mul (mul_ne_zero qn (pow_ne_zero 64 an)) (pow_ne_zero 2 nn)
 rw[natDegree_mul (mul_ne_zero fn pn) (pow_ne_zero 32 an),natDegree_mul fn pn,natDegree_pow] at t
 rw[natDegree_mul qn (pow_ne_zero 64 an),natDegree_pow,natDegree_pow] at j
 have dp:P.natDegree≤400:=by omega
 obtain ⟨k,s1,d1⟩:=splitSp sh (sn.ad4 1) 10 dh.le (by rw[natDegree_pow,dn];rfl)
 change (h+C k*N^2).natDegree≤1024 at d1
 change aa5 (h+C k*N^2) at s1
 let H:=h+C k*N^2
 have b:(a*H+d).natDegree≤1035:=by
  apply (natDegree_add_le _ _).trans
  exact max_le (natDegree_mul_le.trans (Nat.add_le_add da d1)) (by omega)
 have split:(Q*a^64+C k*a*P^2)*N^2=(a*H+d)*P^2+f*P*a^32*N:=by
  unfold H
  linear_combination -eq-CharTwo.two_eq_zero (R:=F[X])*(f*P*a^32*N)
 have z:Q*a^64+C k*a*P^2=0:=by
  by_contra ne
  have m:=natDegree_mul ne (pow_ne_zero 2 nn)
  rw[split,natDegree_pow] at m
  have i:=natDegree_add_le ((a*H+d)*P^2) (f*P*a^32*N)
  have r:((a*H+d)*P^2).natDegree≤1835:=by apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  omega
 have eq1:(a*H+d)*P=f*a^32*N:=by
  apply mul_right_cancel₀ pn
  unfold H
  linear_combination eq+N^2*z
 obtain ⟨u,_,d2⟩:=splitSp s1 sn 9 d1 dn
 change (H+C u*N).natDegree≤512 at d2
 have split2:(a*C u*P+f*a^32)*N=(a*(H+C u*N)+d)*P:=by linear_combination -eq1
 have zz:a*C u*P+f*a^32=0:=by
  by_contra ne
  have m:=natDegree_mul ne nn
  rw[split2] at m
  have b2:(a*(H+C u*N)+d).natDegree≤523:=by
   apply (natDegree_add_le _ _).trans
   exact max_le (natDegree_mul_le.trans (Nat.add_le_add da d2)) (by omega)
  have l:=(natDegree_mul_le (p:=a*(H+C u*N)+d) (q:=P))
  omega
 have fin:C u*P=a^31*f:=by
  apply mul_left_cancel₀ an
  linear_combination (eq_neg_of_add_eq_zero_left zz).trans (CharTwo.neg_eq _)
 refine ⟨u,?_,fin⟩
 intro e
 rw[e,map_zero,zero_mul] at fin
 exact mul_ne_zero (pow_ne_zero 31 an) fn fin.symm


private lemma oddImp {l y w G:F[X]}(s:Shape l y)(dw:w.natDegree=16)
 (gn:G≠0) {t B:F} (tn:t≠0)
 (eq:derivative G=C t*(C B*(l^2+w^64)+G^32)):False:=by
 have de:=natDegree_derivative_le G
 rw[eq,natDegree_C_mul tn] at de
 have dl:=s.dl
 have dm:(C B*(l^2+w^64)).natDegree≤1024:=by
  apply natDegree_mul_le.trans
  rw[natDegree_C,zero_add]
  apply (natDegree_add_le _ _).trans
  rw[natDegree_pow,natDegree_pow]
  omega
 have dg:G.natDegree≤32:=by
  by_contra h
  rw[natDegree_add_eq_right_of_natDegree_lt (by rw[natDegree_pow];omega),natDegree_pow] at de
  omega
 obtain ⟨β,be⟩:=IsAlgClosed.exists_pow_nat_eq B (by decide:0<32)
 let H:=C β*w^2+G
 have ep:H^32=C B*w^64+G^32:=by
  unfold H
  rw[show (32:ℕ)=2^5 by rfl,add_pow_char_pow,mul_pow,←map_pow,show (2:ℕ)^5=32 by rfl,be,←pow_mul]
 have dv:H.derivative=G.derivative:=by
  unfold H
  rw[derivative_add,derivative_mul,derivative_C,pow_two,derivative_mul,mul_comm w (derivative w),
   CharTwo.add_self_eq_zero,zero_mul,mul_zero,zero_add,zero_add]
 have m:H.derivative=C t*(C B*l^2+H^32):=by rw[dv,eq,ep];ring
 have b:=(natDegree_derivative_le G).trans (show G.natDegree-1≤31 by omega)
 rw[←dv,m,natDegree_C_mul tn] at b
 have sm:(C B*l^2).natDegree≤32:=by apply natDegree_mul_le.trans;rw[natDegree_C,natDegree_pow];omega
 have h:H.natDegree≤1:=by
  by_contra k
  rw[natDegree_add_eq_right_of_natDegree_lt (by rw[natDegree_pow];omega),natDegree_pow] at b
  omega
 have c:=natDegree_derivative_le H
 rw[m,natDegree_C_mul tn] at c
 have blockC:∀x:F,Block (C x):=by
  intro x
  obtain ⟨v,e⟩:=IsAlgClosed.exists_pow_nat_eq x (by decide:0<32)
  exact ⟨C v,by rw[←map_pow,e]⟩
 have bz:B=0:=by
  by_contra ne
  have z:=(u4i s (blockC B) (blockC (B*s.β)) ((s.dq.sc B).add (show Block (H^32) from ⟨H,rfl⟩))).1 (C_ne_zero.mpr ne)
  have zz:C B*s.t+C (B*s.β)*l+(C B*s.q+H^32)=C B*l^2+H^32:=by rw[s.low,map_mul];ring
  rw[zz] at z
  omega
 rw[bz,map_zero,zero_mul,zero_add] at eq
 have r:=natDegree_derivative_le G
 rw[eq,natDegree_C_mul tn,natDegree_pow] at r
 rw[derivative_of_natDegree_zero (by omega:G.natDegree=0)] at eq
 exact mul_ne_zero (C_ne_zero.mpr tn) (pow_ne_zero 32 gn) eq.symm


private lemma evenD (p:F[X])(n:ℕ):(p^(n*2)).derivative=0:=by
 rw[pow_mul,pow_two,derivative_mul,mul_comm (p^n).derivative,CharTwo.add_self_eq_zero]
private lemma finalD {a f l y w P:F[X]} {B u r:F} (s:Shape l y)(dw:w.natDegree=16)
 (an:a≠0) (da:a.natDegree≤11) (fn:f≠0) (un:u≠0) (rn:r≠0)
 (eq:C u*P=a^31*f) (ep:P.derivative=C r*(C B*(a^32*(l^2+w^64))+f^32)):False:=by
 classical
 let N:=l^2+w^64
 let t:=u*r
 have tn:t≠0:=mul_ne_zero un rn
 have du:derivative (C u*P)=C t*(C B*(a^32*N)+f^32):=by
  rw[derivative_mul,derivative_C,zero_mul,zero_add,ep]
  unfold t N
  rw[map_mul,mul_assoc]
 have div:a^30∣f^32:=by
  have E:C u*P=a^30*(a*f):=by rw[eq];ring
  rw[E,derivative_mul,show derivative (a^30)=0 from evenD a 15,zero_mul,zero_add] at du
  have tu:IsUnit (C t):=(isUnit_iff_ne_zero.mpr tn).map C
  have dv:a^30∣C B*(a^32*N):=dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow a (by decide:30≤32)) _) _
  exact (dvd_add_right dv).mp (tu.dvd_mul_left.mp ⟨_,du.symm⟩)
 obtain ⟨v,vv⟩:=div
 have af:a∣f:=by
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots an
  apply Multiset.le_iff_count.mpr
  intro x
  have nn:a^30*v≠0:=by rw[←vv];exact pow_ne_zero 32 fn
  have h:=congrArg (fun p:F[X]=>p.roots.count x) vv
  rw[roots_pow,roots_mul nn,roots_pow,Multiset.count_add,Multiset.count_nsmul,Multiset.count_nsmul] at h
  have z:=(Multiset.count_le_card x a.roots).trans (card_roots' a)
  omega
 obtain ⟨G,fg⟩:=af
 rw[fg] at fn
 have E:C u*P=a^32*G:=by rw[eq,fg];ring
 rw[E,derivative_mul,show derivative (a^32)=0 from evenD a 16,zero_mul,zero_add,fg,mul_pow] at du
 apply oddImp s dw (right_ne_zero_of_mul fn) (B:=B) tn
 apply mul_left_cancel₀ (pow_ne_zero 32 an)
 rw[du]
 unfold N
 ring


private lemma algebraP {a d f g e p w h N P:F[X]}(en:e≠0)
 (low:(a*p^2+(a*w^2)*e^2)*h+(d*p^2+f*p*e+g*e^2)=0)
 (E:P*e=(p+w*e)*(a^32*N)):
 (a*h+d)*P^2=f*P*a^32*N+(d*w^2+f*w+g)*a^64*N^2:=by
 have z:(a*h+d)*(p+w*e)^2+f*(p+w*e)*e+(d*w^2+f*w+g)*e^2=0:=by
  rw[CharTwo.add_sq]
  linear_combination low+CharTwo.two_eq_zero (R:=F[X])*(w*e^2*(d*w+f))
 have t: (a*h+d)*P^2+f*P*a^32*N+(d*w^2+f*w+g)*a^64*N^2=0:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 en)
  linear_combination (a^32*N)^2*z+(a*h+d)*(P*e+(p+w*e)*(a^32*N))*E+(f*e*a^32*N)*E
 rw[add_assoc] at t
 exact (eq_neg_of_add_eq_zero_left t).trans (CharTwo.neg_eq _)

theorem flatLarge81
 (η:BF64 →+* F) {a c d f g e p:F[X]}
 (da:a.natDegree≤53)(dc:c.natDegree≤53)(dd:d.natDegree≤53)(df:f.natDegree≤53)(dg:g.natDegree≤53)
 (an:a≠0)(fn:f≠0)(en:e≠0)(XA:IsCoprime e p)(dn:A67.baf a 0 c d f g≠0)(prim:bil a 0 c d f g)
 (top:808≤max p.natDegree e.natDegree)(dp:p.natDegree≤1247)(de:e.natDegree≤1202)(eg:600<e.natDegree)
 (low:(a*p^2+c*e^2)*linear η aph+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^32*(linear η anF)^2+c^32)=
  e*(linear η akR*(a^32*(linear η anF)^2+c^32)+
  (d^32*(linear η anF)^2+f^32*linear η anF+g^32)))
 (aIp:a.natDegree+8≤c.natDegree)
 (der:derivative (a^2*linear η aph+a*d)=0)
 (A B:F) (R w:F[X]) (r1:R.natDegree≤1)
 (eq:w=linear η akR+C A*(linear η anF)^2+C B*linear η anF+R^32)
 (ce:c=a*w^2) : False:=by

 have wd:=wdegree81 η da dc dd df dg an fn en XA dn prim top dp de eg low high aIp der A B R w r1 eq ce
 let l:=linear η anF
 let y:=linear η akR
 let N:=l^2+w^64
 let Q:=d*w^2+f*w+g
 let T:=d^32*l^2+f^32*l+g^32
 let P:=T+(w+y)*(a^32*N)
 have dl:l.natDegree=16:=(unt η).dl
 have fresh81_dnN:N.natDegree=1024:=by
  unfold N
  rw[natDegree_add_eq_right_of_natDegree_lt (by rw[natDegree_pow,natDegree_pow];omega),natDegree_pow,wd]
 have nn:N≠0:=by intro z;rw[z,natDegree_zero] at fresh81_dnN;omega
 have ea:a^32*l^2+c^32=a^32*N:=by unfold N;rw[ce];ring
 change p*(a^32*l^2+c^32)=e*(y*(a^32*l^2+c^32)+T) at high
 obtain ⟨M,mx⟩:=XA.dvd_of_dvd_mul_left (show e∣p*(a^32*l^2+c^32) from ⟨_,high⟩)
 have mn:M≠0:=by
  intro z
  rw[z,mul_zero,ea] at mx
  exact mul_ne_zero (pow_ne_zero 32 an) nn mx
 have mt:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ en
  rw[mx] at high
  linear_combination -high
 obtain ⟨r,rn,dr⟩:=u1v η
 change derivative l=C r at dr
 have ev:∀x:F,(derivative l).eval x≠0:=by intro x;rw[dr,eval_C];exact rn
 obtain ⟨da',qn⟩:=flsz ev an en dd df dg da dc de dn prim ce wd mn mx mt dl
 have dq:Q.natDegree≤85:=by
  apply(natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by omega)
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  apply natDegree_mul_le.trans;omega
 have rel:P*e=(p+w*e)*(a^32*N):=by
  rw[ea] at high
  unfold P
  linear_combination -high
 rw[ce] at low
 have fresh81_eqp:=algebraP en low rel
 have sw:aa5 w:=by
  rw[eq]
  exact (((ueW η akR).add (spC A ((ueW η anF).ad4 1))).add (spC B (ueW η anF))).add
   ((u1C (by omega:R.natDegree≤2)).ad4 5)
 have sn:aa5 N:=((ueW η anF).ad4 1).add (sw.ad4 6)
 obtain ⟨u,un,up⟩:=stepP an fn qn da' dd df dq (bHJ η) fresh81_dnN (ueW η aph) sn fresh81_eqp
 apply finalD (unt η) wd an da' fn un rn up (B:=B)
 have ey:w+y=C A*l^2+C B*l+R^32:=by
  change w=y+C A*l^2+C B*l+R^32 at eq
  linear_combination eq+CharTwo.two_eq_zero (R:=F[X])*y
 unfold P T N
 rw[ey]
 change derivative _=C r*(C B*(a^32*(l^2+w^64))+f^32)
 have fresh81_e32:∀p:F[X],derivative (p^32)=0:=fun p=>evenD p 16
 have e2:∀p:F[X],derivative (p^2)=0:=fun p=>evenD p 1
 simp only [derivative_mul,derivative_add,derivative_C,fresh81_e32,e2,show derivative (w^64)=0 from evenD w 32,dr,zero_mul,mul_zero,add_zero,zero_add]
 ring
end
end ProximityPrize.SubmissionBinaryLower.DE.A73

