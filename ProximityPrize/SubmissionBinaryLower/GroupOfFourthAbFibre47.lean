import ProximityPrize.SubmissionBinaryLower.FourthAb47
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossPlan430
set_option Elab.async false
set_option linter.all false
noncomputable section
section
section UnitGroupOfFourthGHard47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
namespace ueG
variable {u v:K-> K[X]} {i j:ℕ}
theorem mono (hu:ueG S i u) (k:i<= j):ueG S j u:=by
 intro n
 obtain ⟨p,h,e⟩:=hu n
 exact ⟨p,h.trans k,e⟩
theorem congr (hu:ueG S i u) (k: ∀z∈S,u z=v z):ueG S i v:=by
 intro n
 obtain ⟨p,h,e⟩:=hu n
 exact ⟨p,h,fun z hz=>by rw[<-k z hz,e z hz]⟩
theorem const (a:K[X]):ueG S 0 (fun _=>a):=by
 intro n
 exact ⟨C (a.coeff n),by simp,fun _ _=>(eval_C).symm⟩
theorem scalar (m:ℕ):ueG S m (fun z=>C (z^m)):=by
 intro n
 by_cases e:n=0
 ·exact ⟨X^m,by simp,fun z _=>by rw[coeff_C];simp[e]⟩
 exact ⟨0,by simp,fun z _=>by rw[coeff_C];simp[e]⟩
theorem add (hu:ueG S i u) (hv:ueG S j v):
  ueG S (max i j) (fun z=>u z+v z):=by
 intro n
 obtain ⟨p,h,e⟩:=hu n
 obtain ⟨r,h',e'⟩:=hv n
 refine ⟨p+r,(natDegree_add_le _ _).trans (max_le_max h h'),?_⟩
 intro z hz
 simp only[coeff_add,eval_add,e z hz,e' z hz]
theorem mul (hu:ueG S i u) (hv:ueG S j v):
  ueG S (i+j) (fun z=>u z*v z):=by
 intro n
 choose p h e using hu
 choose r h' e' using hv
 refine ⟨∑ a∈_root_.Finset.HasAntidiagonal.antidiagonal n,p a.1*r a.2,?_,?_⟩
 ·apply natDegree_sum_le_of_forall_le
  exact fun a _=>natDegree_mul_le.trans (Nat.add_le_add (h _) (h' _))
 ·intro z hz
  simp only[coeff_mul,eval_finsetSum,eval_mul,e _ z hz,e' _ z hz]
theorem deriv (hu:ueG S i u):ueG S i (fun z=>(u z).derivative):=by
 intro n
 obtain ⟨p,h,e⟩:=hu (n+1)
 refine ⟨p*C ((n+1:ℕ):K),natDegree_mul_le.trans (by simpa using h),?_⟩
 intro z hz
 simp[coeff_derivative,e z hz,mul_comm]
theorem pow (hu:ueG S i u) (m:ℕ):ueG S (m*i) (fun z=>(u z)^m):=by
 induction m with
 | zero=>simpa only [zero_mul,pow_zero] using (const (S:=S) 1)
 | succ m ih=>simpa only [Nat.succ_mul,pow_succ] using ih.mul hu
theorem interpolate (hu:ueG S i u) {T:Finset K} (sub:T⊆S) (many:i< T.card)
  (t:K) (ht:t∈S):
  u t = ∑ z∈T,C ((Lagrange.basis T id z).eval t)*(u z):=by
 apply Polynomial.ext
 intro n
 obtain ⟨p,pd,pe⟩:=hu n
 have intp:=Lagrange.eq_interpolate (s:=T) (v:=id) (f:=p)
  (Function.injective_id.injOn) ((degree_le_natDegree).trans_lt (by exact_mod_cast pd.trans_lt many))
 have h:=congrArg (fun p:K[X]=>p.eval t) intp
 simp only[Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,id_eq] at h
 simp only[finsetSum_coeff,coeff_C_mul,pe t ht]
 rw[h]
 exact Finset.sum_congr rfl fun z hz=>by rw[pe z (sub hz),mul_comm]
end ueG
end udK
end
end ubr
end
section
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
section
open udK
private theorem uDIK {a b c H n t p:K[X]}
  (an:a≠0) (ad:a.natDegree+2*t.natDegree+1726045<=H.natDegree)
  (bd:b.natDegree<=371107) (cd:c.natDegree<=2468255+H.natDegree) (hd:H.natDegree<=2097152)
  (pd:p.natDegree<=1048575) (e:a*n^4+H*b*n^2+c*t^2=0):
  (a*(t*p+n)).natDegree+620332<H.natDegree:=by
 have cap:a.natDegree+n.natDegree+620332<H.natDegree:=by
  by_cases nn:n=0
  ·rw[nn,natDegree_zero];omega
  have d:a*n^4= -(H*b*n^2+c*t^2):=by linear_combination e
  have m:=congrArg natDegree d
  rw[natDegree_mul an (pow_ne_zero _ nn),natDegree_pow,natDegree_neg] at m
  have b1:=natDegree_add_le (H*b*n^2) (c*t^2)
  have b2:=natDegree_mul_le (p:=H*b) (q:=n^2)
  have b3:=natDegree_mul_le (p:=H) (q:=b)
  have b4:=natDegree_mul_le (p:=c) (q:=t^2)
  rw[natDegree_pow] at b2 b4
  omega
 have h1:=natDegree_mul_le (p:=a) (q:=t*p+n)
 have h2:=natDegree_add_le (t*p) n
 have h3:=natDegree_mul_le (p:=t) (q:=p)
 omega
theorem uCbW {a b c H J p:K[X]} (an:a≠0)
  (ad:a.natDegree+1726045<=H.natDegree) (bd:b.natDegree<=371107) (cd:c.natDegree<=2468255+H.natDegree)
  (hd:H.natDegree<=2097152) (hs:Squarefree H) (pd:p.natDegree<=1048575)
  (jd:H.natDegree<=J.natDegree+620332) (jh:J∣H)
  (fp:J^3∣a*p^4+H*b*p^2+c) (fn:a*p^4+H*b*p^2+c≠0)
  (N T:K[X]) (tn:T≠0) (eq:a*N^4+H*b*T^2*N^2+c*T^4=0):False:=by
 obtain ⟨g,n,t,gn,cop,e,e'⟩:=split_pair (A:=N) (B:=T) (Or.inr tn)
 have t0:t≠0:=by intro h;rw[e',h,mul_zero] at tn;exact tn rfl
 have r:a*n^4+H*b*t^2*n^2+c*t^4=0:=by
  apply mul_left_cancel₀ (pow_ne_zero 4 gn)
  rw[e,e'] at eq
  linear_combination eq
 have dv:t^2∣a*n^4:=⟨-(H*b*n^2+c*t^2),by linear_combination r⟩
 obtain ⟨A,hA⟩:=(cop.symm.pow).dvd_of_dvd_mul_right dv
 have A0:A≠0:=by intro h;rw[hA,h,mul_zero] at an;exact an rfl
 have eA:A*n^4+H*b*n^2+c*t^2=0:=by
  apply mul_left_cancel₀ (pow_ne_zero 2 t0)
  rw[hA] at r
  linear_combination r
 have dA:A.natDegree+2*t.natDegree+1726045<=H.natDegree:=by
  rw[hA,natDegree_mul (pow_ne_zero _ t0) A0,natDegree_pow] at ad
  omega
 let W:=t*p+n
 have E:t^2*(a*p^4+H*b*p^2+c)=A*W^4+H*b*W^2:=by
  unfold W
  rw[hA,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  linear_combination -eA+c*t^2*CharTwo.two_eq_zero (R:=K[X])
 have wn:W≠0:=by
  intro h
  apply (mul_ne_zero (pow_ne_zero 2 t0) fn)
  rw[E,h];ring
 have dJ:J∣A*W^4:=by
  have eJ:J∣A*W^4+H*b*W^2:=E ▸ dvd_mul_of_dvd_right
   ((dvd_pow_self J (by decide:3≠0)).trans fp) (t^2)
  have h:=dvd_sub eJ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left jh b) (W^2))
  rw[show A*W^4+H*b*W^2-H*b*W^2=A*W^4 by ring] at h
  exact h
 have y:J∣(A*W)^4:=dJ.trans ⟨A^3,by ring⟩
 have z:=((hs.squarefree_of_dvd jh).dvd_pow_iff_dvd (by decide:4≠0)).mp y
 have wle:=natDegree_le_of_dvd z (mul_ne_zero A0 wn)
 unfold W at wle
 have cap:=uDIK A0 dA bd cd hd pd eA
 omega
end
section
theorem uBhY (D:ubN) (i:I) (hi:3<=D.k i) (Yp:K[X])
 (ey:Yp.eval (BinaryIRSProfile.domain i)=D.y i):
 (X-C (BinaryIRSProfile.domain i))^5∣D.gj 0+D.gj 2*Yp^4+D.gj 1*Yp^2:=by
 let π:=X-C (BinaryIRSProfile.domain i)
 let y:=D.y i
 have ep:π∣Yp+C y:=dvd_iff_isRoot.mpr (by rw[IsRoot,eval_add,eval_C,ey];exact CharTwo.add_self_eq_zero _)
 have a:π^1∣D.gj 2:=(pow_dvd_pow _ (by omega:1<=2*D.k i-5)).trans (D.utB i)
 have b:π^3∣D.gj 1:=(pow_dvd_pow _ (by omega:3<=2*D.k i-3)).trans
   (ujA.ul2 (D:=D) i)
 have c:π^5∣D.gj 2*C y^4+D.gj 1*C y^2+D.gj 0:=
  (pow_dvd_pow _ (by omega:5<=2*D.k i-1)).trans (recv47 D i)
 have a4:π^5∣D.gj 2*(Yp+C y)^4:=by
  rw[show (5:ℕ)=1+4 from rfl,pow_add]
  exact mul_dvd_mul a (pow_dvd_pow_of_dvd ep 4)
 have b2:π^5∣D.gj 1*(Yp+C y)^2:=by
  rw[show (5:ℕ)=3+2 from rfl,pow_add]
  exact mul_dvd_mul b (pow_dvd_pow_of_dvd ep 2)
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2] at a4
 rw[add_pow_char _ _ 2] at b2
 convert dvd_add (dvd_add a4 b2) c using 1
 linear_combination -(D.gj 2*C y^4+D.gj 1*C y^2)*CharTwo.two_eq_zero (R:=K[X])
theorem uBhd (A B:Finset I) (h:loc B∣loc A) {P:K[X]}
 (a:loc A^3∣P) (b:loc B^5∣P):loc A^3*loc B^2∣P:=by
 obtain ⟨Q,e⟩:=h
 have rel:IsRelPrime (loc B) Q:=IsRelPrime.of_squarefree_mul (by rw[<-e];exact uAGD _)
 have q:Q^3∣P:=(pow_dvd_pow_of_dvd (show Q∣loc A from ⟨loc B,by rw[e,mul_comm]⟩) 3).trans a
 rw[e,show (loc B*Q)^3*loc B^2=loc B^5*Q^3 by ring]
 exact rel.pow.mul_dvd b q
theorem uCQ9 (D:ubN) (A:Finset I) (Yp:K[X])
  (high:A=ugY D) (fit: ∀i∈A,Yp.eval (BinaryIRSProfile.domain i)=D.y i):
  loc A∣D.gj 1/\
  loc A^3∣D.gj 0+D.gj 2*Yp^4+D.gj 1*Yp^2/\
  loc A^2∣Mi D 1+(D.gj 1*Yp).derivative/\
  loc A^4∣Mi D 0+Mi D 1*Yp^2+Mi D 2*Yp^4+
    ((D.gj 2*Yp^4+D.gj 1*Yp^2+D.gj 0)*Yp).derivative:=by
 have h (i:I) (hi:i∈A):2<= D.k i:=(Finset.mem_filter.mp (high ▸ hi:i∈ugY D)).2
 have jet (i:I) (hi:i∈A):=uAhb D i (h i hi) Yp (fit i hi)
 refine ⟨?_,umV _ _ (fun i hi=>(jet i hi).1),
  umV _ _ (fun i hi=>(jet i hi).2.1),umV _ _ (fun i hi=>(jet i hi).2.2)⟩
 rw[<-pow_one (loc A)]
 apply umV
 intro i hi
 rw[pow_one]
 exact dvd_iff_isRoot.mpr (upT i (h i hi))
theorem uCQ5 (D:ubN) (A:Finset I) (Yp:K[X])
  (high:A=ugY D) (fit: ∀i∈A,Yp.eval (BinaryIRSProfile.domain i)=D.y i):
  let J:=loc (A∩D.Az)
  (loc A).natDegree<=J.natDegree+620332/\J∣loc A/\J∣D.P+Yp/\J^3∣D.f1.eval D.P:=by
 intro J
 have sites (i:I) (hi:i∈A∩D.Az):i∈ugY D:=
  high ▸ (Finset.mem_inter.mp hi).1
 refine ⟨?_,?_,?_,?_⟩
 ·have u:=Finset.card_union_add_card_inter A D.Az
  have m:(A∪D.Az).card<=2097152:=
   (Finset.card_le_univ _).trans (by rw[BinaryLargeGap.index_card];decide)
  have k:1476820<= D.Az.card:=le_trans (by decide) D.hAz_card
  unfold J;rw[loc_deg,loc_deg];omega
 ·rw[<-pow_one J]
  apply umV
  intro i hi
  rw[pow_one]
  exact loc_factor i A (Finset.mem_inter.mp hi).1
 ·rw[<-pow_one J]
  apply umV
  intro i hi
  obtain ⟨ha,hb⟩:=Finset.mem_inter.mp hi
  rw[pow_one,dvd_iff_isRoot,IsRoot,eval_add,fit i ha,D.hagree i hb,CharTwo.add_self_eq_zero]
 ·apply umV
  intro i hi
  have h:2<= D.k i:=(Finset.mem_filter.mp (sites i hi)).2
  exact (pow_dvd_pow _ (by omega:3<=2*D.k i-1)).trans
    (D.uABc i (Finset.mem_inter.mp hi).2)
theorem uCQ6 (D:ubN) (A:Finset I) (b:K[X]) (hb:D.gj 1=loc A*b)
  (high:A=ugY D) (cap:cost D+(D.n0+D.n1)<=371107):
  (D.gj 2).natDegree<=371107/\b.natDegree<=371107/\(D.gj 0).natDegree<=4565407/\
  (Mi D 0).natDegree<=5613981/\(Mi D 1).natDegree<=3516831/\(Mi D 2).natDegree<=1419681:=by
 obtain ⟨a,d,c⟩:=degABC D
 have h:b.natDegree<=371107:=by
  by_cases bn:b=0
  ·simp[bn]
  have s:=D.n_sum_eq_N
  rw[hb,natDegree_mul (udS _) bn,loc_deg,high,uk0] at d
  norm_num[wY,N] at s d
  omega
 have d0:=D.ulA 0
 have d1:=D.ulA 1
 have d2:=D.ulA 2
 unfold cost at *
 norm_num[Mi,ujX,wY] at a c cap d0 d1 d2 ⊢
 omega
end
section
private theorem uDIM (D:ubN) (A B:Finset I) (b:K[X])
  (hb:D.gj 1=loc A*b) (high:A=ugY D)
  (bt:B=Finset.univ.filter (fun j:I=>3<=D.k j))
  (cap:cost D+(D.n0+D.n1)<=(min 325600 (316745+21*D.n3/100))+D.n3):
  loc B∣D.gj 2/\loc B^2∣b/\
  (D.gj 2).natDegree<=(min 325600 (316745+21*(loc B).natDegree/100))+(loc B).natDegree/\b.natDegree<=(min 325600 (316745+21*(loc B).natDegree/100))+(loc B).natDegree:=by
 have cnt:(loc B).natDegree=D.n3:=by
  rw[bt]
  unfold ubN.n3
  exact loc_deg (Finset.univ.filter (fun j:I=>3<=D.k j))
 have c (i:I) (h:i∈B):3<=D.k i:=by rw[bt] at h;exact (Finset.mem_filter.mp h).2
 refine ⟨?_,?_,?_,?_⟩
 ·rw[<-pow_one (loc B)]
  apply umV
  intro j hj
  have:=c j hj
  exact (pow_dvd_pow _ (by omega:1<=2*D.k j-5)).trans (D.utB j)
 ·have e:loc B^3∣loc A*b:=by
   rw[<-hb]
   apply umV
   intro j hj
   have:=c j hj
   exact (pow_dvd_pow _ (by omega:3<=2*D.k j-3)).trans
    (ujA.ul2 (D:=D) j)
  obtain ⟨p,hp⟩:=e
  have d:loc A∣loc B*p:=by
   apply ((uAGD A).dvd_pow_iff_dvd (by decide:3≠0)).mp
   rw[mul_pow]
   exact ⟨b*p^2,by rw[<-mul_assoc,hp];ring⟩
  obtain ⟨r,hr⟩:=d
  exact ⟨r,mul_left_cancel₀ (udS A) (by rw[hp,show loc B^3*p=loc B^2*(loc B*p) by ring,hr];ring)⟩
 ·have:=(degABC D).1
  omega
 ·by_cases bn:b=0
  ·simp[bn]
  have d:=(degABC D).2.1
  have s:=D.n_sum_eq_N
  rw[hb,natDegree_mul (udS _) bn,loc_deg,high,uk0] at d
  norm_num[wY,N] at s d
  omega
theorem uA8g (S:Finset K) (q:ℕ) (D:K-> ubN) (A:Finset I)
  (Y0 Y1:K[X]) (hd:1991711<= A.card)
  (high: ∀z∈S,A=ugY (D z))
  (fit: ∀z∈S,∀i∈A,(Y0+C (z^q)*Y1).eval (BinaryIRSProfile.domain i)=(D z).y i)
  (cap: ∀z∈S,cost (D z)+((D z).n0+(D z).n1)<=371107)
  (B:Finset I) (bt:∀z∈S,B=Finset.univ.filter (fun j:I=>3<=(D z).k j))
  (sh:∀z∈S,cost (D z)+((D z).n0+(D z).n1)<=(min 325600 (316745+21*(D z).n3/100))+(D z).n3)
  (cut:∀z∈S,0<=(D z).n0+(D z).n1->cost (D z)+((D z).n0+(D z).n1)<=min ((676306-((D z).n0+(D z).n1))/2) ((316745000-278*((D z).n0+(D z).n1)+210*(D z).n3)/1000)+(D z).n3)
  (rel72:∀x∈S,94000+(denominator ((D x).gj 2)).natDegree <
    cost (D x)+((D x).n0+(D x).n1)-> ∀z∈S,cost (D z)+((D z).n0+(D z).n1)<=342071):
  ∃ f:ubr S q,∃ r:f.Rich,f.H=loc A/\f.roots52=loc B/\
   (∀z∈S,r.M0 z=Mi (D z) 0/\r.M1 z=Mi (D z) 1/\r.M2 z=Mi (D z) 2/\r.P z=(D z).P)/\
   ∀z∈S,f.a z=(D z).gj 2/\f.H*f.b z=(D z).gj 1/\f.c z=(D z).gj 0:=by
 classical
 let b:=fun z=>(D z).gj 1/loc A
 let Yz:=fun z=>Y0+C (z^q)*Y1
 let J:=fun z=>loc (A∩(D z).Az)
 have pack (z:K) (hz:z∈S):=uCQ9 (D z) A (Yz z) (high z hz) (fit z hz)
 have agree (z:K) (hz:z∈S):=uCQ5 (D z) A (Yz z) (high z hz) (fit z hz)
 have hb (z:K) (hz:z∈S):(D z).gj 1=loc A*b z:=
  (EuclideanDomain.mul_div_cancel' (udS _) (pack z hz).1).symm
 have deg (z:K) (hz:z∈S):=uCQ6 (D z) A (b z) (hb z hz) (high z hz) (cap z hz)
 have ub:(loc A).natDegree<=2097152:=by
  rw[loc_deg]
  exact (Finset.card_le_univ A).trans (by rw[BinaryLargeGap.index_card];decide)
 have fp (z:K) (hz:z∈S):
   J z^3∣(D z).gj 2*(D z).P^4+loc A*b z*(D z).P^2+(D z).gj 0:=by
  rw[<-hb z hz,<-fp_eq]
  exact (agree z hz).2.2.2
 have fn (z:K) (hz:z∈S):
   (D z).gj 2*(D z).P^4+loc A*b z*(D z).P^2+(D z).gj 0≠0:=by
  rw[<-hb z hz,<-fp_eq]
  exact (D z).u0K
 have joint (z:K) (hz:z∈S):((D z).gj 0).natDegree<=2468255+(loc A).natDegree:=by
  have:=cap z hz
  have c:=(degABC (D z)).2.2
  have g:=(D z).n_sum_eq_N
  unfold wY at c
  unfold N at g
  rw[loc_deg,high _ hz,uk0]
  omega
 have support (z:K) (hz:z∈S):((D z).gj 2).natDegree+1726045<=(loc A).natDegree:=by
  have bound:=cap z hz
  have a:=(degABC (D z)).1
  have g:=(D z).n_sum_eq_N
  unfold N at g
  rw[loc_deg,high _ hz,uk0]
  omega
 have support53 (z:K) (hz:z∈S):
   ((D z).gj 2).natDegree+2097152<=(min 325600 (316745+21*(loc B).natDegree/100))+(loc B).natDegree+(loc A).natDegree:=by
  have h:=(degABC (D z)).1
  have m:=sh z hz
  have g:=(D z).n_sum_eq_N
  unfold N at g
  have cnt:(loc B).natDegree=(D z).n3:=by
   rw[bt _ hz]
   unfold ubN.n3
   exact loc_deg (Finset.univ.filter (fun j:I=>3<=(D z).k j))
  rw[cnt,loc_deg,high _ hz,uk0]
  omega
 have cf60 (z:K) (hz:z∈S):
   ((D z).gj 0).natDegree<=2097148+(min 325600 (316745+21*(loc B).natDegree/100))+(loc B).natDegree+(loc A).natDegree:=by
  have h:=(degABC (D z)).2.2
  unfold wY at h
  have m:=sh z hz
  have g:=(D z).n_sum_eq_N
  unfold N at g
  have cnt:(loc B).natDegree=(D z).n3:=by
   rw[bt _ hz]
   unfold ubN.n3
   exact loc_deg (Finset.univ.filter (fun j:I=>3<=(D z).k j))
  rw[cnt,loc_deg,high _ hz,uk0]
  omega
 have tight70 (z:K) (hz:z∈S) (hi:0<=2097152-(loc A).natDegree):
   ((D z).gj 2).natDegree+2097152<=min ((676306-(2097152-(loc A).natDegree))/2) ((316745000-278*(2097152-(loc A).natDegree)+210*(loc B).natDegree)/1000)+(loc B).natDegree+(loc A).natDegree/\
   ((D z).gj 0).natDegree<=2097148+min ((676306-(2097152-(loc A).natDegree))/2) ((316745000-278*(2097152-(loc A).natDegree)+210*(loc B).natDegree)/1000)+(loc B).natDegree+(loc A).natDegree/\
   (b z).natDegree<=min ((676306-(2097152-(loc A).natDegree))/2) ((316745000-278*(2097152-(loc A).natDegree)+210*(loc B).natDegree)/1000)+(loc B).natDegree:=by
  have cnt:(loc B).natDegree=(D z).n3:=by
   rw[bt _ hz]
   unfold ubN.n3
   exact loc_deg (Finset.univ.filter (fun j:I=>3<=(D z).k j))
  have hd:=(D z).n_sum_eq_N
  unfold N at hd
  rw[cnt,loc_deg,high _ hz,uk0]
  rw[loc_deg,high _ hz,uk0] at hi
  have count_eq:2097152-((D z).n2+(D z).n3)=(D z).n0+(D z).n1:=by clear*-hd;omega
  rw[count_eq]
  have bnd:=cut z hz (Nat.zero_le _)
  have d:=degABC (D z)
  have db:(b z).natDegree<=cost (D z)+((D z).n0+(D z).n1):=by
   by_cases bn:b z=0
   ·simp[bn]
   have d1:=d.2.1
   rw[hb z hz,natDegree_mul (udS _) bn,loc_deg,high _ hz,uk0] at d1
   unfold wY at d1
   omega
  unfold wY at d
  clear*-d db bnd hd
  generalize min ((676306-((D z).n0+(D z).n1))/2) ((316745000-278*((D z).n0+(D z).n1)+210*(D z).n3)/1000)=M at bnd ⊢
  omega
 have rootHigh (z:K) (hz:z∈S):loc B∣loc A:=by
  rw[<-pow_one (loc B)]
  apply umV
  intro i hi
  rw[pow_one]
  apply loc_factor
  rw[bt z hz] at hi
  rw[high z hz]
  have h:3<=(D z).k i:=(Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,by omega⟩
 have full67 (z:K) (hz:z∈S):loc A^3*loc B^2∣
     (D z).gj 0+(D z).gj 2*(Yz z)^4+loc A*b z*(Yz z)^2:=by
  rw[<-hb z hz]
  apply uBhd A B (rootHigh z hz) (pack z hz).2.1
  apply umV
  intro j hj
  rw[bt z hz] at hj
  have k:3<=(D z).k j:=(Finset.mem_filter.mp hj).2
  apply uBhY _ _ k
  apply fit z hz
  rw[high z hz]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
 let f:ubr S q:=
  ⟨fun z=>(D z).gj 2,b,fun z=>(D z).gj 0,loc A,Y0,Y1,udS _,
   by rw[loc_deg];exact hd,ub,uAGD _,fun z _=>(D z).ucc,
   fun z hz=>(deg z hz).1,fun z hz=>(deg z hz).2.1,fun z hz=>(deg z hz).2.2.1,
   joint,fun z hz=>by rw[<-hb z hz];exact (pack z hz).2.1,
   support,fun z hz=>uCbW (D z).ucc (support z hz) (deg z hz).2.1 (joint z hz)
    ub (uAGD _) (D z).hPdeg (agree z hz).1 (agree z hz).2.1
    (fp z hz) (fn z hz),loc B,
   fun z hz=>uDIM (D z) A B (b z) (hb z hz) (high z hz) (bt z hz) (sh z hz),support53,cf60,rootHigh,full67,tight70⟩
 have strong (z:K) (hz:z∈S):f.H.natDegree<=(J z).natDegree+620332:=(agree z hz).1
 have md54 (z:K) (hz:z∈S):
   (Mi (D z) 0).natDegree+(2097152-f.H.natDegree)<=5613981/\
   (Mi (D z) 1).natDegree+(2097152-f.H.natDegree)<=3516831/\
   (Mi (D z) 2).natDegree+(2097152-f.H.natDegree)<=1419681:=by
  have hh:f.H.natDegree+(D z).n0+(D z).n1=2097152:=by
   change (loc A).natDegree+_+_=_
   rw[loc_deg,high z hz,uk0]
   have:=(D z).n_sum_eq_N
   unfold N at *
   omega
  have cc:=cap z hz
  have d0:=(D z).ulA 0
  have d1:=(D z).ulA 1
  have d2:=(D z).ulA 2
  unfold cost at cc
  norm_num[Mi,ujX,wY] at d0 d1 d2 cc ⊢
  omega
 have strongCore72 (x:K) (hx:x∈S) (big:94000+(denominator (f.a x)).natDegree <
   (f.a x).natDegree+(2097152-f.H.natDegree)) (z:K) (hz:z∈S):
   (Mi (D z) 0).natDegree+(2097152-f.H.natDegree)<=5584945/\
   (Mi (D z) 1).natDegree+(2097152-f.H.natDegree)<=3487795/\
   (Mi (D z) 2).natDegree+(2097152-f.H.natDegree)<=1390645:=by
  have hh:f.H.natDegree+(D z).n0+(D z).n1=2097152:=by
   change (loc A).natDegree+_+_=_
   rw[loc_deg,high z hz,uk0]
   have:=(D z).n_sum_eq_N
   unfold N at *
   omega
  have hhx:f.H.natDegree+(D x).n0+(D x).n1=2097152:=by
   change (loc A).natDegree+_+_=_
   rw[loc_deg,high x hx,uk0]
   have:=(D x).n_sum_eq_N
   unfold N at *
   omega
  have cc:=rel72 x hx (by
   change 94000+(denominator ((D x).gj 2)).natDegree < ((D x).gj 2).natDegree+(2097152-f.H.natDegree) at big
   have da:=(degABC (D x)).1
   clear*-big hhx da
   omega) z hz
  have d0:=(D z).ulA 0
  have d1:=(D z).ulA 1
  have d2:=(D z).ulA 2
  unfold cost at cc
  norm_num[Mi,ujX,wY] at d0 d1 d2 cc ⊢
  omega
 let r:f.Rich:=
  ⟨loc (Finset.univ \ A),?_,?_,fun z=>(D z).P,J,
  fun z _=>(D z).hPdeg,strong,
  fun z hz=>(agree z hz).2.1,fun z hz=>(agree z hz).2.2.1,fp,fn,
  fun z=>Mi (D z) 0,fun z=>Mi (D z) 1,fun z=>Mi (D z) 2,
  fun z hz=>(deg z hz).2.2.2.1,fun z hz=>(deg z hz).2.2.2.2.1,
  fun z hz=>(deg z hz).2.2.2.2.2,
  fun z _=>uif _,fun z _=>uif _,
  fun z _=>uif _,?_,?_,md54,strongCore72⟩
 ·exact ⟨f,r,rfl,rfl,fun _ _=>⟨rfl,rfl,rfl,rfl⟩,fun z hz=>⟨rfl,(hb z hz).symm,rfl⟩⟩
 ·rw[show Ndom=loc Finset.univ by unfold Ndom;rfl]
  change loc A*loc (Finset.univ \ A)=loc Finset.univ
  unfold loc
  rw[<-Finset.prod_union (Finset.disjoint_left.mpr fun i hi hu=>(Finset.mem_sdiff.mp hu).2 hi),Finset.union_sdiff_of_subset (Finset.subset_univ _)]
 ·rw[loc_deg,Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ,
    BinaryLargeGap.index_card]
  unfold N
  omega
 ·intro z hz
  change loc A^2∣Mi (D z) 1+(loc A*b z*Yz z).derivative
  rw[<-hb z hz]
  exact (pack z hz).2.2.1
 ·intro z hz
  change loc A^4∣Mi (D z) 0+Mi (D z) 1*Yz z^2+Mi (D z) 2*Yz z^4+
    (((D z).gj 2*Yz z^4+loc A*b z*Yz z^2+(D z).gj 0)*Yz z).derivative
  rw[<-hb z hz]
  exact (pack z hz).2.2.2
end
section
open ucb ucZ ucK ubw
open ukA (uep)
def urN:Prop:=
 udK.ueG S 84 f.a/\udK.ueG S 84 (fun z=>f.H*f.b z)/\
 ∃ r:f.Rich,∃κ:ℕ,∀z∈S,∃D:ubN,∃s:ubh D,
  uqd s/\cost D=κ/\f.a z=D.gj 2/\f.H*f.b z=D.gj 1/\f.c z=D.gj 0/\
   r.M1 z=Mi D 1/\r.l.natDegree=D.n0+D.n1/\f.roots52.natDegree=D.n3/\
   r.M0 z=Mi D 0/\r.M2 z=Mi D 2/\r.P z=D.P
theorem urN.restrict {f:ubr S q} (h:f.urN) {U:Finset K} (sub:U⊆S):
  (f.restrict sub).urN:=by
 obtain ⟨pa,pb,r,κ,h⟩:=h
 refine ⟨?_,?_,r.restrict sub,κ,fun z hz=>h z (sub hz)⟩
 ·intro n
  obtain ⟨p,d,e⟩:=pa n
  exact ⟨p,d,fun z hz=>e z (sub hz)⟩
 ·intro n
  obtain ⟨p,d,e⟩:=pb n
  exact ⟨p,d,fun z hz=>e z (sub hz)⟩
private theorem uCSE {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (n:NativeAt f z P Az):
  n.D.gj 2=((f.F.coeff 1).coeff 4).map (evalRingHom z):=by
 have even:n.D.f1.coeff 4=n.D.gj 2:=by simpa only [Fin.val_two] using n.D.ukh 2
 have eq:n.D.f1=(ubu f.F z).coeff 1:=by
  rw[<-n.contact]
  unfold ubY.ubN.f1
  rfl
 rw[<-even,eq]
 simp only[ubu,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
private theorem uCXP {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (n:NativeAt f z P Az):
  n.D.gj 1=((f.F.coeff 1).coeff 2).map (evalRingHom z):=by
 have even:n.D.f1.coeff 2=n.D.gj 1:=by simpa only [Fin.val_one] using n.D.ukh 1
 have eq:n.D.f1=(ubu f.F z).coeff 1:=by
  rw[<-n.contact]
  unfold ubY.ubN.f1
  rfl
 rw[<-even,eq]
 simp only[ubu,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
private theorem zyQ {D:ubN} (bad:¬ujH D):
    924707*cost D+2460846*D.n0+1230349*D.n1<=295336000000+1146553*D.n3:=by
 have gross:1000000*((D.W_F:ℤ)-5242874)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-
     1146553*(D.n3:ℤ)-75293*((denominator (D.gj 2)).natDegree:ℤ)<295336000000:=by
  by_contra paid
  apply bad
  unfold ujH
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (ucu.nativeExceptional D)
  omega
 have degree:=Twin.unP _ D.ucc
 have leading:=(degABC D).1
 have lo:=D.hWF_lo
 unfold cost at leading ⊢
 unfold wY at lo leading ⊢
 omega
theorem uCZW {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
  (hq:q=1\/q=2) (height:mixed q g.F<=42*q) (hs:S.Nonempty)
  (route:ubN->Prop)
  (native: ∀z∈S,∃ d:NativeAt g z (P z) (Az z),∃ s:ubh d.D,
   uqd s/\route d.D):
  ∃ f:ubr S q,f.Hard/\f.Wider/\f.urN/\∃ r:f.Rich,∀z∈S,∃d:NativeAt g z (P z) (Az z),
   route d.D/\f.a z=d.D.gj 2/\f.H*f.b z=d.D.gj 1/\f.c z=d.D.gj 0/\
   r.M0 z=Mi d.D 0/\r.M1 z=Mi d.D 1/\r.M2 z=Mi d.D 2/\r.P z=d.D.P/\
   f.H=loc (ugY d.D):=by
 classical
 obtain ⟨z,hz⟩:=hs
 choose w s giv keep using native
 have cap (x:K) (h:x∈S):
   cost (w x h).D+((w x h).D.n0+(w x h).D.n1)<=371107:=by
  have e:=(giv x h).bound
  have d:=e.1
  have n:=e.2.1
  unfold cost wY
  omega
 have stronger (x:K) (h:x∈S):
   (100*cost (w x h).D+200*((w x h).D.n0+(w x h).D.n1)<=39061900/\250*cost (w x h).D+493*((w x h).D.n0+(w x h).D.n1)<=97064200)/\
    (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)<=1115650+(denominator ((w x h).D.gj 2)).natDegree/\
     (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)<=1048577+(denominator ((w x h).D.gj 2)).natDegree\/
       16*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)<=3436485+7*(denominator ((w x h).D.gj 2)).natDegree))/\
    1000*cost (w x h).D+1278*(2*(w x h).D.n0+(w x h).D.n1)<=316745000+1210*(w x h).D.n3/\
    cost (w x h).D+((w x h).D.n0+(w x h).D.n1)<=106850+(denominator ((w x h).D.gj 2)).natDegree/\
    u9c (w x h).D:=by
  have bound:=(giv x h).uu3
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,sg,_⟩:=giv x h
  have sh:=sg.short41b
  simp only[ucl.terminalCoordinates] at sh
  have short:1000*(((w x h).D.W_F:ℤ)-5242874)+1278*(2*((w x h).D.n0:ℤ)+(w x h).D.n1)<=316745000+1210*((w x h).D.n3:ℤ):=by
   exact_mod_cast sh
  have lo:=(w x h).D.hWF_lo
  have d:=Twin.unP _ (w x h).D.ucc
  have a:=(degABC (w x h).D).1
  refine ⟨?_,?_,?_,?_,Or.inl ?_⟩<;>unfold cost at a ⊢<;>norm_num[wY] at lo a ⊢<;>omega
 have small (x:K) (h:x∈S):(w x h).D.n0+(w x h).D.n1<=105441:=by have:=(giv x h).bound.2.1;omega
 have big:=fun x h=>(giv x h).bound.2.2.2
 have mid:=fun x h=>(giv x h).nonzero
 let d:=w z hz
 let D:=fun x=>if h:x∈S then (w x h).D else d.D
 have ed (x:K) (h:x∈S):D x=(w x h).D:=dite_eq_left h
 have same (x:K) (h:x∈S):(D x).k=d.D.k:=by rw[ed _ h,(w x h).orders,d.orders]
 let A:=ugY d.D
 have hd:1991711<= A.card:=by
  have m:d.D.n0+d.D.n1<=105441:=small z hz
  have:=d.D.n_sum_eq_N
  unfold A
  rw[uk0]
  unfold N at *
  omega
 have high (x:K) (h:x∈S):A=ugY (D x):=by
  unfold A ugY
  rw[same _ h]
 let Y0:=Lagrange.interpolate A BinaryIRSProfile.domain u₀
 let Y1:=Lagrange.interpolate A BinaryIRSProfile.domain u₁
 have fit (x:K) (h:x∈S) (i:I) (hi:i∈A):
   (Y0+C (x^q)*Y1).eval (BinaryIRSProfile.domain i)=(D x).y i:=by
  have e0:Y0.eval (BinaryIRSProfile.domain i)=u₀ i:=
   Lagrange.eval_interpolate_at_node u₀ BinaryIRSProfile.domain.injective.injOn hi
  have e1:Y1.eval (BinaryIRSProfile.domain i)=u₁ i:=
   Lagrange.eval_interpolate_at_node u₁ BinaryIRSProfile.domain.injective.injOn hi
  rw[eval_add,eval_mul,eval_C,e0,e1,ed _ h,(w x h).received]
 have bd (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)<=371107:=by
  rw[ed _ h];exact cap x h
 let B:=Finset.univ.filter (fun j:I=>3<=d.D.k j)
 have bt (x:K) (h:x∈S):B=Finset.univ.filter (fun j:I=>3<=(D x).k j):=by rw[same x h]
 have sh (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)<=(min 325600 (316745+21*(D x).n3/100))+(D x).n3:=by
  rw[ed x h]
  have bnd:=(giv x h).bound
  have v:=bnd.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,short,_,_,_,guard,_⟩:=giv x h
  have le:=guard.short41b
  simp only[ucl.terminalCoordinates] at le
  have pr:1000*(((w x h).D.W_F:ℤ)-5242874)+1278*(2*((w x h).D.n0:ℤ)+(w x h).D.n1)<=316745000+1210*((w x h).D.n3:ℤ):=by exact_mod_cast le
  unfold cost wY
  clear*-pr v bnd short
  omega
 have cut (x:K) (h:x∈S):0<=(D x).n0+(D x).n1->cost (D x)+((D x).n0+(D x).n1)<=min ((676306-((D x).n0+(D x).n1))/2) ((316745000-278*((D x).n0+(D x).n1)+210*(D x).n3)/1000)+(D x).n3:=by
  rw[ed x h]
  have bnd:=(giv x h).bound
  have v:=bnd.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,short,_,_,_,guard,_⟩:=giv x h
  have le:=guard.short41b
  simp only[ucl.terminalCoordinates] at le
  have pr:1000*(((w x h).D.W_F:ℤ)-5242874)+1278*(2*((w x h).D.n0:ℤ)+(w x h).D.n1)<=316745000+1210*((w x h).D.n3:ℤ):=by exact_mod_cast le
  unfold cost wY
  intro _
  clear*-pr short v bnd
  omega
 have rel72:∀x∈S,94000+(denominator ((D x).gj 2)).natDegree <
    cost (D x)+((D x).n0+(D x).n1)-> ∀z∈S,cost (D z)+((D z).n0+(D z).n1)<=342071:=by
  intro x hx big72 y hy
  rw[ed x hx] at big72
  have b72:=(giv x hx).uu3
  have common73:cost (D y)+((D y).n0+(D y).n1)=
      cost (w x hx).D+((w x hx).D.n0+(w x hx).D.n1):=by
   rw[ed y hy]
   unfold cost ubN.n0 ubN.n1
   rw[(w y hy).weight,(w x hx).weight,(w y hy).orders,(w x hx).orders]
  rw[common73]
  have lo:=(w x hx).D.hWF_lo
  clear*-b72 big72 lo
  unfold cost wY at big72 ⊢
  unfold wY at lo
  omega
 obtain ⟨f,r,hA,hB,Mc,rp⟩:=uA8g S q D A Y0 Y1 hd high fit bd B bt sh cut rel72
 have wide:f.Wider:=by
  intro x h
  rw[(rp x h).1,ed _ h]
  have:=big x h
  omega
 have pa:udK.ueG S 84 f.a:=by
  intro k
  refine ⟨((g.F.coeff 1).coeff 4).coeff k,?_,?_⟩
  ·by_cases zero:((g.F.coeff 1).coeff 4).coeff k=0
   ·rw[zero,natDegree_zero];omega
   have u:=(ujW q (42*q) g.F).mp height 1 4 k zero
   omega
  ·intro x h
   rw[(rp x h).1,ed _ h,uCSE (w x h),Polynomial.coeff_map]
   rfl
 have pb:udK.ueG S 84 (fun z=>f.H*f.b z):=by
  intro k
  refine ⟨((g.F.coeff 1).coeff 2).coeff k,?_,?_⟩
  ·by_cases zero:((g.F.coeff 1).coeff 2).coeff k=0
   ·rw[zero,natDegree_zero];omega
   have u:=(ujW q (42*q) g.F).mp height 1 2 k zero
   omega
  ·intro x h
   dsimp only
   rw[(rp x h).2.1,ed _ h,uCXP (w x h),Polynomial.coeff_map]
   rfl
 refine ⟨f,⟨fun x h=>le_trans (by decide:179091<=179091) (wide x h),?_,r,?_⟩,wide,⟨pa,pb,r,cost d.D,?_⟩,r,?_⟩
 ·intro T sub many B all x h
  rw[pa.interpolate sub (by omega) x h]
  exact Finset.dvd_sum fun y hy=>dvd_mul_of_dvd_right (all y hy) _
 ·intro x h
  have a:=rp x h
  have b:=Mc x h
  have l:=high x h
  rw[ed _ h] at a b l
  obtain ⟨cSpan,cFund,cShort,cGap,cSim⟩:=stronger x h
  have cRoot:f.roots52.natDegree=(w x h).D.n3:=by
   rw[hB,bt x h,ed x h]
   unfold ubN.n3
   exact loc_deg _
  have extra:=zyQ (by
   obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,bad,_⟩:=giv x h
   exact bad)
  refine ⟨?_,(w x h).D,s x h,a.1,a.2.1,a.2.2,by rw[hA,l],⟨cap x h,cSpan,cFund,cShort,cGap,cSim,cRoot,extra⟩,small x h,b.1,b.2.1,b.2.2.1,
   ucg.u7M (w x h) (fun i=>BinaryOrderCap.uv1
    (by decide) _ _ g.fc g.F g.eq g.irreducible g.slope g.degree (g.ord i)),?_⟩
  ·intro n
   exact mid x h (by rw[<-a.2.1,n,mul_zero])
  intro y hy
  rw[(rp y hy).2.2,ed y hy]
  have samecost:cost (w y hy).D=cost (w x h).D:=by
   unfold cost
   rw[(w y hy).weight,(w x h).weight]
  rw[<-samecost]
  exact (degABC (w y hy).D).2.2
 ·intro x h
  have a:=rp x h
  have b:=Mc x h
  have l:=high x h
  rw[ed _ h] at a b l
  refine ⟨(w x h).D,s x h,giv x h,by unfold cost;rw[(w x h).weight,d.weight],a.1,a.2.1,a.2.2,b.2.1,?_,?_,b.1,b.2.2⟩
  ·have e:=congrArg natDegree r.hl
   have ln:r.l≠0:=by intro hl;exact ndomN (by rw[<-r.hl,hl,mul_zero])
   rw[natDegree_mul f.hn ln,udu,hA,loc_deg,l,uk0] at e
   have s:=(w x h).D.n_sum_eq_N
   unfold N at s
   omega
  rw[hB,bt x h,ed x h]
  unfold ubN.n3
  exact loc_deg (Finset.univ.filter (fun j:I=>3<=(w x h).D.k j))
 ·intro x h
  have a:=rp x h
  have b:=Mc x h
  have l:=high x h
  rw[ed _ h] at a b l
  exact ⟨w x h,keep x h,a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2.1,b.2.2.2,by rw[hA,l]⟩
end
section
open ucb ucZ ucK ubw
open ukA (uep)
def utM:Prop:=
 udK.ueG S 84 f.a/\udK.ueG S 84 (fun z=>f.H*f.b z)/\
 ∃ r:f.Rich,∃ wt:ℕ,∃ orders:I->ℕ,∀z∈S,∃D:ubN,∃s:ubh D,
  ui1 s/\D.W_F=wt/\D.k=orders/\f.a z=D.gj 2/\f.H*f.b z=D.gj 1/\f.c z=D.gj 0/\
   r.M1 z=Mi D 1/\r.l.natDegree=D.n0+D.n1/\
   r.M0 z=Mi D 0/\r.M2 z=Mi D 2/\r.P z=D.P/\f.H=loc (ugY D)
theorem utM.restrict {f:ubr S q} (h:f.utM) {U:Finset K} (sub:U⊆S):
  (f.restrict sub).utM:=by
 obtain ⟨pa,pb,r,wt,orders,h⟩:=h
 refine ⟨?_,?_,r.restrict sub,wt,orders,fun z hz=>h z (sub hz)⟩
 ·intro n
  obtain ⟨p,d,e⟩:=pa n
  exact ⟨p,d,fun z hz=>e z (sub hz)⟩
 ·intro n
  obtain ⟨p,d,e⟩:=pb n
  exact ⟨p,d,fun z hz=>e z (sub hz)⟩
private theorem uCSD {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (n:NativeAt f z P Az):
  n.D.gj 2=((f.F.coeff 1).coeff 4).map (evalRingHom z):=by
 have even:n.D.f1.coeff 4=n.D.gj 2:=by simpa only [Fin.val_two] using n.D.ukh 2
 have eq:n.D.f1=(ubu f.F z).coeff 1:=by
  rw[<-n.contact]
  unfold ubY.ubN.f1
  rfl
 rw[<-even,eq]
 simp only[ubu,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
private theorem uCXO {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (n:NativeAt f z P Az):
  n.D.gj 1=((f.F.coeff 1).coeff 2).map (evalRingHom z):=by
 have even:n.D.f1.coeff 2=n.D.gj 1:=by simpa only [Fin.val_one] using n.D.ukh 1
 have eq:n.D.f1=(ubu f.F z).coeff 1:=by
  rw[<-n.contact]
  unfold ubY.ubN.f1
  rfl
 rw[<-even,eq]
 simp only[ubu,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
private theorem uCc1 {D:ubN} {s:ubh D} (h:ui1 s):u9c D:=by
 obtain ⟨f,flat,bad,_⟩:=h
 apply f.uCc0 flat
 have bonus: ¬ 294648*1000000<=1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+
   1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ):=by
  intro paid
  apply bad
  unfold ujH
  iterate 9 right
  left
  right
  left
  clear*-paid
  omega
 have lo:=D.hWF_lo
 clear*-lo bonus
 unfold cost
 unfold wY at lo ⊢
 omega
theorem uCZV {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
  (hq:q=1\/q=2) (height:mixed q g.F<=42*q) (hs:S.Nonempty)
  (route:ubN->Prop)
  (native: ∀z∈S,∃ d:NativeAt g z (P z) (Az z),∃ s:ubh d.D,
   ui1 s/\route d.D):
  ∃ f:ubr S q,f.Hard/\f.Wider/\f.utM/\∃ r:f.Rich,∀z∈S,∃d:NativeAt g z (P z) (Az z),
   route d.D/\f.a z=d.D.gj 2/\f.H*f.b z=d.D.gj 1/\f.c z=d.D.gj 0/\
   r.M0 z=Mi d.D 0/\r.M1 z=Mi d.D 1/\r.M2 z=Mi d.D 2/\r.P z=d.D.P/\
   f.H=loc (ugY d.D):=by
 classical
 obtain ⟨z,hz⟩:=hs
 choose w s giv keep using native
 have cap (x:K) (h:x∈S):
   cost (w x h).D+((w x h).D.n0+(w x h).D.n1)<=371107:=by
  have e:=(giv x h).bound
  have d:=e.1
  have n:=e.2.1
  unfold cost wY
  omega
 have stronger (x:K) (h:x∈S):
   (100*cost (w x h).D+200*((w x h).D.n0+(w x h).D.n1)<=39061900/\250*cost (w x h).D+493*((w x h).D.n0+(w x h).D.n1)<=97064200)/\
    (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)<=1115650+(denominator ((w x h).D.gj 2)).natDegree/\
     (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)<=1048577+(denominator ((w x h).D.gj 2)).natDegree\/
       16*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)<=3436485+7*(denominator ((w x h).D.gj 2)).natDegree))/\
    1000*cost (w x h).D+1278*(2*(w x h).D.n0+(w x h).D.n1)<=316745000+1210*(w x h).D.n3/\
    cost (w x h).D+((w x h).D.n0+(w x h).D.n1)<=106850+(denominator ((w x h).D.gj 2)).natDegree/\
    u9c (w x h).D:=by
  have two:=(giv x h).zZU
  have b:=(giv x h).uu3
  have gap:=two.2.2.2.2.2.2.2.2.2.2
  have strong:=uCc1 (giv x h)
  obtain ⟨_,_,_,_,_,_,tail⟩:=giv x h
  exact ⟨b.1,⟨b.2.1,Or.inr b.2.2⟩,tail.1,by clear*-gap;omega,strong⟩
 have small:=fun x h=>(giv x h).bound.2.1
 have big:=fun x h=>(giv x h).bound.2.2.2
 have mid:=fun x h=>(giv x h).nonzero
 let d:=w z hz
 let D:=fun x=>if h:x∈S then (w x h).D else d.D
 have ed (x:K) (h:x∈S):D x=(w x h).D:=dite_eq_left h
 have same (x:K) (h:x∈S):(D x).k=d.D.k:=by rw[ed _ h,(w x h).orders,d.orders]
 let A:=ugY d.D
 have hd:1991711<= A.card:=by
  have m:d.D.n0+d.D.n1<=105441:=small z hz
  have:=d.D.n_sum_eq_N
  unfold A
  rw[uk0]
  unfold N at *
  omega
 have high (x:K) (h:x∈S):A=ugY (D x):=by
  unfold A ugY
  rw[same _ h]
 let Y0:=Lagrange.interpolate A BinaryIRSProfile.domain u₀
 let Y1:=Lagrange.interpolate A BinaryIRSProfile.domain u₁
 have fit (x:K) (h:x∈S) (i:I) (hi:i∈A):
   (Y0+C (x^q)*Y1).eval (BinaryIRSProfile.domain i)=(D x).y i:=by
  have e0:Y0.eval (BinaryIRSProfile.domain i)=u₀ i:=
   Lagrange.eval_interpolate_at_node u₀ BinaryIRSProfile.domain.injective.injOn hi
  have e1:Y1.eval (BinaryIRSProfile.domain i)=u₁ i:=
   Lagrange.eval_interpolate_at_node u₁ BinaryIRSProfile.domain.injective.injOn hi
  rw[eval_add,eval_mul,eval_C,e0,e1,ed _ h,(w x h).received]
 have bd (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)<=371107:=by
  rw[ed _ h];exact cap x h
 let B:=Finset.univ.filter (fun j:I=>3<=d.D.k j)
 have bt (x:K) (h:x∈S):B=Finset.univ.filter (fun j:I=>3<=(D x).k j):=by rw[same x h]
 have sh (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)<=(min 325600 (316745+21*(D x).n3/100))+(D x).n3:=by
  rw[ed x h]
  have broad:=(giv x h).zZU
  have lim:=broad.2.2.2.2.1
  have v:=broad.2.2.1
  obtain ⟨fr72,_,_,_,short,_,cheap,_⟩:=giv x h
  have wr:=cheap
  clear*-v lim wr
  omega
 have cut (x:K) (h:x∈S):0<=(D x).n0+(D x).n1->cost (D x)+((D x).n0+(D x).n1)<=min ((676306-((D x).n0+(D x).n1))/2) ((316745000-278*((D x).n0+(D x).n1)+210*(D x).n3)/1000)+(D x).n3:=by
  rw[ed x h]
  have broad:=(giv x h).zZU
  have lim:=broad.2.2.2.2.1
  have v:=broad.2.2.1
  obtain ⟨_,_,_,_,short,_,cheap,_⟩:=giv x h
  have wr:=cheap
  intro _
  clear*-v short broad wr
  omega
 have rel72:∀x∈S,94000+(denominator ((D x).gj 2)).natDegree <
    cost (D x)+((D x).n0+(D x).n1)-> ∀z∈S,cost (D z)+((D z).n0+(D z).n1)<=342071:=by
  intro x hx big72 y hy
  rw[ed x hx] at big72
  have b72:=(giv x hx).zZU
  have common73:cost (D y)+((D y).n0+(D y).n1)=
      cost (w x hx).D+((w x hx).D.n0+(w x hx).D.n1):=by
   rw[ed y hy]
   unfold cost ubN.n0 ubN.n1
   rw[(w y hy).weight,(w x hx).weight,(w y hy).orders,(w x hx).orders]
  rw[common73]
  clear*-b72 big72
  omega
 obtain ⟨f,r,hA,hB,Mc,rp⟩:=uA8g S q D A Y0 Y1 hd high fit bd B bt sh cut rel72
 have wide:f.Wider:=by
  intro x h
  rw[(rp x h).1,ed _ h]
  exact le_trans (by decide) (big x h)
 have pa:udK.ueG S 84 f.a:=by
  intro k
  refine ⟨((g.F.coeff 1).coeff 4).coeff k,?_,?_⟩
  ·by_cases zero:((g.F.coeff 1).coeff 4).coeff k=0
   ·rw[zero,natDegree_zero];omega
   have u:=(ujW q (42*q) g.F).mp height 1 4 k zero
   omega
  ·intro x h
   rw[(rp x h).1,ed _ h,uCSD (w x h),Polynomial.coeff_map]
   rfl
 have pb:udK.ueG S 84 (fun z=>f.H*f.b z):=by
  intro k
  refine ⟨((g.F.coeff 1).coeff 2).coeff k,?_,?_⟩
  ·by_cases zero:((g.F.coeff 1).coeff 2).coeff k=0
   ·rw[zero,natDegree_zero];omega
   have u:=(ujW q (42*q) g.F).mp height 1 2 k zero
   omega
  ·intro x h
   dsimp only
   rw[(rp x h).2.1,ed _ h,uCXO (w x h),Polynomial.coeff_map]
   rfl
 refine ⟨f,⟨fun x h=>le_trans (by decide:179091<=179091) (wide x h),?_,r,?_⟩,wide,⟨pa,pb,r,g.WF,g.k,?_⟩,r,?_⟩
 ·intro T sub many B all x h
  rw[pa.interpolate sub (by omega) x h]
  exact Finset.dvd_sum fun y hy=>dvd_mul_of_dvd_right (all y hy) _
 ·intro x h
  have a:=rp x h
  have b:=Mc x h
  have l:=high x h
  rw[ed _ h] at a b l
  obtain ⟨cSpan,cFund,cShort,cGap,cSim⟩:=stronger x h
  have cRoot:f.roots52.natDegree=(w x h).D.n3:=by
   rw[hB,bt x h,ed x h]
   unfold ubN.n3
   exact loc_deg _
  have extra:=zyQ (by
   obtain ⟨_,_,bad,_⟩:=giv x h
   exact bad)
  refine ⟨?_,(w x h).D,s x h,a.1,a.2.1,a.2.2,by rw[hA,l],⟨cap x h,cSpan,cFund,cShort,cGap,cSim,cRoot,extra⟩,small x h,b.1,b.2.1,b.2.2.1,
   ucg.u7M (w x h) (fun i=>BinaryOrderCap.uv1
    (by decide) _ _ g.fc g.F g.eq g.irreducible g.slope g.degree (g.ord i)),?_⟩
  ·intro n
   exact mid x h (by rw[<-a.2.1,n,mul_zero])
  intro y hy
  rw[(rp y hy).2.2,ed y hy]
  have samecost:cost (w y hy).D=cost (w x h).D:=by
   unfold cost
   rw[(w y hy).weight,(w x h).weight]
  rw[<-samecost]
  exact (degABC (w y hy).D).2.2
 ·intro x h
  have a:=rp x h
  have b:=Mc x h
  have l:=high x h
  rw[ed _ h] at a b l
  refine ⟨(w x h).D,s x h,giv x h,(w x h).weight,(w x h).orders,a.1,a.2.1,a.2.2,b.2.1,?_,b.1,b.2.2.1,b.2.2.2,by rw[hA,l]⟩
  have e:=congrArg natDegree r.hl
  have ln:r.l≠0:=by intro hl;exact ndomN (by rw[<-r.hl,hl,mul_zero])
  rw[natDegree_mul f.hn ln,udu,hA,loc_deg,l,uk0] at e
  have s:=(w x h).D.n_sum_eq_N
  unfold N at s
  omega
 ·intro x h
  have a:=rp x h
  have b:=Mc x h
  have l:=high x h
  rw[ed _ h] at a b l
  exact ⟨w x h,keep x h,a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2.1,b.2.2.2,by rw[hA,l]⟩
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthGHard47
end
section
section UnitGroupOfFourthSquareR47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 1550000
local notation "L₀" =>AlgebraicClosure K
local notation "ι₀" =>algebraMap K L₀
namespace ubr
variable {S:Finset K} {q:ℕ} {f:ubr S q}
theorem Hard.uBUs (hard:f.Hard) (wide:f.Wider) (hs:S.Nonempty)
  (stable:∃den:ℕ,∀z∈S,(denominator (f.a z)).natDegree=den):
  (∃k den:ℕ,∃p:f.Bands k den 0,
   k<=371107/\179091<=den/\(4*k+p.r.l.natDegree<=1048577+den\/16*k+p.r.l.natDegree<=3436485+7*den)/\
    4*k+p.r.l.natDegree<=1115650+den/\k+p.r.l.natDegree<=390619)/\∀ z∈S,f.b z≠0:=by
 obtain ⟨den,st⟩:=stable
 obtain ⟨_,_,r,w⟩:=hard
 let k:=min (min 371107 ((1115650+den-r.l.natDegree)/4))
    (min (max ((1048577+den-r.l.natDegree)/4) ((3436485+7*den-r.l.natDegree)/16)) (390619-r.l.natDegree))
 have ln:r.l≠0:=right_ne_zero_of_mul (show f.H*r.l≠0 by rw[r.hl];exact ndomN)
 have hn:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn ln,udu] at hn
 have wd:179091<=den:=by
  obtain ⟨z,hz⟩:=hs
  rw[<-st z hz]
  exact wide z hz
 have costs (z:K) (hz:z∈S):(f.a z).natDegree+r.l.natDegree<=k/\
   (f.b z).natDegree<=k/\(f.c z).natDegree+r.l.natDegree<=4194300+k:=by
  obtain ⟨D,s,ha,hb,hc,hh,cap,_⟩:=(w z hz).2
  have v:=st z hz
  rw[ha] at v
  have hl:=congrArg natDegree hh
  rw[loc_deg,uk0] at hl
  have:=D.n_sum_eq_N
  norm_num[N] at this
  have bound:cost D+(D.n0+D.n1)<=k:=by unfold k;omega
  obtain ⟨a,b,c⟩:=degABC D
  rw[<-ha] at a
  rw[<-hb,natDegree_mul f.hn (w z hz).1] at b
  rw[<-hc] at c
  norm_num[wY] at b c
  omega
 refine ⟨⟨k,den,⟨r,fun z hz=>(costs z hz).1,fun z hz=>(costs z hz).2.1,
   fun z hz=>(costs z hz).2.2,fun z hz=>le_of_eq (st z hz).symm,
   fun z _=>Nat.zero_le _,fun _=>r.ld⟩,?_⟩,fun z h=>(w z h).1⟩
 change _/\_/\(4*k+r.l.natDegree<=1048577+den\/16*k+r.l.natDegree<=3436485+7*den)/\
    4*k+r.l.natDegree<=1115650+den/\k+r.l.natDegree<=390619
 have:=r.ld
 unfold k
 omega
end ubr
end
section
set_option maxHeartbeats 960000
namespace ubr
open V47
variable {S:Finset K} {q:ℕ} (f:ubr S q)
theorem uCWR (hq:q=1\/q=2) (hs:100000001<= S.card) (dep:f.Dependent)
  (hard:f.Hard) (wide:f.Wider) (choice:f.urN\/f.utM)
  (stable49:∃den:ℕ,∀z∈S,(denominator (f.a z)).natDegree=den):
  ∃ U:Finset K,∃sub:U⊆S,100000000<= U.card/\(f.restrict sub).Hard/\
    (f.restrict sub).Wider/\((f.restrict sub).urN\/(f.restrict sub).utM)/\
    (f.restrict sub).Linear:=by
 rcases f.to_linear hq hs dep with aa|⟨U,sub,big,lin⟩
 ·obtain ⟨a⟩:=aa
  exfalso
  obtain ⟨⟨k,den,p,pick⟩,bn⟩:=hard.uBUs wide (Finset.card_pos.mp (by omega)) stable49
  exact a.impossible p hq (by omega) wide bn hard pick.2.2
 ·refine ⟨U,sub,big,hard.restrict sub,wide.restrict sub,?_,lin⟩
  exact choice.imp (fun g =>g.restrict sub) (fun ab =>ab.restrict sub)
end ubr
end
section
set_option maxHeartbeats 1550000
local notation "L₀" =>AlgebraicClosure K
local notation "ι₀" =>algebraMap K L₀
namespace ubr
variable {S:Finset K} {q:ℕ} {f:ubr S q}
theorem Linear.uBk5 (h:f.Linear) (hb:∀z∈S,f.b z≠0) (hn:S.Nonempty):
  f.Dependent:=by
 obtain ⟨U,V,R,rn,e⟩:=h
 refine ⟨U^2,V^2,R*U,R*V,?_,?_⟩
 ·obtain ⟨z,hz⟩:=hn
  by_cases u:U=0
  ·have v:V≠0:=by
    intro vz
    have b:=e z hz
    rw[u,vz,mul_zero,zero_add,mul_zero] at b
    exact (mul_ne_zero (hb z hz) rn) b.symm
   exact Or.inr (Or.inl (pow_ne_zero _ v))
  ·exact Or.inl (pow_ne_zero _ u)
 ·intro z hz
  rw[show U^2+C (z^q)^4*V^2=(U+C (z^q)^2*V)^2 by
     rw[add_pow_char _ _ 2,mul_pow,<-pow_mul],
    pow_two (U+C (z^q)^2*V),<-mul_assoc,e z hz]
  ring
variable (f)
theorem uBN5 (hard:f.Hard) (pa:udK.ueG S 84 f.a) (pb:udK.ueG S 84 (fun z=>f.H*f.b z)) (hq:q=1\/q=2) (hs:10000000000<= S.card)
  (flat:∀s:f.udK,(∀i,s.T i=0)->
   ∃U:Finset K,∃sub:U⊆S,100000000<= U.card/\(f.restrict sub).Dependent):
  ∃U:Finset K,∃sub:U⊆S,100000000<= U.card/\(f.restrict sub).Dependent:=by
 by_cases dep:f.Dependent
 ·exact ⟨S,Finset.Subset.rfl,by omega,dep⟩
 obtain ⟨s,root⟩:=f.span47 dep
 by_cases h:∀i,s.T i=0
 ·exact flat s h
 push Not at h
 obtain ⟨i,n⟩:=h
 obtain ⟨_,_,_,rows⟩:=hard
 obtain ⟨U,sub,sz,lin⟩:=s.uCTA root hq hs pa pb (fun z hz=>(rows z hz).1) i n
 exact ⟨U,sub,by omega,lin.uBk5 (fun z hz=>(rows z (sub hz)).1)
  (Finset.card_pos.mp (by omega))⟩
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "ext" =>extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
open uby (denominator)
noncomputable def uAg7 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):ℤ:=
   4*spatialDegree (ext A.terminalK)+4*(2*spatialDegree (ext (A.terminalD B))+
    spatialDegree (ext (A.terminalY B)))+spatialDegree (ext R)-
    5*spatialDegree (ext (planeMap (A.secondG B)))+
    4*(B.den.natDegree:ℤ)+10*((D.n0:ℤ)+(D.n1:ℤ))
structure zhd {D:ubN} (s:ubh D) where
 p:K[X]
 q:K[X]
 r:K[X]
 R:E
 T:E
 A:NativeAlphaData s p q R T
 B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q
 input:NativeInputs A r
 data:A.TerminalData B r
 variation:uAg7 A B<6*(D.n3:ℤ)+max (max (D.n3:ℤ) (uqW A B)) ((D.n3:ℤ)+uqW A B-spatialDegree (ext (A.terminalY B)))
 volume:2*spatialDegree R+3*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+
  2*(D.n0:ℤ)+2*(D.n1:ℤ)<=174500
 joint:4*(((D.gj 2).natDegree:ℤ)-(denominator (D.gj 2)).natDegree)+
   6*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+8*spatialDegree R+
   8*((D.n0:ℤ)+(D.n1:ℤ))+
   12*((D.W_F:ℤ)-5242874+D.n0+D.n1)<=4194303+8*(D.n3:ℤ)\/
   8*((D.W_F:ℤ)-5242874+D.n0+D.n1)+
   6*(((D.gj 2).natDegree:ℤ)-(denominator (D.gj 2)).natDegree)+
   6*((D.n0:ℤ)+(D.n1:ℤ))+6*spatialDegree R+
   8*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)<=3145727+6*(D.n3:ℤ)
theorem uAzd (unpaid:uqd s):Nonempty (zhd s):=by
 obtain ⟨p,q,r,R,T,A,B,input,On,gate,short39,tight42,bad,zero,_,fit,_⟩:=unpaid
 obtain ⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have var:=fit.variation
 have vol:=fit.volume
 have peak:=fit.close67
 have cu:=u5t (A:=A) (B:=B) (r:=r)
 have cy:=umx (A:=A) (B:=B) (r:=r)
 unfold uDegree yDegree at cu
 unfold yDegree at cy
 rw[<- cu,<- uqq (A:=A) (B:=B) (r:=r),<- cy] at var
 rw[<- cy] at vol peak
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 refine ⟨⟨p,q,r,R,T,A,B,input,data,?_,?_,?_⟩⟩
 ·have t:2*spatialDegree (udG p q r)+
    4*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ))+
    spatialDegree R-5*(524288+(B.den.natDegree:ℤ))+4*(B.den.natDegree:ℤ)+
    10*((D.n0:ℤ)+(D.n1:ℤ))<6*(D.n3:ℤ)+max (max (D.n3:ℤ) (uqW A B)) ((D.n3:ℤ)+uqW A B-((alphaY (C A.eta) B.num B.den).natDegree:ℤ)):=by
   apply (Int.cast_lt (R:=ℚ)).mp
   simp only[terminalCoordinates] at var
   push_cast at var ⊢
   rw[max_eq_right (show (0:ℚ)<=max (D.n3:ℚ) (uqW A B:ℚ) from (Nat.cast_nonneg _).trans (le_max_left _ _))] at var
   have hn3:(0:ℚ)<=(D.n3:ℚ):=Nat.cast_nonneg _
   linarith only[var,hn3]
  unfold uAg7
  rw[hy]
  linarith only[t,hg,hk,hy,hr,hd]
 ·apply (Int.cast_le (R:=ℚ)).mp
  simp only[terminalCoordinates] at vol
  push_cast at vol ⊢
  exact vol
 ·simp only[terminalCoordinates] at peak
  rcases peak with h|h
  ·left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h ⊢
   exact h
  ·right
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h ⊢
   exact h
end
section
noncomputable def zcQ (a b G e:K[X]):=
  e^4*(a*b).derivative*Ndom^2+G^4*(a*b*Ndom).derivative
noncomputable def zkt (a b G e t:K[X]):=zcQ a b G e^2*t^4
noncomputable def zwd (a b G e H t m:K[X]):=
  e^4*((C (Ndom.coeff 1))^2*a^4*G^8*H^4*m^4+
    (a*b).derivative*zcQ a b G e*Ndom^2*t^4)
noncomputable def j47 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):=
  A.layer.next*(A.terminalCross B)^2
theorem FFg (data:A.TerminalData B r):j47 A B≠0:=
 mul_ne_zero A.layer.next_ne (pow_ne_zero _ data.terminalCross_ne)
theorem uCPh (data:A.TerminalData B r):
  (j47 A B)^2=(planeMap B.den)^4*(planeMap q)^2+
   (planeMap (A.secondG B))^4*(rationalOdd (udN D))^2:=by
 have qeq:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 conv_rhs =>
  lhs
  rhs
  arg 1
  rw[qeq]
 have oe:rationalOdd (udN D)=A.layer.next*(planeMap A.layer.den)^2:=A.layer.odd_eq
 rw[j47,data.cross_eq,oe,add_pow_char _ _ 2]
 rw[mul_pow A.layer.next,add_pow_char _ _ 2]
 ring
theorem uCPg (data:A.TerminalData B r) (input:NativeInputs A r):
  planeMap (zcQ (D.gj 2) (D.gj 1) (A.secondG B) B.den)=
   (planeMap Ndom)^2*(j47 A B)^2:=by
 have n:planeMap Ndom≠0:=plane_ne (by intro h;have d:=ucP.udu;rw[h,natDegree_zero] at d;omega)
 have h:(rationalOdd (udN D))^2 =
   planeMap ((D.gj 2*D.gj 1)*Ndom).derivative/(planeMap Ndom)^2:=by
  change rationalDerivative (planeMap (D.gj 2*D.gj 1)/planeMap Ndom)=_
  rw[uv7 _ _ n,ufU,
   ufU,derivative_mul (g:=Ndom)]
  simp only[map_add,map_mul (planeMap)]
 rw[uCPh data,h,zcQ,<-input.q2]
 simp only[map_add,map_mul,map_pow]
 field_simp
<;>ring
theorem uCRj (data:A.TerminalData B r):
  A.terminalK^2=planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*
   (planeMap (A.secondG B))^4*data.direction^4+planeMap q*j47 A B*data.direction^2:=by
 have qeq:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 have gam:planeMap (C (Ndom.coeff 1))=planeMap (C A.gamma)^4:=by
  rw[<-map_pow,<-C_pow,A.gamma_eq]
 conv_rhs =>
  rhs
  lhs
  lhs
  rw[qeq]
 rw[data.K_eq,add_pow_char _ _ 2,gam,j47]
 ring
theorem uBEx (data:A.TerminalData B r):
  rho data=ext (planeMap B.den*A.terminalK/(j47 A B*data.direction)):=by
 have fact:A.terminalD B ^2*A.terminalY B=j47 A B:=by
  rw[j47,NativeAlphaData.terminalD,NativeAlphaData.terminalY,mul_pow,
    mul_right_comm,<-B.factor]
 have e:planeMap B.den*(A.terminalD B*A.terminalV B)^4/
    (A.terminalV B*data.S*A.terminalY B)=planeMap B.den*A.terminalK/(j47 A B*data.direction):=by
  rw[<-fact,NativeAlphaData.terminalV,NativeAlphaData.TerminalData.S,data.det]
  field_simp[data.den_ne,data.root_ne,data.direction_ne,A.ulL B]
 rw[<-e]
 simp only[rho,map_mul,map_pow,map_div₀]
end
section
private theorem jbb (e G P m M H l t a b d k j q F:E)
  (jn:j≠0) (dn:d≠0)
  (hl:H*l=M) (pm:P*m=t*l*d)
  (kd:k^2=b*a^2*G^4*d^4+q*j*d^2)
  (fd:F=P^4*(M^2*j^2)):
  (e*P)^4*(b^2*a^4*(G*P)^8*H^4*m^4+q^2*F*M^2*t^4)=
   (e*k/(j*d))^4*(F^2*t^4):=by
 have k4:k^4=b^2*a^4*G^8*d^8+q^2*j^2*d^4:=by
  rw[show k^4=(k^2)^2 by ring,kd,add_pow_char _ _ 2];ring
 have pm4:=congrArg (fun x:E =>x^4) pm
 rw[fd,<-hl,div_pow,mul_pow e k,k4]
 field_simp[jn,dn]
 linear_combination e^4*P^8*H^4*b^2*a^4*G^8*pm4
theorem uBk2 (a b G e P:K[X]):
  zcQ a b (G*P) (e*P)=P^4*zcQ a b G e:=by
 unfold zcQ
 ring
theorem uDA0 (data:A.TerminalData B r) (input:NativeInputs A r)
  {G e H l t m P:K[X]} (pn:P≠0)
  (g:G=A.secondG B*P) (e0:e=B.den*P)
  (hl:H*l=Ndom) (tn:t≠0)
  (pm:planeMap (P*m)=planeMap (t*l)*data.direction):
  zkt (D.gj 2) (D.gj 1) G e t≠0/\
   ext (planeMap (zwd (D.gj 2) (D.gj 1) G e H t m))=
    (rho data)^4*ext (planeMap (zkt (D.gj 2) (D.gj 1) G e t)):=by
 have dn:Ndom≠0:=by
  intro h
  have d:=ucP.udu
  rw[h,natDegree_zero] at d
  omega
 have jn:=FFg data
 have h:planeMap H*planeMap l=planeMap Ndom:=by rw[<-map_mul,hl]
 have fd:planeMap (zcQ (D.gj 2) (D.gj 1) G e)=
   planeMap P^4*(planeMap Ndom^2*j47 A B^2):=by
  rw[g,e0,uBk2,map_mul,map_pow,uCPg data input]
 constructor
 ·have an:planeMap (zcQ (D.gj 2) (D.gj 1) G e)≠0:=by
   rw[fd]
   exact mul_ne_zero (pow_ne_zero _ (plane_ne pn))
    (mul_ne_zero (pow_ne_zero _ (plane_ne dn)) (pow_ne_zero _ jn))
  have nt:zcQ (D.gj 2) (D.gj 1) G e≠0:=by intro n;exact an (by rw[n,map_zero])
  exact mul_ne_zero (pow_ne_zero 2 nt) (pow_ne_zero 4 tn)
 ·rw[uBEx,<-map_pow,<-map_mul]
  apply congrArg ext
  rw[map_mul,map_mul] at pm
  have u:=jbb (planeMap B.den) _ _ _ _ _ _ _ _ _ _ _ _ _ _ jn data.direction_ne h pm
   (uCRj data) fd
  rw[zwd,zkt,<-input.q2]
  simp only[map_mul,map_add,map_pow]
  rw[<-map_mul planeMap B.den P,<-e0,<-map_mul planeMap (A.secondG B) P,<-g] at u
  exact u
end
section
theorem uCHq {k u w i v:ℤ} (ui:0 <= i) (ku: -i<=k) (un:0<=u)
  (wu:w<=u+i) (neg:w<0-> -w<=k)
  (vn:0<=v) (vu:v<=1) (sh:v=1->2<=u/\w<=0/\(w<0->1-w<=k))
  (so:w+4*v-3*i<=2*k):
  4*|k-u+w|+v<=4*k+4*u-w+10*i-6*v:=by
 by_cases z:0<=k-u+w
 ·rw[abs_of_nonneg z];omega
 rw[abs_of_nonpos (le_of_not_ge z)]
 omega
theorem uCHp {k u w i g h v:ℤ}
  (ui:0 <= i) (ku: -i<=k) (un:0<=u)
  (wu:w<=2*u+i) (so:w+4*v-3*i<=2*k)
  (vn:0<=v) (iv:i+v<=1) (gp:0<g)
  (mn:min (4*(2*g-w-u)) (4*g-2*(u+i))  <=  4*h)
  (eq:0< h-> k=u-w) (vodd:v=1-> u%2=1):
  max v (2*u-w+2*i-4*v)<=4*k+4*u-w-4*g+10*i-6*v+4*max 0 h:=by
 apply max_le<;>omega
theorem qXB {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (gp:0< n.secondNumerator)
  (rn:0<=2*n.terminalDenominator+n.finalSource):
  n.secondNumerator-n.firstDirection<=2*(2*n.terminalDenominator+n.finalSource)+kind.lowAllowance:=by
 have ip:0<= kind.lowAllowance:=by cases kind<;>decide
 by_cases hc:n.crossPolynomial< n.secondNumerator
 ·have eq:=(ukb pr gp hc).2.1
  have cap:=pr.effective_pole_cap
  have sh:=pr.shift_cap
  have loss:=pr.loss
  have phi:=pr.phi_eq
  have co:=pr.second_factor
  have d:=pr.D_eq
  omega
 ·have e:=(unb pr gp (le_of_not_gt hc)).2.2
  omega
theorem uCHo (data:A.TerminalData B r) (x:L)
  {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
  (hz:(data.pointNumbers x m).secondDenominator=0)
  (h1:rho data+1≠0):
  let n:=data.pointNumbers x m
  min (4*(2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-
   (2*n.terminalDenominator+n.finalSource)))
   (4*n.secondNumerator-2*(2*n.terminalDenominator+n.finalSource+kind.lowAllowance))
   <=4*ord x (rho data+1):=by
 let n:=data.pointNumbers x m
 have ea:ext (rhoErrorA data)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (plane_ne B.den_ne)
   (mul_ne_zero (pow_ne_zero _ (plane_ne (C_ne_zero.mpr A.gamma_ne))) (plane_ne D.ucc)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.ulL B)))
 have eb:ext (rhoErrorB A B)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (plane_ne data.secondG_ne) (plane_ne A.layer.den_ne)) data.terminalCross_ne)
 have es:ext (rhoErrorA data)+ext (rhoErrorB A B)≠0:=by
  rw[<- uwA data]
  exact h1
 have hm:=ulG x ea eb es
 rw[<- uwA data] at hm
 have ⟨oa,ob⟩:=u2r data x
 change ord x (ext (rhoErrorA data))=n.secondDenominator+n.leading+
  2*(n.secondNumerator-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource at oa
 change ord x (ext (rhoErrorB A B))=n.secondNumerator+n.firstDenominator-n.crossPolynomial at ob
 have oa':ord x (ext (rhoErrorA data))=n.leading+2*n.secondNumerator-
   (n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource):=by
  linarith only[oa,hz,pr.V_eq,pr.S_eq,pr.det_eq]
 rw[oa',ob] at hm
 change TerminalPointRows kind n at pr
 have l:=pr.leading_nonneg
 have d:=pr.first_denominator_nonneg
 have e:=pr.D_eq
 have c:=pr.uiX
 have f:=pr.second_factor
 dsimp only
 unfold n at *
 omega
end
section
noncomputable def qZi (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) (x:L):ℤ:=
   4*ord x (ext A.terminalK)+4*(2*ord x (ext (A.terminalD B))+
    ord x (ext (A.terminalY B)))+ord x (ext R)-
    5*ord x (ext (planeMap (A.secondG B)))+
    4*ord x (ext (planeMap B.den))+10*ucY D x-6*udQ D x
theorem uCHl (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (zero:ord x (ext (planeMap (A.secondG B)))=0):
  |ord x ((rho data)^4)|+udQ D x<=qZi A B x:=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨_,ai,av⟩:=atSite.site_values
 let n:=data.pointNumbers x m
 change TerminalPointRows kind n at pr
 change n.secondNumerator=0 at zero
 have si:=u6G data input atSite pr
 obtain ⟨_,_,_,wu,neg,sh⟩:=ul6 pr zero
 have bound:=uCHq si.ii si.k si.rn wu neg si.vn (by linarith only[si.iv,si.ii]) sh
   (by linarith only[si.so,si.bn])
 have zd:=pr.second_denominator_nonneg
 have o:=rho_order data x m pr
 dsimp only at o
 rw[ord_pow x (rho_ne data),o,qZi,ai,av]
 change |((4:ℕ):ℤ)*(n.secondDenominator+n.determinantRoot-
  (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))|+kind.threeCredit <=
  4*n.determinantRoot+4*(2*n.terminalDenominator+n.finalSource)+n.firstDirection-
   5*n.secondNumerator+4*n.secondDenominator+10*kind.lowAllowance-6*kind.threeCredit
 clear*-bound zd zero
 have pos71:=le_abs_self (n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection))
 have neg71:=neg_le_abs (n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection))
 rw [<- le_sub_iff_add_le,abs_le]
 dsimp only [n] at bound zd zero pos71 neg71 ⊢
 constructor<;>omega
theorem uCHm (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (nz:ord x (ext (planeMap (A.secondG B)))≠0)
  (sn:(rho data)^4+1≠0):
  max (udQ D x) (upo A B x)<=qZi A B x+max 0 (ord x ((rho data)^4+1)):=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨_,ai,av⟩:=atSite.site_values
 let n:=data.pointNumbers x m
 change TerminalPointRows kind n at pr
 change n.secondNumerator≠0 at nz
 have si:=u6G data input atSite pr
 have gp:=lt_of_le_of_ne pr.second_numerator_nonneg (Ne.symm nz)
 have sw:=qXB pr gp si.rn
 have pw:(rho data)^4+1=(rho data+1)^4:=by
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,one_pow]
 have h1:rho data+1≠0:=by
  intro e
  exact sn (by rw[pw,e,zero_pow (by decide:4≠0)])
 have hz:n.secondDenominator=0:=pr.coprime_second.resolve_left nz
 have mn:=uCHo data x pr hz h1
 have so:=si.so
 have vn:=si.vn
 have bn:=si.bn
 have bound:=uCHp (v:=kind.threeCredit) si.ii si.k si.rn sw
  (by linarith only[so,vn,bn]) vn si.iv gp mn
 have hunit (h:0< ord x (rho data+1)):ord x (rho data)=0:=by
  have e:(1:EL)+(rho data+1)=rho data:=by
   rw[add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have eq:=uiJ x (one_ne_zero:(1:EL)≠0) h1 (by simpa only [ord_one] using h)
  rw[e,ord_one] at eq
  exact eq.2
 have o:=rho_order data x m pr
 change ord x (rho data)=n.secondDenominator+n.determinantRoot-
  (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection) at o
 have hvo:kind.threeCredit=1-> (2*n.terminalDenominator+n.finalSource)%2=1:=by
  intro hv;have hn:=pr.originY1;cases kind<;>try (norm_num [TerminalSiteKind.threeCredit] at hv)
  norm_num [TerminalSiteKind.isNode,gp] at hn;omega
 specialize bound (by intro h;have:=hunit h;unfold n at *;omega) hvo
 unfold upo uhd
 rw[qZi,ai,av,pw,ord_pow x h1]
 change max kind.threeCredit (if n.secondNumerator=0 then 0 else max 0
   (2*(2*n.terminalDenominator+n.finalSource)-(n.secondNumerator-n.firstDirection)+
   2*kind.lowAllowance-4*kind.threeCredit))<=4*n.determinantRoot+4*(2*n.terminalDenominator+n.finalSource)+n.firstDirection-
   5*n.secondNumerator+4*n.secondDenominator+10*kind.lowAllowance-6*kind.threeCredit+
    max 0 (((4:ℕ):ℤ)*ord x (rho data+1))
 unfold n at *
 omega
end
section
noncomputable def u5S (G:K[X]) (P:EL) (x:L):ℤ:=
  if ord x (ext (planeMap G))=0 then -|ord x P| else max 0 (ord x (P+1))
def u3h (G:K[X]) (P:EL):Prop:=
 P≠0/\(P+1≠0-> ∃ A:Finset L,∀ S:Finset L,A⊆S-> 0 < ∑ x∈S,u5S G P x)
theorem ov75 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L):
 udQ D x+upo A B x-ord x (ext (A.terminalY B))<=max (udQ D x) (upo A B x):=by
  obtain ⟨kind,atSite⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have he:=pr.second_source_simple
  change udQ D x+upo A B x-n.finalSource<=_
  by_cases hz:n.secondNumerator=0
  ·have hu:upo A B x=0:=by unfold upo uhd;exact if_pos hz
   clear*-hu he;omega
  obtain ⟨_,_,hv⟩:=atSite.site_values
  have gp:=lt_of_le_of_ne pr.second_numerator_nonneg (Ne.symm hz)
  have h:kind.threeCredit<=n.finalSource:=by
   have hn:=pr.originY1
   clear*-hn gp he
   cases kind<;>norm_num [TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,gp] at *<;>omega
  rw[hv]
  clear*-h;omega
theorem uCHr (data:A.TerminalData B r) (input:NativeInputs A r)
  (var:uAg7 A B<6*(D.n3:ℤ)+max (max (D.n3:ℤ) (uqW A B)) ((D.n3:ℤ)+uqW A B-spatialDegree (ext (A.terminalY B)))):
  u3h (A.secondG B) ((rho data)^4):=by
 refine ⟨pow_ne_zero _ (rho_ne data),?_⟩
 intro sn
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let e:=ext (planeMap B.den)
 let U:=(terminalSupport g ∪ terminalSupport rv) ∪
  (terminalSupport k ∪ terminalSupport d) ∪ (terminalSupport y ∪ terminalSupport e) ∪ uil D
 refine ⟨U,?_⟩
 intro S hs
 have sg:terminalSupport g ⊆ S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have sr:terminalSupport rv ⊆ S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have sk:terminalSupport k ⊆ S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have sd:terminalSupport d ⊆ S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have sy:terminalSupport y ⊆ S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have se:terminalSupport e ⊆ S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have point (x:L) (_:x∈S):
   max (udQ D x) (upo A B x)<=qZi A B x+u5S (A.secondG B) ((rho data)^4) x:=by
  unfold u5S
  split
  ·rename_i h
   rw[upo,uhd,if_pos h]
   have a:=uCHl data input x h
   have b:0<=udQ D x:=by unfold udQ;split<;>decide
   omega
  ·rename_i h
   exact uCHm data input x h sn
 have sm₀:=Finset.sum_le_sum point
 have av:=umP D S
 have cv:=uo9 D input.cap S (Finset.subset_union_right.trans hs)
 have ed:spatialDegree e=(B.den.natDegree:ℤ):=by
  rw[show e=ext (planeMap B.den) from rfl,uec _ _ (plane_ne B.den_ne),
   spatialDegree_algebraMap]
 have ov (x:L) (_:x∈S):udQ D x+upo A B x-ord x y<=max (udQ D x) (upo A B x):=ov75 data input x
 have ovsum:=Finset.sum_le_sum ov
 rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,ucW y S sy] at ovsum
 have sm:=le_trans (max_le (max_le
    (Finset.sum_le_sum (s:=S) (fun x _ =>le_max_left (udQ D x) (upo A B x)))
    (Finset.sum_le_sum (s:=S) (fun x _ =>le_max_right (udQ D x) (upo A B x)))) ovsum) sm₀
 rw[uACI A B S sg,cv] at sm
 change max (max (D.n3:ℤ) (uqW A B)) ((D.n3:ℤ)+uqW A B-spatialDegree (ext (A.terminalY B))) <= ∑ x∈S,(4*ord x k+4*(2*ord x d+ord x y)+ord x rv-
   5*ord x g+4*ord x e+10*ucY D x-6*udQ D x+
   u5S (A.secondG B) ((rho data)^4) x) at sm
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,
   Finset.sum_add_distrib,<- Finset.mul_sum,
   ucW g S sg,ucW rv S sr,ucW k S sk,
   ucW d S sd,ucW y S sy,ucW e S se] at sm
 change 4*spatialDegree k+4*(2*spatialDegree d+spatialDegree y)+spatialDegree rv-
    5*spatialDegree g+4*(B.den.natDegree:ℤ)+10*((D.n0:ℤ)+(D.n1:ℤ))<6*(D.n3:ℤ)+max (max (D.n3:ℤ) (uqW A B)) ((D.n3:ℤ)+uqW A B-spatialDegree (ext (A.terminalY B))) at var
 push_cast at av
 linarith only[sm,ed,var,av,cv]
end
section
private theorem xkA (G:K[X]) (P Q:EL) (pn:P≠0) (qn:Q≠0)
  (ps:P+1≠0) (qs:Q+1≠0) (n:P+Q≠0) (x:L)
  (same:ord x (ext (planeMap G))≠0->
    ord x P=ord x Q/\ord x (P+1)=ord x (Q+1)):
  u5S G P x+u5S G Q x<=2*ord x (P+Q)-ord x P-ord x Q:=by
 have t:=ulG x pn qn n
 unfold u5S
 by_cases z:ord x (ext (planeMap G))=0
 ·rw[ite_eq_left z,ite_eq_left z]
  have a:=neg_abs_le (ord x P)
  have b:=neg_abs_le (ord x Q)
  have c:=le_abs_self (ord x P)
  have d:=le_abs_self (ord x Q)
  omega
 rw[ite_eq_right z,ite_eq_right z]
 obtain ⟨pq,pq1⟩:=same z
 have eq:P+1+(Q+1)=P+Q:=by rw[add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
 have s:=ulG x ps qs (show P+1+(Q+1)≠0 by rw[eq];exact n)
 rw[eq] at s
 by_cases v:0< ord x (P+1)
 ·have e:(1:EL)+(P+1)=P:=by
   rw[add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have g:=uiJ x (one_ne_zero:(1:EL)≠0) ps (by simpa only [ord_one] using v)
  rw[e,ord_one] at g
  omega
 omega
theorem uCHn {G:K[X]} {P Q:EL} (p:u3h G P) (q:u3h G Q)
  (d:spatialDegree P=spatialDegree Q)
  (m:P+1=0↔Q+1=0)
  (same:∀x:L,ord x (ext (planeMap G))≠0->
    ord x P=ord x Q/\ord x (P+1)=ord x (Q+1)):
  P=Q:=by
 by_cases ps:P+1=0
 ·exact add_right_cancel (ps.trans (m.mp ps).symm)
 have qs:Q+1≠0:=mt m.mpr ps
 by_contra neq
 have n:P+Q≠0:=fun h =>neq ((eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _))
 obtain ⟨A,pa⟩:=p.2 ps
 obtain ⟨B,pb⟩:=q.2 qs
 let S:=A ∪ B ∪ (terminalSupport P ∪ terminalSupport Q ∪ terminalSupport (P+Q))
 have p1:=pa S (by intro x hx;simp[S,hx])
 have p2:=pb S (by intro x hx;simp[S,hx])
 have sp:terminalSupport P ⊆ S:=by intro x hx;simp[S,hx]
 have sq:terminalSupport Q ⊆ S:=by intro x hx;simp[S,hx]
 have sr:terminalSupport (P+Q) ⊆ S:=by intro x hx;simp[S,hx]
 have bound:=Finset.sum_le_sum (s:=S) (fun x _ =>xkA G P Q p.1 q.1 ps qs n x (same x))
 rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
   <-Finset.mul_sum,ucW P S sp,ucW Q S sq,
   ucW (P+Q) S sr] at bound
 have low:=ukm n
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
section
def FZm (a b l A:K[X]):Prop:=
 (¬ A^3∣a*b*l^3)\/
 a.natDegree+b.natDegree+2*l.natDegree<3*A.natDegree\/
 ∃E:K[X],E≠0/\l∣b*E/\(a.natDegree+b.natDegree+l.natDegree+E.natDegree<3*A.natDegree\/
   a.natDegree+b.natDegree+3*E.natDegree<3*A.natDegree+l.natDegree)
structure qyH:Prop where
 dd:s.D.natDegree+4*(2097152-f.H.natDegree)<=1352612
 ud:∀i,(s.U i).natDegree+4*(2097152-f.H.natDegree)<=3449760
 vd:∀i,(s.V i).natDegree+4*(2097152-f.H.natDegree)<=5546912
 wide:∀z∈S,∀r:f.Rich,FZm (f.a z) (f.b z) r.l (denominator (f.a z))
structure Square where
 mass:s.qyH
 t:K[X]
 dn:s.D=t^2
 h:Fin 2-> K[X]
 flat:∀ i,s.u i=(h i)^2
 κ:K[X]
 kd:κ.natDegree<=0
 mh:hasseDeriv 2 Ndom=κ*Ndom.derivative
theorem uux (h60:s.qyH) (t:K[X]) (de:s.D=t^2) (flat:∀i,s.T i=0):
  Nonempty s.Square:=by
 obtain ⟨κ,kd,mh⟩:=u7l
 have sq (i:Fin 2):∃h:K[X],s.u i=h^2:=by
  apply (uiP _).mp
  have e:=flat i
  rw[T,de,derivative_mul,uc9,zero_mul,zero_add] at e
  exact (mul_eq_zero.mp e).resolve_left (de ▸ s.dn)
 choose h hh using sq
 exact ⟨⟨h60,t,de,h,hh,κ,kd,mh⟩⟩
namespace Square
variable {s} (g:s.Square)
def hz (z:K):=part g.h (C (z^q))
def nz (z:K):=g.t*f.msg z+f.H*g.hz z
theorem tn:g.t≠0:=by
 intro h
 exact s.dn (by rw[g.dn,h,zero_pow (by decide:2≠0)])
theorem td:g.t.natDegree<=728352:=by
 have b:=g.mass.dd
 rw[g.dn,natDegree_pow] at b
 omega
theorem zEE (z:K):s.uz z=(g.hz z)^2:=by
 rw[uz,hz,part,part,g.flat,g.flat,zc47,add_pow_char _ _ 2,mul_pow]
theorem xjD (z:K):part s.U (C (z^q)^2)=(g.nz z)^2:=by
 rw[s.u_part,g.dn,show part s.u (C (z^q)^2)=(g.hz z)^2 from g.zEE z,
  nz,add_pow_char (g.t*f.msg z) (f.H*g.hz z) 2,mul_pow,mul_pow,msg]
theorem XoA:g.t.natDegree+2*(2097152-f.H.natDegree)<=684200:=by
 have b:=g.mass.dd
 rw[g.dn,natDegree_pow] at b
 omega
theorem tt74:g.t.natDegree+2*(2097152-f.H.natDegree)<=676306:=by
 have b:=g.mass.dd
 rw[g.dn,natDegree_pow] at b
 omega
theorem nd (z:K):(g.nz z).natDegree+2*(2097152-f.H.natDegree)<=1724880:=by
 have u:=g.mass.ud
 have b:=part_deg (n:=3449760-4*(2097152-f.H.natDegree)) (A:=s.U)
  (fun i=>by have:=u i;omega) (z^q) 2
 rw[g.xjD,natDegree_pow] at b
 have:=f.hd
 omega
theorem jy5 (r:f.Rich):r.l.natDegree=2097152-f.H.natDegree:=by
 have ln:r.l≠0:=by intro e;exact ndomN (by rw[<-r.hl,e,mul_zero])
 have hd:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn ln,udu] at hd
 omega
include g in
theorem W60 (r:f.Rich) (i:Fin 2):
  (s.W i).natDegree+5*r.l.natDegree<=721516:=by
 have lo:=r.ld
 rw[jy5 r] at lo ⊢
 by_cases n:s.W i=0
 ·rw[n,natDegree_zero];omega
 have d:=congrArg natDegree (s.W_eq i)
 rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
 have b:=natDegree_add_le ((s.U i)^2) (s.D*s.V i)
 rw[natDegree_pow] at b
 have b2:=natDegree_mul_le (p:=s.D) (q:=s.V i)
 have u:=g.mass.ud i
 have v:=g.mass.vd i
 have dd:=g.mass.dd
 have:=f.hu
 omega
theorem zUY (z:K):
  s.wz z=f.H*(g.hz z)^4+g.t^2*s.vz z:=by
 rw[s.wz_eq,g.zEE,g.dn,<-pow_mul]
theorem qak (z:K):
  f.H^3*s.wz z=(g.nz z)^4+g.t^2*part s.V (C (z^q)^4):=by
 rw[show (g.nz z)^4=((g.nz z)^2)^2 by ring,<-g.xjD,<-g.dn]
 rw[wz,part,part,part,zc47,add_pow_char _ _ 2,mul_pow,<-pow_mul]
 linear_combination s.W_eq 0+C (z^q)^4*s.W_eq 1
end Square
end
section
theorem uBj0 (κ P t V e n:K[X]) (kd:κ.natDegree<=0)
  (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (h:Ndom^3*P=n^4+t^2*e^4*V) (vd:V.natDegree+3*e.natDegree<=5546912)
  (pn:L κ P≠0):(L κ P).natDegree+744544<=2*t.natDegree+e.natDegree:=by
 have E:=congrArg natDegree (cubic_flat κ Ndom P t V e n mh h)
 rw[natDegree_mul (pow_ne_zero _ ndomN) pn,natDegree_pow,udu] at E
 let R:=t^2*e^4*V
 have rd:R.natDegree<=2*t.natDegree+5546912+e.natDegree:=by
  have d:=natDegree_mul_le (p:=t^2*e^4) (q:=V)
  have d':=natDegree_mul_le (p:=t^2) (q:=e^4)
  rw[natDegree_pow,natDegree_pow] at d'
  unfold R
  omega
 have ld:(L κ R).natDegree<= R.natDegree:=by
  refine (natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_hasseDeriv_le R 2).trans (Nat.sub_le _ _)) ?_)
  have d:=natDegree_mul_le (p:=κ) (q:=R.derivative)
  have dd:=natDegree_derivative_le R
  omega
 have dd:=natDegree_derivative_le R
 have dn:=natDegree_derivative_le Ndom
 have d:=natDegree_add_le (Ndom*L κ R) (Ndom.derivative*R.derivative)
 have a:=natDegree_mul_le (p:=Ndom) (q:=L κ R)
 have b:=natDegree_mul_le (p:=Ndom.derivative) (q:=R.derivative)
 rw[udu] at dn a
 change 4*2097152+(L κ P).natDegree=(Ndom*L κ R+Ndom.derivative*R.derivative).natDegree at E
 omega
theorem xmW (t B H N y h zz:K[X])
  (m1:H^2∣zz+(H*B*y).derivative) (e:N=t*y+H*h)
  (td:t.natDegree+2*(2097152-H.natDegree)<=676306) (bd:B.natDegree<=371107)
  (hd:1991711<= H.natDegree) (hu:H.natDegree<=2097152)
  (nd:N.natDegree+2*(2097152-H.natDegree)<=1724880) (zd:zz.natDegree+(2097152-H.natDegree)<=3516831)
  (zflat:zz.derivative=0):
  ∃R:K[X],R.derivative=0/\H^2*R=t^2*zz+(H*B*t*N).derivative/\t∣R+t.derivative*B*h/\
   (R≠0-> R.natDegree+(2097152-H.natDegree)+147<= t.natDegree):=by
 obtain ⟨P,ep⟩:=m1
 have hn:H≠0:=by intro k;rw[k,natDegree_zero] at hd;omega
 have eq:H^2*((t*(B*h)).derivative+t^2*P)=t^2*zz+(H*B*t*N).derivative:=by
  rw[e,show H*B*t*(t*y+H*h)=t^2*(H*B*y)+H^2*(t*(B*h)) by ring,derivative_add,
   derivative_mul (f:=t^2),uc9,zero_mul,zero_add,derivative_mul (f:=H^2),
   uc9,zero_mul,zero_add]
  linear_combination -t^2*ep
 let R:=(t*(B*h)).derivative+t^2*P
 refine ⟨R,?_,eq,?_,?_⟩
 ·have flat:P.derivative=0:=by
   have de:=congrArg derivative ep
   rw[derivative_add,zflat,ukK,derivative_mul,
    uc9,zero_mul,zero_add,zero_add] at de
   exact (mul_eq_zero.mp de.symm).resolve_left (pow_ne_zero _ hn)
  unfold R
  rw[derivative_add,ukK,derivative_mul,uc9,
   flat,mul_zero,zero_mul,zero_add,zero_add]
 ·refine ⟨(B*h).derivative+t*P,?_⟩
  unfold R
  rw[derivative_mul]
  linear_combination t.derivative*B*h*CharTwo.two_eq_zero (R:=K[X])
 ·intro rn
  change H^2*R=_ at eq
  have d:=congrArg natDegree eq
  rw[natDegree_mul (pow_ne_zero _ hn) rn,natDegree_pow] at d
  have a:=natDegree_add_le (t^2*zz) (H*B*t*N).derivative
  have b:=natDegree_mul_le (p:=t^2) (q:=zz)
  rw[natDegree_pow] at b
  have c:=natDegree_derivative_le (H*B*t*N)
  have v:=natDegree_mul_le (p:=H*B*t) (q:=N)
  have w:=natDegree_mul_le (p:=H*B) (q:=t)
  have x:=natDegree_mul_le (p:=H) (q:=B)
  omega
namespace Square
variable {s} (g:s.Square) (r:f.Rich)
def Mz (z:K):=L g.κ (r.l*s.wz z)
theorem md (z:K) (mn:g.Mz r z≠0):(g.Mz r z).natDegree+744544<=2*g.t.natDegree+r.l.natDegree:=by
 refine uBj0 g.κ _ g.t (part s.V (C (z^q)^4)) r.l (r.l*g.nz z)
  g.kd g.mh ?_ ?_ mn
 swap
 ·rw[jy5 r]
  have v:=part_deg (n:=5546912-4*(2097152-f.H.natDegree)) (A:=s.V)
   (fun i=>by have:=g.mass.vd i;omega) (z^q) 4
  have:=f.hd
  omega
 rw[<-r.hl]
 linear_combination r.l^4*g.qak z
theorem xdT (z:K) (hz:z∈S):
  g.t^2∣f.a z*g.Mz r z+r.l*f.b z*g.t.derivative^2*(g.hz z)^2:=by
 obtain ⟨k,e⟩:=s.vz_dvd z hz
 rw[g.dn,g.zEE] at e
 have eq:r.l*s.wz z=Ndom*(g.hz z)^4+g.t^2*(r.l*s.vz z):=by
  rw[g.zUY,<-r.hl]
  ring
 refine ⟨f.a z*L g.κ (r.l*s.vz z)+g.t.derivative^2*r.l*k,?_⟩
 rw[Mz,eq,delta_row _ _ _ _ _ _ g.mh]
 linear_combination g.t.derivative^2*r.l*e
theorem uArz (z:K) (hz:z∈S):
  ∃R:K[X],R.derivative=0/\f.H^2*R=g.t^2*r.M1 z+(f.H*f.b z*g.t*g.nz z).derivative/\
    f.a z*f.b z*g.Mz r z=r.l*R^2:=by
 obtain ⟨R,rf,main,⟨j,je⟩,rd⟩:=xmW g.t (f.b z) f.H (g.nz z) (f.msg z) (g.hz z)
  (r.M1 z) (r.m1 z hz) rfl g.tt74 (f.bd z hz) f.hd f.hu (g.nd z) (r.tight54 z hz).2.1 (r.flat1 z hz)
 refine ⟨R,rf,main,?_⟩
 have dvd:g.t^2∣f.a z*f.b z*g.Mz r z+r.l*R^2:=by
  obtain ⟨k,ke⟩:=g.xdT r z hz
  refine ⟨f.b z*k+r.l*j^2,?_⟩
  have js:=congrArg (fun x:K[X] =>x^2) je
  rw[add_pow_char _ _ 2] at js
  linear_combination f.b z*ke+r.l*js-r.l*(g.t.derivative*f.b z*g.hz z)^2*CharTwo.two_eq_zero (R:=K[X])
 by_cases pos:0< g.t.natDegree
 ·have low:(f.a z*f.b z*g.Mz r z+r.l*R^2).natDegree<(g.t^2).natDegree:=by
   rw[natDegree_pow]
   apply lt_of_le_of_lt (natDegree_add_le _ _) (max_lt _ _)
   ·by_cases mn:g.Mz r z=0
    ·rw[mn,mul_zero,natDegree_zero];omega
    have m:=g.md r z mn
    have sup:=f.support z hz
    have eu:=jy5 r
    have a:=natDegree_mul_le.trans (Nat.add_le_add (f.ad z hz) (f.bd z hz))
    have bh:=f.bd z hz
    have ab:=natDegree_mul_le (p:=f.a z) (q:=f.b z)
    have b:=natDegree_mul_le (p:=f.a z*f.b z) (q:=g.Mz r z)
    omega
   ·by_cases rn:R=0
    ·rw[rn,zero_pow (by decide:2≠0),mul_zero,natDegree_zero];omega
    have a:=rd rn
    have b:=natDegree_mul_le (p:=r.l) (q:=R^2)
    rw[natDegree_pow] at b
    have:=jy5 r
    omega
  have e:f.a z*f.b z*g.Mz r z+r.l*R^2=0:=
   Classical.byContradiction fun n =>(not_lt.mpr (natDegree_le_of_dvd dvd n)) low
  exact (eq_neg_of_add_eq_zero_left e).trans (CharTwo.neg_eq _)
 ·have mn:g.Mz r z=0:=by by_contra n;have:=g.md r z n;have:=r.ld;omega
  have rn:R=0:=by by_contra n;have:=rd n;omega
  rw[mn,rn,zero_pow (by decide:2≠0),mul_zero,mul_zero]
end Square
end
end udK
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthSquareR47
end
section
section UnitGroupOfFourthGQuot47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
section
theorem xbc (κ P:K[X]) (kd:κ.natDegree<=0):
  L κ (L κ P)=0:=by
 have hd:κ.derivative=0:=derivative_of_natDegree_zero (by omega)
 have h₂:hasseDeriv 2 κ=0:=by
  obtain ⟨k,ke⟩:=natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero kd)
  rw[<-ke]
  simp[hasseDeriv_C]
 have e:=LinearMap.congr_fun (hasseDeriv_comp (R:=K) 2 2) P
 simp only[LinearMap.comp_apply,LinearMap.smul_apply] at e
 change _=6 • _ at e
 have z:((6:ℕ):K[X])=0:=(CharP.cast_eq_zero_iff _ 2 6).mpr (by decide)
 rw[nsmul_eq_mul,z,zero_mul] at e
 have f:=LinearMap.congr_fun (hasseDeriv_comp (R:=K) 2 1) P
 simp only[LinearMap.comp_apply,LinearMap.smul_apply,hasseDeriv_one] at f
 change _=3 • _ at f
 have o:((3:ℕ):K[X])=1:=by
  have two:(2:K[X])=0:=CharP.cast_eq_zero _ 2
  norm_cast at two ⊢
 rw[nsmul_eq_mul,o,one_mul] at f
 unfold L
 simp only[map_add,unR,hd,h₂,e,f,uAtF,derivative_mul,
  ukK,mul_zero,zero_mul,zero_add,add_zero]
 exact CharTwo.add_self_eq_zero _
theorem u4F (κ S P:K[X]):
  L κ (S*P)=S*L κ P+S.derivative*P.derivative+L κ S*P:=by
 unfold L
 rw[unR,derivative_mul]
 ring
theorem VWB (κ S M x:K[X]) (mn:M≠0) (flat:L κ M=0)
  (id:S*M=x^4):
  S*L κ S+S.derivative^2=0:=by
 have a:=congrArg (L κ) id
 have b:=congrArg derivative id
 have d:L κ (x^4)=0:=by rw[L,uku,ufG,mul_zero,zero_add]
 rw[u4F,flat,mul_zero,zero_add,d] at a
 rw[derivative_mul,ufG] at b
 apply mul_right_cancel₀ mn
 linear_combination S*a+S.derivative*b-S*S.derivative*M.derivative*CharTwo.two_eq_zero (R:=K[X])
theorem VNS (κ A P:K[X]) (an:A≠0)
  (cop:IsCoprime A A.derivative)
  (id:A*P*L κ (A*P)+(A*P).derivative^2=0):
  A^2∣P:=by
 have sf:Squarefree A:=by
  intro x h
  obtain ⟨y,e⟩:=h
  apply cop.isUnit_of_dvd'
  ·exact ⟨x*y,by rw[e];ring⟩
  ·refine ⟨x*y.derivative,?_⟩
   rw[show A=x^2*y by rw[e];ring,derivative_mul,uc9]
   ring
 have d:A∣(A*P).derivative^2:=by
  refine ⟨P*L κ (A*P),?_⟩
  linear_combination id-A*P*L κ (A*P)*CharTwo.two_eq_zero (R:=K[X])
 have d1:=(sf.dvd_pow_iff_dvd (by decide:2≠0)).mp d
 rw[derivative_mul] at d1
 have ap:A∣P:=cop.dvd_of_dvd_mul_left ((dvd_add_left (dvd_mul_right A _)).mp d1)
 obtain ⟨Q,e⟩:=ap
 rw[e,show A*(A*Q)=A^2*Q by ring,u4F,uc9,
  zero_mul,add_zero,derivative_mul,uc9,zero_mul,zero_add,
  show L κ (A^2)=A.derivative^2 by rw[L,ulk,uc9,mul_zero,add_zero]] at id
 have h:(A.derivative*Q)^2=A*(A*(Q*L κ Q+Q.derivative^2)):=by
  apply mul_left_cancel₀ (pow_ne_zero 2 an)
  linear_combination id-A^4*(Q*L κ Q+Q.derivative^2)*CharTwo.two_eq_zero (R:=K[X])
 have aq:=(sf.dvd_pow_iff_dvd (by decide:2≠0)).mp (show A∣(A.derivative*Q)^2 from ⟨_,h⟩)
 obtain ⟨v,vh⟩:=cop.dvd_of_dvd_mul_left aq
 exact ⟨v,by rw[e,vh];ring⟩
end
section
private theorem uAur {F:Type*} [Field F] [CharP F 2] (a:F[X]) (an:a≠0):
  ∃ c:F[X],c≠0/\c*denominator a=a:=by
 let c:=EuclideanDomain.gcd a a.derivative
 have ca:c∣a:=EuclideanDomain.gcd_dvd_left _ _
 have cn:c≠0:=by intro n;rw[n] at ca;exact an (zero_dvd_iff.mp ca)
 exact ⟨c,cn,EuclideanDomain.mul_div_cancel' cn ca⟩
private theorem uBPd (A l x:K[X]) (dn:A≠0)
  (cop:IsCoprime A A.derivative) (d:A^2∣x*l^3):A^2∣x*l^2:=by
 have sf:Squarefree A:=by
  intro x h
  obtain ⟨y,e⟩:=h
  apply cop.isUnit_of_dvd'
  ·exact ⟨x*y,by rw[e];ring⟩
  ·refine ⟨x*y.derivative,?_⟩
   rw[show A=x^2*y by rw[e];ring,derivative_mul,uc9]
   ring
 have once:A∣x*l:=by
  apply (sf.dvd_pow_iff_dvd (by decide:3≠0)).mp
  rw[mul_pow]
  exact (dvd_pow_self A (by decide:2≠0)).trans
   (d.trans (mul_dvd_mul (dvd_pow_self x (by decide:3≠0)) (dvd_refl _)))
 obtain ⟨y,eq⟩:=once
 have sub:A∣y*l^2:=by
  obtain ⟨z,hz⟩:=d
  refine ⟨z,mul_left_cancel₀ dn ?_⟩
  calc
   A*(y*l^2)=x*l^3:=by rw[<-mul_assoc,<-eq];ring
   _=A*(A*z):=by rw[hz];ring
 have twice:A∣y*l:=by
  apply (sf.dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[mul_pow]
  exact sub.trans (mul_dvd_mul (dvd_pow_self y (by decide:2≠0)) (dvd_refl _))
 obtain ⟨z,hz⟩:=twice
 exact ⟨z,by rw[show x*l^2=x*l*l by ring,eq,mul_assoc,hz];ring⟩
private theorem qFd (a b l c A:K[X]) (cn:c≠0) (dn:A≠0) (bn:b≠0) (ln:l≠0)
  (wide:FZm a b l A)
  (f:c*A=a) (cop:IsCoprime A A.derivative) (d:A^2∣c*b*l^3)
  (alt:∀ E q:K[X],E≠0-> b*E=l*q-> A^2∣c*q*E^3):
  False:=by
 have d₂:=uBPd A l (c*b) dn cop d
 have deg:=natDegree_le_of_dvd d₂ (mul_ne_zero (mul_ne_zero cn bn) (pow_ne_zero _ ln))
 rw[natDegree_pow,natDegree_mul (mul_ne_zero cn bn) (pow_ne_zero _ ln),
   natDegree_mul cn bn,natDegree_pow] at deg
 have dc:=congrArg natDegree f
 rw[natDegree_mul cn dn] at dc
 rcases wide with no|gap|⟨E,en,⟨q,hq⟩,gap|gap2⟩
 ·apply no
  rw[<-f,show c*A*b*l^3=A*(c*b*l^3) by ring,show A^3=A*A^2 by ring]
  exact mul_dvd_mul_left _ d
 ·omega
 ·
  have qn:q≠0:=right_ne_zero_of_mul (show l*q≠0 by rw[<-hq];exact mul_ne_zero bn en)
  have step:A^2∣c*q*l^3:=by
   rw[show c*q*l^3=c*b*l^2*E by linear_combination -(c*l^2)*hq]
   exact dvd_mul_of_dvd_left d₂ _
  have pay:=uBPd A l (c*q) dn cop step
  have cost:=natDegree_le_of_dvd pay (mul_ne_zero (mul_ne_zero cn qn) (pow_ne_zero _ ln))
  rw[natDegree_pow,natDegree_mul (mul_ne_zero cn qn) (pow_ne_zero _ ln),natDegree_mul cn qn,natDegree_pow] at cost
  have e:=congrArg natDegree hq
  rw[natDegree_mul bn en,natDegree_mul ln qn] at e
  omega
 ·have qn:q≠0:=right_ne_zero_of_mul (show l*q≠0 by rw[<-hq];exact mul_ne_zero bn en)
  have pay:=uBPd A E (c*q) dn cop (alt E q en hq)
  have cost:=natDegree_le_of_dvd pay (mul_ne_zero (mul_ne_zero cn qn) (pow_ne_zero _ en))
  rw[natDegree_pow,natDegree_mul (mul_ne_zero cn qn) (pow_ne_zero _ en),natDegree_mul cn qn,natDegree_pow] at cost
  have e:=congrArg natDegree hq
  rw[natDegree_mul bn en,natDegree_mul ln qn] at e
  omega
private theorem uDAD (a d c b l r M:K[X])
  (f:c*d=a) (e:a*b*M=l*(r^2)^2):
  d*(c*b*l^3)*M=(l*r)^4:=by
 linear_combination l^3*e+b*l^3*M*f
theorem uD1n (κ a b l Q R:K[X]) (kd:κ.natDegree<=0)
  (an:a≠0) (bn:b≠0) (ln:l≠0) (flat:R.derivative=0)
  (eq:a*b*L κ Q=l*R^2)
  (wide:FZm a b l (denominator a)):
  L κ Q=0:=by
 by_contra mn
 obtain ⟨r,re⟩:=(uiP _).mp flat
 obtain ⟨c,cn,f⟩:=uAur a an
 have dn:=(uta _ an).1
 rw[re] at eq
 have prod:=uDAD a (denominator a) c b l r (L κ Q) f eq
 have e:=VWB κ (denominator a*(c*b*l^3)) (L κ Q) (l*r) mn (xbc κ Q kd) prod
 have d:=VNS κ (denominator a) (c*b*l^3) dn (ueT a an) e
 exact qFd a b l c _ cn dn bn ln wide f (ueT a an) d (fun E q _ hq =>by
  have prodE:denominator a*(c*q*E^3)*(L κ Q)=(E*r)^4:=by
   apply mul_left_cancel₀ ln
   calc
    l*(denominator a*(c*q*E^3)*(L κ Q))=(c*denominator a)*(l*q)*E^3*(L κ Q):=by ring
    _=a*(b*E)*E^3*(L κ Q):=by rw[f,<-hq]
    _=(a*b*L κ Q)*E^4:=by ring
    _=(l*(r^2)^2)*E^4:=by rw[eq]
    _=l*(E*r)^4:=by ring
  exact VNS κ (denominator a) (c*q*E^3) dn (ueT a an)
   (VWB κ _ (L κ Q) (E*r) mn (xbc κ Q kd) prodE))
theorem uD1m (κ a b l:K[X])
  (an:a≠0) (bn:b≠0) (ln:l≠0)
  (wide:FZm a b l (denominator a)):
  op a κ (l*b^3)≠0:=by
 intro hn
 have flat:L κ (a^3*(l*b^3))=0:=by
  have e:L κ (a^3*(l*b^3))=a*op a κ (l*b^3):=by
   unfold L op
   rw[show a^3=a^2*a by ring]
   simp only[unR,ulk,derivative_mul,uc9,zero_mul,zero_add]
   ring
  rw[e,hn,mul_zero]
 obtain ⟨c,cn,f⟩:=uAur a an
 have dn:=(uta _ an).1
 have prod:denominator a*(c*b*l^3)*(a^3*(l*b^3))=(a*b*l)^4:=by
  calc
   _=(c*denominator a)*a^3*b^4*l^4:=by ring
   _=_:=by rw[f];ring
 have mn:=mul_ne_zero (pow_ne_zero 3 an) (mul_ne_zero ln (pow_ne_zero 3 bn))
 have e:=VWB κ _ _ _ mn flat prod
 exact qFd a b l c _ cn dn bn ln wide f (ueT a an)
  (VNS κ (denominator a) (c*b*l^3) dn (ueT a an) e) (fun E q _ hq =>by
  have prodE:denominator a*(c*q*E^3)*(a^3*(l*b^3))=(a*b*E)^4:=by
   calc
    _=(c*denominator a)*a^3*(l*q)*b^3*E^3:=by ring
    _=a*a^3*(b*E)*b^3*E^3:=by rw[f,<-hq]
    _=(a*b*E)^4:=by ring
  exact VNS κ (denominator a) (c*q*E^3) dn (ueT a an)
   (VWB κ _ _ (a*b*E) mn flat prodE))
namespace Square
variable {s} (g:s.Square) (r:f.Rich)
theorem zo8 (w:f.Wide) (z:K) (hz:z∈S) (bn:f.b z≠0):
  g.Mz r z=0:=by
 have ln:r.l≠0:=by intro e;exact ndomN (by rw[<-r.hl,e,mul_zero])
 obtain ⟨R,rf,_,eq⟩:=g.uArz r z hz
 exact uD1n _ _ _ _ _ _ g.kd (f.an z hz) bn ln rf eq (g.mass.wide z hz r)
def M (i:Fin 2):=L g.κ (r.l*s.W i)
theorem FAN (z:K):
  g.Mz r z=g.M r 0+zc47 q z^2*g.M r 1:=by
 rw[Mz,wz,part,show r.l*(s.W 0+zc47 q z^2*s.W 1)=r.l*s.W 0+(zc47 q z)^2*(r.l*s.W 1) by ring]
 unfold M L
 simp only[map_add,unR,uAnd,ulk,derivative_mul,
  uc9,derivative_C,zero_mul,zero_add,zero_pow (by decide:2≠0)]
 ring
theorem qhr (w:f.Wide) (hq:q=1\/q=2)
  {x y:K} (hx:x∈S) (hy:y∈S) (bx:f.b x≠0) (byy:f.b y≠0) (ne:x≠y):
  ∀i,g.M r i=0:=by
 have X₀:=g.zo8 r w x hx bx
 have Y₀:=g.zo8 r w y hy byy
 rw[g.FAN] at X₀ Y₀
 have h:(zc47 q x-zc47 q y)^2*g.M r 1=0:=by
  linear_combination X₀-Y₀+(zc47 q y^2-zc47 q x*zc47 q y)*g.M r 1*CharTwo.two_eq_zero (R:=K[X])
 have e:=(mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 (uoh hq ne).ne_zero)
 rw[e,mul_zero,add_zero] at X₀
 intro i
 fin_cases i
 ·exact X₀
 exact e
end Square
end
namespace Square
variable {s} (g:s.Square) (r:f.Rich)
section
structure Parts where
 A:Fin 2-> K[X]
 B:Fin 2-> K[X]
 eq:∀ i,r.l*s.W i=A i^4+Ndom*B i^4
theorem parts (zero:∀i,L g.κ (r.l*s.W i)=0):Nonempty (Parts (s:=s) r):=by
 obtain ⟨md,mn,_⟩:=ue4
 choose A B eq using fun i =>uAkO _ _ g.κ _ mn md
  (derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero g.kd)) g.mh (zero i)
 exact ⟨⟨A,B,eq⟩⟩
theorem wp (i:Fin 2):
  Ndom^3*(r.l*s.W i)=(r.l*(g.t*f.recv i+f.H*g.h i))^4+g.t^2*r.l^4*s.V i:=by
 have e:=s.W_eq i
 rw[s.ui,g.dn,g.flat] at e
 have e2:g.t^2*f.recv i^2+f.H^2*(g.h i)^2=(g.t*f.recv i+f.H*g.h i)^2:=by
  rw[add_pow_char _ _ 2,mul_pow,mul_pow]
 rw[e2,<-pow_mul] at e
 rw[<-r.hl]
 linear_combination r.l^4*e
theorem zw3 (A B W:K[X]) (e:W=A^4+Ndom*B^4)
  (wd:W.natDegree<=721516) (bn:B≠0):
  A≠0/\4*A.natDegree=2097152+4*B.natDegree:=by
 have d2:Ndom*B^4=W+A^4:=by
  rw[e,add_comm (A^4),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have low:=natDegree_add_le W (A^4)
 rw[<-d2,natDegree_mul ndomN (pow_ne_zero _ bn),udu,natDegree_pow,natDegree_pow] at low
 have d1:A^4=W+Ndom*B^4:=by
  rw[e,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have hi:=natDegree_add_le W (Ndom*B^4)
 rw[<-d1,natDegree_pow,natDegree_mul ndomN (pow_ne_zero _ bn),udu,natDegree_pow] at hi
 refine ⟨?_,by omega⟩
 intro z
 rw[z,natDegree_zero] at low
 omega
namespace Parts
variable {r} (p:Parts (s:=s) r)
theorem adiv (i:Fin 2):g.t∣(p.A i)^2:=by
 have wz:r.l*s.W i=Ndom*(g.h i)^4+g.t^2*(r.l*s.v i):=by
  rw[W,g.flat,g.dn,<-r.hl]
  ring
 have v:Ndom.derivative*(p.A i)^4=g.t^2*
   (Ndom.derivative*(r.l*s.v i)+Ndom*(r.l*s.v i).derivative):=by
  have e:=congrArg derivative (p.eq i)
  rw[wz,derivative_add,derivative_mul,ufG,mul_zero,add_zero,
    derivative_mul,uc9,zero_mul,zero_add,
    derivative_add,ufG,zero_add,derivative_mul (f:=Ndom),
    ufG,mul_zero,add_zero] at e
  have eq:=p.eq i
  rw[wz] at eq
  linear_combination Ndom*e-Ndom.derivative*eq -
   Ndom*g.t^2*(r.l*s.v i).derivative*CharTwo.two_eq_zero (R:=K[X])
 have dn:IsUnit Ndom.derivative:=by
  rw[ue4.1,isUnit_C,isUnit_iff_ne_zero]
  exact ue4.2.1
 have d4:g.t^2∣(p.A i)^4:=
  dn.dvd_mul_left.mp ⟨_,v⟩
 rw[show (p.A i)^4=((p.A i)^2)^2 by ring] at d4
 exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp d4
end Parts
end
namespace Parts
variable {r} (p:Parts (s:=s) r)
include g
theorem xAW (i:Fin 2) (an:p.A i≠0):
  2*2097152+4*(p.A i).natDegree<=2*g.t.natDegree+5566300:=by
 have E:=g.wp r i
 rw[p.eq,show Ndom^3*(p.A i^4+Ndom*p.B i^4)=
   (Ndom^2*Ndom)*p.A i^4+(Ndom*p.B i)^4 by ring] at E
 have e:=congrArg derivative E
 rw[derivative_add,ufG,add_zero,derivative_mul,ufG,mul_zero,
  add_zero,derivative_mul,uc9,zero_mul,zero_add,derivative_add,
  ufG,zero_add,ue4.1] at e
 have n:=C_ne_zero.mpr ue4.2.1
 have d:=congrArg natDegree e
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ ndomN) n) (pow_ne_zero _ an),
  natDegree_mul (pow_ne_zero _ ndomN) n,natDegree_pow,natDegree_pow,
  natDegree_C,udu] at d
 have h:=natDegree_derivative_le (g.t^2*r.l^4*s.V i)
 have a:=natDegree_mul_le (p:=g.t^2*r.l^4) (q:=s.V i)
 have b:=natDegree_mul_le (p:=g.t^2) (q:=r.l^4)
 rw[natDegree_pow,natDegree_pow] at b
 have c:=jy5 r
 have v:=g.mass.vd i
 omega
theorem zF5 (i:Fin 2) (bn:p.B i≠0):
  4*(p.B i).natDegree+725156<=2*g.t.natDegree:=by
 have wd:(r.l*s.W i).natDegree<=721516:=by
  have:=g.W60 r i
  exact natDegree_mul_le.trans (by omega)
 have h:=zw3 _ _ _ (p.eq i) wd bn
 have e:=p.xAW g i h.1
 omega
theorem uD1Y (i:Fin 2):(r.l*s.W i).natDegree<=687200:=by
 have m:=g.W60 r i
 have c:=jy5 r
 have lim:=natDegree_mul_le (p:=r.l) (q:=s.W i)
 by_cases n:s.W i=0
 ·simp [n]
 have d:=congrArg natDegree (s.W_eq i)
 rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
 have b:=natDegree_add_le ((s.U i)^2) (s.D*s.V i)
 rw[natDegree_pow] at b
 have b2:=natDegree_mul_le (p:=s.D) (q:=s.V i)
 have u:=g.mass.ud i
 have v:=g.mass.vd i
 have dd:=g.mass.dd
 have hu:=f.hu
 omega
theorem qcs (i j:Fin 2):p.A i*p.B j=p.A j*p.B i:=by
 have E:(p.A i*p.B j+p.A j*p.B i)^4 =
   r.l*s.W i*p.B j^4+r.l*s.W j*p.B i^4:=by
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2]
  linear_combination -(p.B j)^4*p.eq i-(p.B i)^4*p.eq j-
   Ndom*(p.B i)^4*(p.B j)^4*CharTwo.two_eq_zero (R:=K[X])
 let D:=p.A i*p.B j+p.A j*p.B i
 have low (x y:Fin 2):
   (r.l*s.W x*p.B y^4).natDegree<2*g.t.natDegree\/r.l*s.W x*p.B y^4=0:=by
  by_cases h:p.B y=0
  ·exact Or.inr (by simp[h])
  have b:=p.zF5 g y h
  have d:=natDegree_mul_le (p:=r.l*s.W x) (q:=p.B y^4)
  rw[natDegree_pow] at d
  have a:=uD1Y g (r:=r) x
  exact Or.inl (by omega)
 have dv:g.t∣D^2:=by
  unfold D
  rw[add_pow_char _ _ 2,mul_pow,mul_pow]
  exact dvd_add (dvd_mul_of_dvd_left (p.adiv g i) _) (dvd_mul_of_dvd_left (p.adiv g j) _)
 have de:D=0:=by
  by_contra n
  have d:=natDegree_le_of_dvd dv (pow_ne_zero _ n)
  rw[natDegree_pow] at d
  change D^4=_ at E
  have de:=congrArg natDegree E
  rw[natDegree_pow] at de
  have c:=natDegree_add_le (r.l*s.W i*p.B j^4) (r.l*s.W j*p.B i^4)
  rcases low i j with u|u<;>rcases low j i with v|v
  ·omega
  ·rw[v,add_zero] at de;omega
  ·rw[u,zero_add] at de;omega
  ·rw[u,v,zero_add] at E;exact pow_ne_zero _ n E
 exact (eq_neg_of_add_eq_zero_left de).trans (CharTwo.neg_eq _)
end Parts
end Square
section
theorem jvs (a κ Q:K[X]) (flat:L κ Q=0):op a κ (a*Q)=0:=by
 apply op_aM
 exact (eq_neg_of_add_eq_zero_left flat).trans (CharTwo.neg_eq _)
theorem xJa (κ a b c H l t n W R δ:K[X])
  (flat:δ.derivative=0)
  (mh:hasseDeriv 2 (H*l)=κ*(H*l).derivative)
  (wf:L κ (l*W)=0)
  (eq:a*n^4+H*b*t^2*n^2+c*t^4=H^3*a*W)
  (jf:(H*b*t*(R*t+δ*n)).derivative=0):
  (b*t)^4*op a κ (H*l*(H*b*R^2+c*δ^2))=
   (H*b*t*(R*t+δ*n))^2*op a κ (l*b^3):=by
 have E:(b*t)^4*(H*l*(H*b*R^2+c*δ^2))=
   (H*b*t*(R*t+δ*n))^2*(l*b^3)+δ^2*((b*n)^4*(a*(H*l))+(H*b)^4*(a*(l*W))):=by
  rw[mul_pow (H*b*t),add_pow_char _ _ 2]
  linear_combination H*l*b^4*δ^2*eq -
   (H*l*b^4*δ^2*(a*n^4+H*b*t^2*n^2))*CharTwo.two_eq_zero (R:=K[X])
 have u:=congrArg (op a κ) E
 have sq (x:K[X]) (h:x.derivative=0):hasseDeriv 2 (x^2)=0:=by
  rw[ulk,h,zero_pow (by decide:2≠0)]
 rw[ukk _ _ _ _ (ufG _) (uku _),
   op_add,ukk _ _ _ _ (uc9 _) (sq _ jf),
   ukk _ _ _ _ (uc9 _) (sq _ flat),op_add,
   ukk _ _ _ _ (ufG _) (uku _),
   ukk _ _ _ _ (ufG _) (uku _),
   op_aM _ _ _ mh,jvs _ _ _ wf,mul_zero,mul_zero,zero_add,mul_zero,add_zero] at u
 exact u
namespace Square
variable {s} (g:s.Square) (r:f.Rich)
theorem uCWY (w:f.Wide) (z:K) (hz:z∈S) (bn:f.b z≠0):
  (f.H*f.b z*g.t*g.nz z).derivative=g.t^2*r.M1 z:=by
 obtain ⟨R,_,main,eq⟩:=g.uArz r z hz
 have ln:r.l≠0:=by intro e;exact ndomN (by rw[<-r.hl,e,mul_zero])
 rw[g.zo8 r w z hz bn,mul_zero] at eq
 have n:=sq_eq_zero_iff.mp ((mul_eq_zero.mp eq.symm).resolve_left ln)
 rw[n,mul_zero] at main
 exact (eq_neg_of_add_eq_zero_right main.symm).trans (CharTwo.neg_eq _)
theorem zzQ (z:K) (hz:z∈S):
  f.a z*(g.nz z)^4+f.H*f.b z*g.t^2*(g.nz z)^2+f.c z*g.t^4=
   f.H^3*f.a z*s.wz z:=by
 have e:=(s.eq_row z hz).1
 rw[g.dn,g.xjD] at e
 linear_combination g.t^2*e-f.a z*g.qak z +
  (g.t^4*f.c z-f.a z*g.t^2*part s.V (C (z^q)^4))*CharTwo.two_eq_zero (R:=K[X])
def twist (z:K) (σ:ubh D):=f.H*f.b z*g.t*(σ.R*g.t+delta σ*g.nz z)
theorem qPK (w:f.Wide) (z:K) (hz:z∈S) (bn:f.b z≠0)
  (σ:ubh D) (b:f.H*f.b z=D.gj 1)
  (m1:r.M1 z=Mi D 1):(g.twist z σ).derivative=0:=by
 have e:=g.uCWY r w z hz bn
 rw[m1] at e
 have e':(f.H*f.b z*σ.R).derivative=delta σ*Mi D 1:=by
  rw[b]
  exact uk2 σ 1
 rw[twist,show f.H*f.b z*g.t*(σ.R*g.t+delta σ*g.nz z)=
   g.t^2*(f.H*f.b z*σ.R)+delta σ*(f.H*f.b z*g.t*g.nz z) by ring,
   derivative_add,derivative_mul,uc9,zero_mul,zero_add,e',
   derivative_mul (f:=delta σ),show (delta σ).derivative=0 from uif _,
   zero_mul,zero_add,e]
 linear_combination g.t^2*delta σ*Mi D 1*CharTwo.two_eq_zero (R:=K[X])
theorem VcU (w:f.Wide) (z:K) (hz:z∈S) (bn:f.b z≠0)
  (σ:ubh D) (a:f.a z=D.gj 2) (b:f.H*f.b z=D.gj 1)
  (c:f.c z=D.gj 0) (m1:r.M1 z=Mi D 1):
  (f.b z*g.t)^4*OpSite σ g.κ=(g.twist z σ)^2*op (f.a z) g.κ (r.l*f.b z^3):=by
 have h:=xJa g.κ (f.a z) (f.b z) (f.c z) f.H r.l g.t (g.nz z) (s.wz z) σ.R
  (delta σ) (uif _) (by rw[r.hl];exact g.mh)
  (g.zo8 r w z hz bn) (g.zzQ z hz) (g.qPK r w z hz bn σ b m1)
 unfold OpSite
 rw[<-a,<-b,<-c,<-r.hl]
 exact h
end Square
end
namespace Square
variable {s} (g:s.Square) (r:f.Rich)
theorem xup (w:f.Wide) (z:K) (hz:z∈S) (bn:f.b z≠0)
  (σ:ubh D) (a:f.a z=D.gj 2) (b:f.H*f.b z=D.gj 1)
  (c:f.c z=D.gj 0) (m1:r.M1 z=Mi D 1) (op:OpSite σ g.κ=0):
  σ.R*g.t=delta σ*g.nz z:=by
 have ln:r.l≠0:=by intro e;exact ndomN (by rw[<-r.hl,e,mul_zero])
 have no:=uD1m g.κ _ _ _ (f.an z hz) bn ln (g.mass.wide z hz r)
 have e:=g.VcU r w z hz bn σ a b c m1
 rw[op,mul_zero] at e
 have j:=sq_eq_zero_iff.mp ((mul_eq_zero.mp e.symm).resolve_right no)
 have d:=(mul_eq_zero.mp j).resolve_left (mul_ne_zero (mul_ne_zero f.hn bn) g.tn)
 exact (eq_neg_of_add_eq_zero_left d).trans (CharTwo.neg_eq _)
theorem uBFM (z:K) (hz:z∈S):
  f.a z*part s.V (C (z^q)^4)+f.H*f.b z*(g.nz z)^2=g.t^2*f.c z:=by
 have e:=(s.eq_row z hz).1
 rw[g.dn,g.xjD] at e
 exact e
end Square
section
open ucl
section
local notation "E" =>FractionRing K[X]
theorem uArt (S:ubh D)
  (κ:K[X]) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (R T:E) (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  OpSite S κ=0:=by
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let δ:=S.p.comp (X^2)
 obtain ⟨Nr,Dr,drn,hr⟩:=IsFractionRing.div_surjective K[X] R
 obtain ⟨Nt,Dt,dtn,ht⟩:=IsFractionRing.div_surjective K[X] T
 let d:=δ*Dr*Dt
 let v:=S.R*Dr*Dt
 let r:=Nr*δ*Dt
 let t:=Nt*δ*Dr
 have nz (f:K[X]) (fn:f≠0):planeMap f≠0:=
  fun h =>fn ((IsFractionRing.injective K[X] E) (by simpa using h))
 have dnδ:δ≠0:=fun h =>S.hp ((uhb _).mp h)
 have dnDr:=nonZeroDivisors.ne_zero drn
 have dnDt:=nonZeroDivisors.ne_zero dtn
 have dn:d≠0:=mul_ne_zero (mul_ne_zero dnδ dnDr) dnDt
 have dn':=nz d dn
 have δn':=nz δ dnδ
 have Drn':=nz Dr dnDr
 have Dtn':=nz Dt dnDt
 have an':=nz a D.ucc
 have hv:planeValue S=planeMap v/planeMap d:=by
  change planeMap S.R/planeMap δ=_
  simp only[d,v,map_mul]
  field_simp
 have hR:R=planeMap r/planeMap d:=by
  rw[<- hr]
  simp only[d,r,map_mul]
  field_simp
 have hT:T=planeMap t/planeMap d:=by
  rw[<- ht]
  simp only[d,t,map_mul]
  field_simp
 have normalP:a*v^4+b*v^2*d^2+c*d^4=a*Ndom^3*r^4+a*Ndom^4*t^4:=by
  apply IsFractionRing.injective K[X] E
  simp only[map_add,map_mul,map_pow]
  rw[(unF S).1,hv,hR,hT] at normal
  simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C] at normal
  change (planeMap a*(planeMap v/planeMap d)^4+planeMap b*(planeMap v/planeMap d)^2+
   planeMap c)/planeMap a=_ at normal
  field_simp at normal
  linear_combination normal
 let Q:=Dr*Dt
 have clear:(Q^4)*(δ^2*(Ndom*(b*S.R^2+c*δ^2))+S.R^4*(a*Ndom))=
   (Ndom*r)^4*(a*1)+(Ndom*t)^4*(a*Ndom):=by
  unfold r t
  unfold d v r t at normalP
  unfold Q
  linear_combination Ndom*normalP
 have kill:=congrArg (op a κ) clear
 have flat:hasseDeriv 2 (δ^2)=0:=by rw[ulk,show δ.derivative=0 from uif _];simp
 have op1:op a κ (a*1)=0:=op_aM _ _ _ (by simpa using uku (1:K[X]))
 have dnQ:=mul_ne_zero dnDr dnDt
 rw[ukk _ _ _ _ (ufG _) (uku _),
   op_add,ukk _ _ _ _ (uc9 _) flat,
   ukk _ _ _ _ (ufG _) (uku _),op_aM _ _ _ mh,
   mul_zero,add_zero,op_add,
   ukk _ _ _ _ (ufG _) (uku _),
   ukk _ _ _ _ (ufG _) (uku _),
   op_aM _ _ _ mh,op1,mul_zero,mul_zero,zero_add] at kill
 exact (mul_eq_zero.mp ((mul_eq_zero.mp kill).resolve_left (pow_ne_zero _ dnQ))).resolve_left (pow_ne_zero _ dnδ)
end
section
theorem uAvt {F:Type*} [Field F] [CharP F 2] {a b:F} (h:a^4=b^4):a=b:=by
 have E:(a+b)^4=0:=by
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,show (2:ℕ)^2=4 from rfl,h,CharTwo.add_self_eq_zero]
 have z:a+b=0:=by by_contra n;exact pow_ne_zero 4 n E
 exact (eq_neg_of_add_eq_zero_left z).trans (CharTwo.neg_eq _)
theorem uC8G (a b c d:RatK)
  (e:a^4+planeMap Ndom*b^4=c^4+planeMap Ndom*d^4):
  a=c/\b=d:=by
 have eq:=congrArg rationalDerivative e
 have flat (t:RatK):rationalDerivative (t^4)=0:=by
  change rationalDerivative (t^(2*2))=0
  rw[pow_mul,uhJ]
 rw[ufR,ufR,flat,flat,ugO,
   ugO,flat,flat,mul_zero,add_zero,add_zero,
   zero_add,zero_add,ufU,ue4.1] at eq
 have n:planeMap (C (Ndom.coeff 1))≠0:=plane_ne (C_ne_zero.mpr ue4.2.1)
 have f:=mul_left_cancel₀ n eq
 exact ⟨uAvt (add_right_cancel (by rw[f] at e;exact e)),uAvt f⟩
namespace Square
variable {s} (g:s.Square) (r:f.Rich)
namespace Parts
variable {r} (p:Parts (s:=s) r)
def aa (z:K):=part p.A (C (z^q))
def bb (z:K):=part p.B (C (z^q))
include g
omit g in
theorem xjz (z:K):
  r.l*s.wz z=p.aa z^4+Ndom*p.bb z^4:=by
 unfold aa bb part wz zc47
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char_pow _ _ 2 2]
 unfold part
 linear_combination p.eq 0+(C (z^q))^4*p.eq 1
theorem aadv (z:K):g.t∣(p.aa z)^2:=by
 rw[aa,part,add_pow_char _ _ 2,mul_pow]
 exact dvd_add (p.adiv g 0) (dvd_mul_of_dvd_right (p.adiv g 1) _)
end Parts
theorem normalized (w:f.Wide) (z:K) (hz:z∈S) (bn:f.b z≠0)
  (σ:ubh D) (a:f.a z=D.gj 2) (b:f.H*f.b z=D.gj 1)
  (c:f.c z=D.gj 0) (m1:r.M1 z=Mi D 1) (v:zhd σ):
  planeMap (r.l*s.wz z) =
    (planeMap (g.t*r.l)*v.R)^4+planeMap Ndom*(planeMap (g.t*r.l)*v.T)^4:=by
 have normal:=v.input.norm
 have pn:=uArt σ g.κ g.mh _ _ normal
 have e:=g.xup r w z hz bn σ a b c m1 pn
 have dn:delta σ≠0:=fun h =>σ.hp ((uhb _).mp h)
 have vn:planeValue σ=planeMap (g.nz z)/planeMap g.t:=by
  change planeMap σ.R/planeMap (delta σ)=_
  apply (div_eq_div_iff (plane_ne dn) (plane_ne g.tn)).mpr
  rw[<-map_mul,e,mul_comm,map_mul]
 rw[(unF σ).1,vn] at normal
 simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C] at normal
 rw[<-a,<-b,<-c] at normal
 have an:=plane_ne (f.an z hz)
 have tn:=plane_ne g.tn
 have hn:=plane_ne f.hn
 have row:=congrArg planeMap (g.zzQ z hz)
 simp only[map_add,map_mul,map_pow] at row
 rw[<-r.hl] at normal
 simp only[map_mul] at normal
 rw[<-r.hl,map_mul,map_mul,map_mul]
 field_simp[tn,an] at normal
 apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hn) an)
 linear_combination -planeMap r.l*row+planeMap r.l*normal
end Square
end
namespace Square
section
variable {s} (g:s.Square) (r:f.Rich)
structure ws3 where
 p:Parts (s:=s) r
 κ:ℕ
 rows:∀z∈S,∃D:ubN,∃σ:ubh D,∃v:zhd σ,
   cost D=κ/\f.a z=D.gj 2/\f.H*f.b z=D.gj 1/\f.c z=D.gj 0/\r.l.natDegree=D.n0+D.n1/\f.roots52.natDegree=D.n3/\
   planeMap (p.aa z)=planeMap (g.t*r.l)*v.R/\
   planeMap (p.bb z)=planeMap (g.t*r.l)*v.T
theorem xzb (wide:f.Wide) (h:f.urN) (hq:q=1\/q=2) (hs:2<= S.card):
  ∃r:f.Rich,Nonempty (g.ws3 r):=by
 obtain ⟨_,_,r,κ,w⟩:=h
 have bn (z:K) (hz:z∈S):f.b z≠0:=by
  obtain ⟨D,σ,inp,_,_,b,_⟩:=w z hz
  intro x
  exact inp.nonzero (by rw[<-b,x,mul_zero])
 obtain ⟨x,hx,y,hy,ne⟩:=Finset.one_lt_card.mp hs
 obtain ⟨p⟩:=g.parts r (g.qhr r wide hq hx hy (bn x hx) (bn y hy) ne)
 refine ⟨r,⟨⟨p,κ,?_⟩⟩⟩
 intro z hz
 obtain ⟨D,σ,inp,ke,a,b,c,m,ld,n3,_⟩:=w z hz
 obtain ⟨v⟩:=uAzd inp
 have n:=g.normalized r wide z hz (bn z hz) σ a b c m v
 rw[p.xjz,map_add,map_pow,map_mul,map_pow] at n
 exact ⟨D,σ,v,ke,a,b,c,ld,n3,uC8G _ _ _ _ n⟩
namespace ws3
variable {g r} (l:g.ws3 r)
theorem ln:r.l≠0:=by intro z;exact ndomN (by rw[<-r.hl,z,mul_zero])
include l
def cap:=l.κ+r.l.natDegree
theorem limits (z:K) (hz:z∈S):
  (f.a z).natDegree<= l.cap/\(f.b z).natDegree<= l.cap:=by
 obtain ⟨D,σ,v,ke,a,b,_,ld,_⟩:=l.rows z hz
 have hn:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn (ln (r:=r)),udu] at hn
 have bn:=right_ne_zero_of_mul (show f.H*f.b z≠0 by rw[b];exact v.input.bn)
 have bd:=congrArg natDegree b
 rw[natDegree_mul f.hn bn] at bd
 obtain ⟨ta,tb,_⟩:=degABC D
 unfold wY at tb
 unfold cap
 rw[a]
 omega
theorem bbn (z:K) (hz:z∈S):l.p.bb z≠0:=by
 obtain ⟨D,σ,v,_,_,_,_,_,_,_,b⟩:=l.rows z hz
 intro h
 have n:=mul_ne_zero (plane_ne (mul_ne_zero g.tn (ln (r:=r)))) v.input.Tn
 exact n (by rw[<-b,h,map_zero])
theorem bd (i:Fin 2):(l.p.B i).natDegree<=172800:=by
 by_cases n:l.p.B i=0
 ·simp[n]
 have a:=l.p.zF5 g i n
 have b:=g.XoA
 omega
theorem ratio (z:K) {D:ubN} {σ:ubh D} (v:zhd σ)
  (a:planeMap (l.p.aa z)=planeMap (g.t*r.l)*v.R)
  (b:planeMap (l.p.bb z)=planeMap (g.t*r.l)*v.T):
  l.p.aa z*v.B.den=l.p.bb z*v.A.secondG v.B:=by
 apply IsFractionRing.injective K[X] RatK
 rw[map_mul,map_mul,a,b]
 have er:=v.data.R_eq
 have et:=v.data.T_eq
 change planeMap (g.t*r.l)*v.R*planeMap v.B.den =
   planeMap (g.t*r.l)*v.T*planeMap (v.A.secondG v.B)
 linear_combination planeMap (g.t*r.l)*planeMap v.B.den*er-
  planeMap (g.t*r.l)*planeMap (v.A.secondG v.B)*et
theorem basis (z:K) (hz:z∈S) {D:ubN} {σ:ubh D} (v:zhd σ)
  (a:planeMap (l.p.aa z)=planeMap (g.t*r.l)*v.R)
  (b:planeMap (l.p.bb z)=planeMap (g.t*r.l)*v.T):
  ∃m:Fin 2-> K[X],(∀i,l.p.A i=v.A.secondG v.B*m i)/\
   (∀i,l.p.B i=v.B.den*m i)/\(∀i,(m i).natDegree<=172800):=by
 let G:=v.A.secondG v.B
 let e:=v.B.den
 have eq:=l.ratio z v a b
 have eqi (i:Fin 2):l.p.A i*e=l.p.B i*G:=by
  have H:l.p.A i*l.p.bb z=l.p.B i*l.p.aa z:=by
   unfold Parts.aa Parts.bb part
   linear_combination l.p.qcs g i 0+C (z^q)*l.p.qcs g i 1
  apply mul_right_cancel₀ (l.bbn z hz)
  change l.p.aa z*e=l.p.bb z*G at eq
  linear_combination e*H+l.p.B i*eq
 have dv (i:Fin 2):e∣l.p.B i:=by
  apply (v.A.u8l v.B).symm.dvd_of_dvd_mul_right
  exact ⟨l.p.A i,by rw[<-eqi,mul_comm]⟩
 choose m hm using dv
 refine ⟨m,?_,hm,?_⟩
 ·intro i
  apply mul_right_cancel₀ v.B.den_ne
  rw[eqi,hm]
  unfold e G
  ring
 ·intro i
  by_cases h:m i=0
  ·simp[h]
  have d:=l.bd i
  rw[hm,natDegree_mul v.B.den_ne h] at d
  omega
end ws3
end
section
variable {s} {g:s.Square} {r:f.Rich} (l:g.ws3 r)
section
def zmr (f:ubr S q):ℕ:=S.sup fun z =>(f.a z).natDegree-(denominator (f.a z)).natDegree
structure Frame where
 G:K[X]
 e:K[X]
 m:Fin 2-> K[X]
 mdeg:∀ i,(m i).natDegree<=172800
 ac:∀ i,l.p.A i=G*m i
 bc:∀ i,l.p.B i=e*m i
 gn:G≠0
 en:e≠0
 gd:G.natDegree=524288+e.natDegree
 yn:G^4+Ndom*e^4≠0
 volume:∃ z∈S,3*(G^4+Ndom*e^4).natDegree+1048576+
  2*(part m (C (z^q))).natDegree<=174500+2*g.t.natDegree/\
  (12*l.cap+4*zmr f+6*(G^4+Ndom*e^4).natDegree+4194304+
  8*(part m (C (z^q))).natDegree<=4194303+8*g.t.natDegree+8*f.roots52.natDegree\/
    8*l.cap+6*zmr f+6*(part m (C (z^q))).natDegree+8*(G^4+Ndom*e^4).natDegree+1<=
      6*g.t.natDegree+6*f.roots52.natDegree)
namespace Frame
variable {l} (j:Frame l)
def ys:=j.G^4+Ndom*j.e^4
def mz (z:K):=part j.m (C (z^q))
theorem az (z:K):l.p.aa z=j.G*j.mz z:=by
 unfold Parts.aa mz part
 rw[j.ac,j.ac];ring
theorem bz (z:K):l.p.bb z=j.e*j.mz z:=by
 unfold Parts.bb mz part
 rw[j.bc,j.bc];ring
theorem xIQ (z:K) (hz:z∈S):j.mz z≠0:=by
 intro n
 exact l.bbn z hz (by rw[j.bz,n,mul_zero])
theorem Fv9 (z:K):(j.mz z).natDegree<=172800:=by
 simpa only [mz,pow_one] using part_deg j.mdeg (z^q) 1
theorem mw (z:K):
  r.l*s.wz z=j.ys*(j.mz z)^4:=by
 rw[l.p.xjz,j.az,j.bz,ys,mul_pow,mul_pow];ring
theorem ed (hs:S.Nonempty):j.e.natDegree<=172800:=by
 obtain ⟨z,hz⟩:=hs
 have b:(l.p.bb z).natDegree<=172800:=by
  simpa only [Parts.bb,pow_one] using part_deg l.bd (z^q) 1
 rw[j.bz,natDegree_mul j.en (j.xIQ z hz)] at b
 omega
theorem ybound:j.ys.natDegree<=164800:=by
 obtain ⟨_,_,cap,_⟩:=j.volume
 have td:=g.XoA
 unfold ys
 omega
theorem rescale (z:K) (hz:z∈S) {D:ubN} {σ:ubh D} (v:zhd σ)
  (a:planeMap (l.p.aa z)=planeMap (g.t*r.l)*v.R)
  (b:planeMap (l.p.bb z)=planeMap (g.t*r.l)*v.T):
  ∃P:K[X],P≠0/\j.G=v.A.secondG v.B*P/\j.e=v.B.den*P/\
    planeMap (P*j.mz z)=planeMap (g.t*r.l)*v.data.direction:=by
 have rel:=l.ratio z v a b
 rw[j.az,j.bz,mul_right_comm,mul_right_comm j.e] at rel
 have n:=j.xIQ z hz
 have eq:=mul_right_cancel₀ n rel
 have dv:v.B.den∣j.e:=by
  apply (v.A.u8l v.B).symm.dvd_of_dvd_mul_right
  exact ⟨j.G,by rw[<-eq,mul_comm]⟩
 obtain ⟨P,ep⟩:=dv
 have pn:P≠0:=by intro n;exact j.en (by rw[ep,n,mul_zero])
 refine ⟨P,pn,?_,ep,?_⟩
 ·rw[ep] at eq
  apply mul_right_cancel₀ v.B.den_ne
  linear_combination eq
 ·rw[j.bz,ep,map_mul,map_mul] at b
  have e:=v.data.T_eq
  rw[map_mul]
  apply mul_left_cancel₀ (plane_ne v.B.den_ne)
  linear_combination b+planeMap (g.t*r.l)*e
end Frame
end
section
private theorem uBk3 {F:Type*} [Field F] [CharP F 2] (a:F[X]) (an:a≠0):
  (denominator a).natDegree<= a.natDegree:=by
 let h:=EuclideanDomain.gcd a a.derivative
 have dvd:h∣a:=EuclideanDomain.gcd_dvd_left _ _
 have he:h*denominator a=a:=EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_ne_zero an dvd) dvd
 exact natDegree_le_of_dvd ⟨h,by rw[mul_comm];exact he.symm⟩ an
theorem frame (hs:S.Nonempty):Nonempty (Frame l):=by
 obtain ⟨z,hz,sup⟩:=Finset.exists_mem_eq_sup S hs (fun z=>(f.a z).natDegree-(denominator (f.a z)).natDegree)
 obtain ⟨D,σ,v,ke,ae,_,_,ld,n3,a,b⟩:=l.rows z hz
 obtain ⟨m,ma,mb,md⟩:=l.basis z hz v a b
 let G:=v.A.secondG v.B
 let e:=v.B.den
 let t:=part m (C (z^q))
 have gn:G≠0:=v.data.secondG_ne
 have en:e≠0:=v.B.den_ne
 have gd:G.natDegree=524288+e.natDegree:=
  (v.A.uln v.B v.input.bn v.input.width).2
 have aa:l.p.aa z=G*t:=by unfold Parts.aa t part;rw[ma,ma];unfold G;ring
 have bb:l.p.bb z=e*t:=by unfold Parts.bb t part;rw[mb,mb];unfold e;ring
 have tn:t≠0:=by intro h;exact l.bbn z hz (by rw[bb,h,mul_zero])
 have ye:G^4+Ndom*e^4=(C v.A.gamma)^4*alphaY (C v.A.eta) v.B.num e:=by
  have d:Ndom*e^4=(C v.A.gamma)^4*alphaY (C v.A.eta) v.B.num e+G^4:=v.B.locator
  rw[d,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 have cy:=pow_ne_zero 4 (C_ne_zero.mpr v.A.gamma_ne)
 have yn:=(uic (c:=C v.A.eta) v.B.coprime).ne_zero
 have nt:G^4+Ndom*e^4≠0:=by rw[ye];exact mul_ne_zero cy yn
 refine ⟨⟨G,e,m,md,ma,mb,gn,en,gd,nt,z,hz,?_⟩⟩
 have deg:=congrArg spatialDegree a
 have ln:=ws3.ln (r:=r)
 rw[uc8 (plane_ne (mul_ne_zero g.tn ln)) v.data.R_ne,
   spatialDegree_algebraMap,spatialDegree_algebraMap,aa,natDegree_mul gn tn,
   natDegree_mul g.tn ln,gd,ld] at deg
 rw[ye,natDegree_mul cy yn,natDegree_pow,natDegree_C]
 have v0:=v.volume
 have v1:=v.joint
 have dd:=uBk3 (D.gj 2) D.ucc
 have top:zmr f=(D.gj 2).natDegree-(denominator (D.gj 2)).natDegree:=by
  exact sup.trans (congrArg (fun a:K[X]=>a.natDegree-(denominator a).natDegree) ae)
 rw[top]
 unfold t at deg
 unfold e at deg
 have eq:l.cap=cost D+(D.n0+D.n1):=by unfold ws3.cap;rw[ld,ke]
 have hw:=D.hWF_lo
 unfold cost wY at eq
 unfold wY at hw
 clear*-v0 v1 deg dd eq hw n3
 constructor<;>omega
end
end
end Square
end
end udK
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "ext" =>extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
noncomputable def lift47:K[X]→+* EL:=(extend (algebraMap K L)).comp planeMap
theorem uA2z:Function.Injective lift47:=
 (ext).injective.comp (IsFractionRing.injective K[X] E)
theorem uqI {p:K[X]} (pn:p≠0):lift47 p≠0:=by
 intro t
 exact pn (uA2z (t.trans (map_zero lift47).symm))
theorem VE2 (p:K[X]) (pn:p≠0):
  spatialDegree (lift47 p)=(p.natDegree:ℤ):=by
 change spatialDegree (ext (planeMap p))=_
 rw[uec _ _ (plane_ne pn),spatialDegree_algebraMap]
theorem FPg (x:L) (p:K[X]):
  ord x (lift47 p)=(rootMultiplicity x (p.map (algebraMap K L)):ℤ):=by
 change ord x (ext (planeMap p))=_
 rw[extend_algebraMap,ord_algebraMap]
theorem u3h.mult {P:EL} {F G:K[X]} (p:u3h F P)
  (fn:F≠0) (gn:G≠0):u3h (F*G) P:=by
 refine ⟨p.1,?_⟩
 intro n
 obtain ⟨A,h⟩:=p.2 n
 refine ⟨A,fun S hs =>(h S hs).trans_le (Finset.sum_le_sum ?_)⟩
 intro x _
 unfold u5S
 have a:ord x (lift47 (F*G))=0-> ord x (lift47 F)=0:=by
  rw[map_mul,ord_mul x (uqI fn) (uqI gn),FPg,FPg]
  omega
 change (if ord x (lift47 F)=0 then _ else _)<=(if ord x (lift47 (F*G))=0 then _ else _)
 split_ifs with h1 h2 h3
 ·exact le_rfl
 ·exact (neg_nonpos.mpr (abs_nonneg _)).trans (le_max_left _ _)
 ·exact (h1 (a h3)).elim
 ·exact le_rfl
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
local notation "L₀" =>AlgebraicClosure K
local notation "ι₀" =>algebraMap K L₀
def u5Q (p:K[X]):Finset L₀:=(p.map ι₀).roots.toFinset
theorem uAlS (p:K[X]):(u5Q p).card<= p.natDegree:=by
 apply (Multiset.toFinset_card_le _).trans
 exact (card_roots' _).trans (natDegree_map ι₀).le
namespace ueG
variable {u:K-> K[X]} {i:ℕ} {T:Finset K}
theorem uDKr (hu:ueG S i u) (sub:T⊆S) (n:∃z∈S,u z≠0):
  ∃ U⊆T,T.card<= U.card+i/\∀z∈U,u z≠0:=by
 let V:=T.filter (fun z =>u z=0)
 have bd:V.card<= i:=by
  by_contra! h
  obtain ⟨z,hz,nz⟩:=n
  have vs:V⊆S:=(Finset.filter_subset _ _).trans sub
  apply nz
  rw[hu.interpolate vs h z hz]
  exact Finset.sum_eq_zero fun w hw =>by rw[(Finset.mem_filter.mp hw).2,mul_zero]
 refine ⟨T\V,Finset.sdiff_subset,Finset.card_le_card_sdiff_add_card.trans
    (Nat.add_le_add_left bd _),?_⟩
 intro z hz n0
 exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1,n0⟩)
theorem uAlf (hu:ueG S i u) (sub:T⊆S) (ne:T.Nonempty):
  ∃ U⊆T,T.card<= U.card+i/\∀z∈U,∀w∈U,(u z).natDegree=(u w).natDegree:=by
 obtain ⟨z,hz,mx⟩:=Finset.exists_max_image T (fun z =>(u z).natDegree) ne
 let V:=T.filter (fun w =>(u w).natDegree<(u z).natDegree)
 have bd:V.card<= i:=by
  by_contra! h
  have vs:V⊆S:=(Finset.filter_subset _ _).trans sub
  have k:(u z).natDegree<=(u z).natDegree-1:=by
   conv_lhs =>rw[hu.interpolate vs h z (sub hz)]
   apply natDegree_sum_le_of_forall_le
   intro w hw
   apply natDegree_mul_le.trans
   rw[natDegree_C,zero_add]
   exact Nat.le_sub_one_of_lt (Finset.mem_filter.mp hw).2
  obtain ⟨w,hw⟩:=Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le i) h)
  have:=(Finset.mem_filter.mp hw).2
  omega
 have eq (w:K) (hw:w∈T\V):(u w).natDegree=(u z).natDegree:=by
  obtain ⟨hw,n⟩:=Finset.mem_sdiff.mp hw
  exact le_antisymm (mx w hw) (le_of_not_gt fun t=>n (Finset.mem_filter.mpr ⟨hw,t⟩))
 exact ⟨T\V,Finset.sdiff_subset,Finset.card_le_card_sdiff_add_card.trans
   (Nat.add_le_add_left bd _),fun w hw t ht =>(eq w hw).trans (eq t ht).symm⟩
theorem VTy (hu:ueG S i u) (sub:T⊆S) (ne:T.Nonempty)
  (n:∀z∈T,u z≠0) (p:K[X]):
  ∃ U⊆T,T.card<= U.card+p.natDegree*i/\∀z∈U,∀w∈U,∀x∈u5Q p,
   rootMultiplicity x ((u z).map ι₀)=rootMultiplicity x ((u w).map ι₀):=by
 let d (x:L₀) (z:K):=rootMultiplicity x ((u z).map ι₀)
 choose h hmem hmin using fun x:L₀ =>Finset.exists_min_image T (d x) ne
 let V (x:L₀):=T.filter fun z =>d x (h x)<d x z
 have bd (x:L₀):(V x).card<= i:=by
  by_contra! m
  have vs:V x⊆S:=(Finset.filter_subset _ _).trans sub
  have k:d x (h x)+1<= d x (h x):=by
   apply (le_rootMultiplicity_iff (map_ne_zero (n _ (hmem x)))).mpr
   conv_rhs =>rw[hu.interpolate vs m _ (sub (hmem x)),Polynomial.map_sum]
   apply Finset.dvd_sum
   intro z hz
   rw[Polynomial.map_mul]
   exact dvd_mul_of_dvd_right ((le_rootMultiplicity_iff
    (map_ne_zero (n _ (Finset.mem_filter.mp hz).1))).mp (Finset.mem_filter.mp hz).2) _
  omega
 let A:=(u5Q p).biUnion V
 have cap:A.card<= p.natDegree*i:=by
  apply Finset.card_biUnion_le.trans
  have b:=Finset.sum_le_card_nsmul (u5Q p) (fun x=>(V x).card) i (fun x _ =>bd x)
  exact b.trans (Nat.mul_le_mul_right _ (uAlS p))
 have eq (w:K) (hw:w∈T\A) (x:L₀) (hx:x∈u5Q p):d x w=d x (h x):=by
  obtain ⟨hw,hn⟩:=Finset.mem_sdiff.mp hw
  exact le_antisymm (le_of_not_gt (fun t =>hn (Finset.mem_biUnion.mpr
   ⟨x,hx,Finset.mem_filter.mpr ⟨hw,t⟩⟩))) (hmin x w hw)
 exact ⟨T\A,Finset.sdiff_subset,Finset.card_le_card_sdiff_add_card.trans
  (Nat.add_le_add_left cap _),fun z hz w hw x hx =>(eq z hz x hx).trans (eq w hw x hx).symm⟩
end ueG
end udK
end
end ubr
end
section
set_option maxHeartbeats 350000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
open ucl
namespace Square.Frame
local notation "L₀" =>AlgebraicClosure K
local notation "EL" =>FractionRing L₀[X]
variable {s} {g:s.Square} {r:f.Rich} {l:g.ws3 r} (j:Frame l)
def num (z:K):=zwd (f.a z) (f.H*f.b z) j.G j.e f.H g.t (j.mz z)
def den (z:K):=zkt (f.a z) (f.H*f.b z) j.G j.e g.t
def pi (z:K):EL:=ucl.lift47 (j.num z)/ucl.lift47 (j.den z)
theorem weight (z:K) (hz:z∈S):
  j.den z≠0/\u3h j.G (j.pi z)/\∃v:RatK,planeMap (j.num z)=v^4*planeMap (j.den z):=by
 obtain ⟨D,σ,v,_,ha,hb,_,_,_,a,b⟩:=l.rows z hz
 obtain ⟨P,pn,g0,e0,pm⟩:=j.rescale z hz v a b
 have wh:=uDA0 v.data v.input pn g0 e0 r.hl g.tn pm
 rw[<-ha,<-hb] at wh
 have dn:j.den z≠0:=wh.1
 have pe:j.pi z=(rho v.data)^4:=
  (div_eq_iff (uqI dn)).mpr wh.2
 refine ⟨dn,?_,?_⟩
 ·rw[pe,g0]
  exact (uCHr v.data v.input v.variation).mult v.data.secondG_ne pn
 ·have eq:=wh.2
  rw[uBEx,<-map_pow,<-map_mul] at eq
  exact ⟨_,(extend (algebraMap K L₀)).injective eq⟩
theorem qmN (z:K) (hz:z∈S):j.num z≠0:=by
 intro t
 exact (j.weight z hz).2.1.1 (by rw[pi,t,map_zero,zero_div])
theorem den_ne (z:K) (hz:z∈S):j.den z≠0:=(j.weight z hz).1
theorem param (h:f.urN) (hq:q=1\/q=2):
  ueG S 344 j.num/\ueG S 344 j.den:=by
 have a:=h.1
 have b:=h.2.1
 have m:ueG S q j.mz:=by
  have d:=(ueG.const (S:=S) (j.m 0)).add
    ((ueG.scalar q).mul (ueG.const (j.m 1)))
  rw[Nat.add_zero,Nat.zero_max] at d
  exact d
 have dx:=(a.mul b).deriv
 have d:=(((ueG.const (j.e^4)).mul dx).mul (ueG.const (Ndom^2))).add
    ((ueG.const (j.G^4)).mul ((a.mul b).mul (ueG.const Ndom)).deriv)
 have dn:=(d.pow 2).mul (ueG.const (g.t^4))
 have nw:=((((ueG.const ((C (Ndom.coeff 1))^2)).mul (a.pow 4)).mul
   (ueG.const (j.G^8))).mul (ueG.const (f.H^4))).mul (m.pow 4)
 have nr:=((dx.mul d).mul (ueG.const (Ndom^2))).mul (ueG.const (g.t^4))
 have nn:=(ueG.const (j.e^4)).mul (nw.add nr)
 exact ⟨nn.mono (by omega),dn.mono (by decide)⟩
end Square.Frame
end udK
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthGQuot47
end
section
section UnitGroupOfFourthGClose47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 350000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
open ucl
local notation "L₀" =>AlgebraicClosure K
local notation "ι₀" =>algebraMap K L₀
theorem uAjH {a b:K[X]} {x:L₀}
  (eq:rootMultiplicity x (a.map ι₀)=rootMultiplicity x (b.map ι₀)):
  ord x (ucl.lift47 a)=ord x (ucl.lift47 b):=by
 rw[FPg,FPg,eq]
theorem uBjM {P Q:K->K[X]} {G:K[X]}
  (hs:10000000000<= S.card) (gd:G.natDegree<=714480)
  (pn: ∀z∈S,P z≠0) (qn: ∀z∈S,Q z≠0)
  (par:ueG S 344 P) (qar:ueG S 344 Q)
  (pr: ∀z∈S,u3h G (ucl.lift47 (P z)/ucl.lift47 (Q z))):
  ∃ U⊆S,9000000000<= U.card/\∀z∈U,∀w∈U,P z*Q w=P w*Q z:=by
 by_cases n: ∃z∈S,P z+Q z≠0
 swap
 ·push Not at n
  refine ⟨S,Finset.Subset.rfl,by omega,?_⟩
  intro z hz w hw
  have e (x:K) (h:x∈S):P x=Q x:=add_right_cancel ((n x h).trans (CharTwo.add_self_eq_zero _).symm)
  rw[e z hz,e w hw,mul_comm]
 have sum:ueG S 344 (fun z=>P z+Q z):=par.add qar
 obtain ⟨A,asub,ad,an⟩:=sum.uDKr (T:=S) Finset.Subset.rfl n
 obtain ⟨B,ba,bd,be⟩:=par.uAlf asub (Finset.card_pos.mp (by omega))
 have bs:=ba.trans asub
 obtain ⟨D,db,dd,de⟩:=qar.uAlf bs (Finset.card_pos.mp (by omega))
 have ds:=db.trans bs
 obtain ⟨E,ed,eh,ep⟩:=par.VTy ds (Finset.card_pos.mp (by omega)) (fun z h=>pn z (ds h)) G
 have es:=ed.trans ds
 obtain ⟨F,fe,fh,fq⟩:=qar.VTy es (Finset.card_pos.mp (by omega)) (fun z h=>qn z (es h)) G
 have fa:=fe.trans (ed.trans (db.trans ba))
 obtain ⟨U,uf,uh,us⟩:=sum.VTy (fa.trans asub) (Finset.card_pos.mp (by omega))
  (fun z h=>an z (fa h)) G
 have ua:=uf.trans fa
 have sub:=ua.trans asub
 have ue:=uf.trans fe
 have ud:=ue.trans ed
 have ub:=ud.trans db
 refine ⟨U,sub,by omega,?_⟩
 have plus (z:K) (hz:z∈U):ucl.lift47 (P z)/ucl.lift47 (Q z)+1=ucl.lift47 (P z+Q z)/ucl.lift47 (Q z):=by
  rw[map_add,add_div,div_self (uqI (qn z (sub hz)))]
 have non (z:K) (hz:z∈U):ucl.lift47 (P z)/ucl.lift47 (Q z)+1≠0:=by
  rw[plus z hz]
  exact div_ne_zero (uqI (an z (ua hz))) (uqI (qn z (sub hz)))
 intro z hz w hw
 have pz:=pn z (sub hz)
 have qz:=qn z (sub hz)
 have pw:=pn w (sub hw)
 have qw:=qn w (sub hw)
 apply uA2z
 rw[map_mul,map_mul]
 apply (div_eq_div_iff (uqI qz) (uqI qw)).mp
 apply uCHn (pr z (sub hz)) (pr w (sub hw))
 ·rw[ufz (uqI pz) (uqI qz),
    ufz (uqI pw) (uqI qw),VE2 _ pz,VE2 _ qz,
    VE2 _ pw,VE2 _ qw,be z (ub hz) w (ub hw),de z (ud hz) w (ud hw)]
 ·exact iff_of_false (non z hz) (non w hw)
 ·intro x nx
  change ord x (ucl.lift47 G)≠0 at nx
  have rx:x∈u5Q G:=by
   apply Multiset.mem_toFinset.mpr
   by_contra notin
   apply nx
   rw[FPg,<-count_roots,Multiset.count_eq_zero.mpr notin,Int.natCast_zero]
  rw[plus z hz,plus w hw,ord_div _ (uqI pz) (uqI qz),
    ord_div _ (uqI pw) (uqI qw),ord_div _ (uqI (an z (ua hz))) (uqI qz),
    ord_div _ (uqI (an w (ua hw))) (uqI qw),
    uAjH (ep z (ue hz) w (ue hw) x rx),uAjH (fq z (uf hz) w (uf hw) x rx),
    uAjH (us z hz w hw x rx)]
  exact ⟨rfl,rfl⟩
end udK
end
end ubr
end
section
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
open ucl
namespace Square.Frame
local notation "L₀" =>AlgebraicClosure K
local notation "EL" =>FractionRing L₀[X]
variable {s} {g:s.Square} {r:f.Rich} {l:g.ws3 r} (j:Frame l)
private theorem uBFc {p q:K[X]} {v:RatK}
  (eq:planeMap p=v^4*planeMap q):
  ∃a b:K[X],b≠0/\p*b^4=a^4*q:=by
 obtain ⟨a,b,n,vb⟩:=IsFractionRing.div_surjective K[X] v
 have bn:=nonZeroDivisors.ne_zero n
 refine ⟨a,b,bn,?_⟩
 apply IsFractionRing.injective K[X] RatK
 change planeMap _=planeMap _
 change planeMap a/planeMap b=v at vb
 rw[map_mul,map_mul,map_pow,map_pow,eq,<-vb,div_pow]
 field_simp[plane_ne bn]
private theorem uD1c {G e p q:K[X]} {v:RatK}
  (gn:G≠0) (en:e≠0) (qn:q≠0) (eq:planeMap p=v^4*planeMap q):
  (G^4+Ndom*e^4)*p+Ndom*e^4*q≠0:=by
 obtain ⟨a,b,bn,f⟩:=uBFc eq
 intro u
 have y:G^4*a^4+Ndom*e^4*(a^4+b^4)=0:=by
  apply mul_right_cancel₀ qn
  rw[zero_mul]
  linear_combination b^4*u-(G^4+Ndom*e^4)*f
 have d:=congrArg derivative y
 simp only[derivative_add,derivative_mul,ufG,zero_mul,mul_zero,
  zero_add,add_zero,derivative_zero] at d
 have dn:Ndom.derivative≠0:=by
  rw[ue4.1];exact C_ne_zero.mpr ue4.2.1
 have h:=(mul_eq_zero.mp d).resolve_left (mul_ne_zero dn (pow_ne_zero _ en))
 rw[h,mul_zero,add_zero] at y
 have a0:=(mul_eq_zero.mp y).resolve_left (pow_ne_zero 4 gn)
 rw[a0,zero_add] at h
 exact pow_ne_zero 4 bn h
def test (w:K):=j.ys*j.num w+Ndom*j.e^4*j.den w
def jKj (w:K):=j.test w*j.ys*Ndom*f.H*g.t^4
theorem jtf (w:K) (hw:w∈S):j.test w≠0:=by
 obtain ⟨qn,_,v,eq⟩:=j.weight w hw
 exact uD1c j.gn j.en qn eq
theorem VBh (w:K) (hw:w∈S):j.jKj w≠0:=by
 exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (j.jtf w hw) j.yn)
   ndomN) f.hn) (pow_ne_zero 4 g.tn)
theorem cross (h:f.urN) (hq:q=1\/q=2) (hs:10000000000<= S.card):
  ∃ U⊆S,9000000000<= U.card/\∀z∈U,∀w∈U,j.num z*j.den w=j.num w*j.den z:=by
 have ed:=j.ed (Finset.card_pos.mp (by omega))
 have gd:=j.gd
 obtain ⟨pn,qn⟩:=j.param h hq
 exact uBjM hs (G:=j.G) (by omega) j.qmN j.den_ne pn qn
  (fun z hz=>(j.weight z hz).2.1)
end Square.Frame
end udK
end
end ubr
end
section
set_option maxHeartbeats 350000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
open ucl
theorem VZi (a b G e:K[X]):
  zcQ a b G e=Ndom*(G^4+Ndom*e^4)*(a*b).derivative+Ndom.derivative*G^4*a*b:=by
 unfold zcQ
 rw[derivative_mul (f:=a*b)]
 ring
private theorem uBFX {a d A:K[X]} (f0:d*A=a)
  (gd:d*A.derivative=a.derivative) (b G e:K[X]):
  zcQ a b G e=d*zcQ A b G e:=by
 rw[VZi,VZi,derivative_mul,derivative_mul]
 rw[<-gd,<-f0]
 ring
private theorem uDiM (a b G e h t m:K[X]) {d A:K[X]}
  (f0:d*A=a) (gd:d*A.derivative=a.derivative):
  d^2*A∣(G^4+Ndom*e^4)*zwd a b G e h t m+Ndom*e^4*zkt a b G e t:=by
 let y:=G^4+Ndom*e^4
 let r:=zcQ a b G e
 have adj:y*(a*b).derivative*Ndom+r=Ndom.derivative*G^4*a*b:=by
  have u:r=Ndom*y*(a*b).derivative+Ndom.derivative*G^4*a*b:=VZi a b G e
  rw[u,<-add_assoc,show y*(a*b).derivative*Ndom=Ndom*y*(a*b).derivative by ring,
   CharTwo.add_self_eq_zero,zero_add]
 let m0:=(C (Ndom.coeff 1))^2*G^8*h^4*m^4
 have fact:y*zwd a b G e h t m+Ndom*e^4*zkt a b G e t=
   e^4*(y*a^4*m0+r*Ndom*t^4*(Ndom.derivative*G^4*a*b)):=by
  rw[<-adj]
  unfold r m0 zwd zkt
  ring
 change d^2*A∣y*zwd a b G e h t m+Ndom*e^4*zkt a b G e t
 rw[fact]
 have rd:r=d*zcQ A b G e:=uBFX f0 gd _ _ _
 rw[rd,<-f0]
 exact ⟨e^4*(y*d^2*A^3*m0+zcQ A b G e*Ndom*t^4*(Ndom.derivative*G^4*b)),by ring⟩
private theorem uDiP (a b G e h t m p q:K[X]) {d A:K[X]}
  (dn:d≠0) (f0:d*A=a) (gd:d*A.derivative=a.derivative)
  (eq:zwd a b G e h t m*q=p*zkt a b G e t):
  A∣((G^4+Ndom*e^4)*p+Ndom*e^4*q)*zcQ A b G e^2*t^4:=by
 obtain ⟨k,ke⟩:=uDiM a b G e h t m f0 gd
 have factor:zkt a b G e t=d^2*zcQ A b G e^2*t^4:=by
  rw[zkt,uBFX f0 gd,mul_pow]
 refine ⟨k*q,?_⟩
 apply mul_left_cancel₀ (pow_ne_zero 2 dn)
 rw[factor] at eq ke
 linear_combination q*ke-(G^4+Ndom*e^4)*eq
theorem uAcs {F:Type*} [Field F] [CharP F 2] (a:F[X]) (an:a≠0):
  ∃d:F[X],d≠0/\d*denominator a=a/\d*(denominator a).derivative=a.derivative:=by
 let d:=EuclideanDomain.gcd a a.derivative
 have da:d∣a:=EuclideanDomain.gcd_dvd_left _ _
 have dn:=ne_zero_of_dvd_ne_zero an da
 have f0:d*denominator a=a:=EuclideanDomain.mul_div_cancel' dn da
 obtain ⟨an0,rel⟩:=uta a an
 refine ⟨d,dn,f0,?_⟩
 apply mul_left_cancel₀ an0
 calc
  _=(denominator a).derivative*(d*denominator a):=by ring
  _=_:=by rw[f0,rel]
private theorem uDiN (A b G e t u:K[X]) (cp:IsCoprime A A.derivative)
  (tr:A∣u*zcQ A b G e^2*t^4):
  A∣u*(G^4+Ndom*e^4)*Ndom*t^2*b:=by
 have sq:Squarefree A:=(show A.Separable from cp).squarefree
 let y:=G^4+Ndom*e^4
 have dv:A∣u*t^2*zcQ A b G e:=by
  apply (sq.dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[show (u*t^2*zcQ A b G e)^2=u*zcQ A b G e^2*t^4*u by ring]
  exact dvd_mul_of_dvd_left tr _
 rw[VZi,derivative_mul] at dv
 apply cp.dvd_of_dvd_mul_right
 change A∣u*y*Ndom*t^2*b*A.derivative
 have tmp:A∣u*t^2*(Ndom*y*(A*b.derivative)+Ndom.derivative*G^4*A*b):=
  ⟨u*t^2*(Ndom*y*b.derivative+Ndom.derivative*G^4*b),by ring⟩
 have d0:=dvd_sub dv tmp
 rw[show u*t^2*(Ndom*(G^4+Ndom*e^4)*(A.derivative*b+A*b.derivative)+Ndom.derivative*G^4*A*b)-
     u*t^2*(Ndom*y*(A*b.derivative)+Ndom.derivative*G^4*A*b)=u*y*Ndom*t^2*b*A.derivative
   by unfold y;ring] at d0
 exact d0
theorem uDiO (a b G e h t m p q:K[X]) (an:a≠0)
  (eq:zwd a b G e h t m*q=p*zkt a b G e t):
  denominator a∣((G^4+Ndom*e^4)*p+Ndom*e^4*q)*(G^4+Ndom*e^4)*Ndom*t^2*b:=by
 obtain ⟨d,dn,f0,gd⟩:=uAcs a an
 exact uDiN _ b G e t _ (ueT _ an)
  (uDiP a b G e h t m p q dn f0 gd eq)
end udK
end
end ubr
end
section
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
local notation "L₀" =>AlgebraicClosure K
local notation "ι₀" =>algebraMap K L₀
set_option maxHeartbeats 260000 in
theorem uAuL {p a b j:K[X]} (pn:p≠0) (an:a≠0) (jp:j∣p) (ja:j∣a)
  (same: ∀x∈u5Q p,rootMultiplicity x (a.map ι₀)=rootMultiplicity x (b.map ι₀)):
  j∣b:=by
 have jn:j≠0:=ne_zero_of_dvd_ne_zero pn jp
 let k:=normalize j
 have km:k.Monic:=monic_normalize jn
 have kp:k∣p:=(normalize_dvd_iff).mpr jp
 have ka:k∣a:=(normalize_dvd_iff).mpr ja
 have kma:k.map ι₀∣a.map ι₀:=by
  obtain ⟨d,h⟩:=ka
  exact ⟨d.map ι₀,by rw[h,Polynomial.map_mul]⟩
 have kmp:k.map ι₀∣p.map ι₀:=by
  obtain ⟨d,h⟩:=kp
  exact ⟨d.map ι₀,by rw[h,Polynomial.map_mul]⟩
 apply (normalize_dvd_iff).mp
 apply (Polynomial.map_dvd_map ι₀ (ι₀).injective km).mp
 apply (IsAlgClosed.splits _).dvd_of_roots_le_roots (map_ne_zero km.ne_zero)
 apply Multiset.le_iff_count.mpr
 intro x
 rw[count_roots,count_roots]
 by_cases hx:x∈u5Q p
 ·rw[<-same x hx]
  exact rootMultiplicity_le_rootMultiplicity_of_dvd (map_ne_zero an)
   kma x
 ·have z:rootMultiplicity x (p.map ι₀)=0:=by
   rw[<-count_roots,Multiset.count_eq_zero]
   exact fun h=>hx (Multiset.mem_toFinset.mpr h)
  have h:rootMultiplicity x (k.map ι₀)<= rootMultiplicity x (p.map ι₀):=
   rootMultiplicity_le_rootMultiplicity_of_dvd (map_ne_zero pn)
    kmp x
  exact h.trans (by rw[z];omega)
theorem ueG.zR8 {u:K-> K[X]} {i:ℕ} {T:Finset K}
  (hu:ueG S i u) (sub:T⊆S) (n: ∀z∈T,u z≠0) (p:K[X]) (pn:p≠0)
  (many:p.natDegree*i< T.card):
  ∃ U⊆T,T.card<= U.card+p.natDegree*i/\∃A:K[X],A≠0/\A∣p/\
   ∀z∈U,A∣u z/\∀b:K[X],b∣p->b∣u z->b∣A:=by
 obtain ⟨U,us,cap,e⟩:=hu.VTy sub (Finset.card_pos.mp (by omega)) n p
 obtain ⟨w,hw⟩:=Finset.card_pos.mp (show 0< U.card by omega)
 let A:=gcd p (u w)
 have ap:A∣p:=gcd_dvd_left _ _
 refine ⟨U,us,cap,A,ne_zero_of_dvd_ne_zero pn ap,ap,?_⟩
 intro z hz
 refine ⟨uAuL pn (n w (us hw)) ap (gcd_dvd_right _ _) (e w hw z hz),?_⟩
 intro b bp bz
 exact dvd_gcd bp (uAuL pn (n z (us hz)) bp bz (e z hz w hw))
end udK
end
end ubr
end
section
set_option maxHeartbeats 350000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
private theorem uBPM {a b d p:K[X]} (f0:d∣p*a) (f1:d∣p*b):
  d∣p*gcd a b:=(dvd_gcd f0 f1).trans (gcd_mul_left' _ _ _).dvd
def qDu (width k:ℕ) (A a b c:K[X]):Prop:=
 ∃u a0 b0 c0:K[X],u≠0/\a=A*u*a0/\b=u*b0/\c=u*c0/\
  a0.natDegree<= min width (k-A.natDegree)/\b0.natDegree<= k
theorem FZL {width k:ℕ} {A p a b c:K[X]} (an:a≠0) (ad:a.natDegree<= k)
  (bd:b.natDegree<= k) (wide:a.natDegree<=(denominator a).natDegree+width)
  (ap:A∣p) (aa:A∣a) (core: ∀j:K[X],j∣p->j∣a->j∣A)
  (ab:denominator a∣p*b) (ac:denominator a∣p*c):
  qDu width k A a b c:=by
 let d:=denominator a
 obtain ⟨r,ar⟩:=aa
 let u:=gcd r (gcd b c)
 have ug:u∣gcd b c:=gcd_dvd_right _ _
 obtain ⟨a0,ra⟩:u∣r:=gcd_dvd_left _ _
 obtain ⟨b0,rb⟩:=ug.trans (gcd_dvd_left _ _)
 obtain ⟨c0,rc⟩:=ug.trans (gcd_dvd_right _ _)
 have ae:a=A*u*a0:=by rw[ar,ra,mul_assoc]
 have au:A*u≠0:=by intro n;exact an (by rw[ae,n,zero_mul])
 have un:=right_ne_zero_of_mul au
 have a0n:a0≠0:=by intro n;exact an (by rw[ae,n,mul_zero])
 obtain ⟨h,_,he,_⟩:=uAcs a an
 have da:d∣a:=⟨h,by rw[mul_comm];exact he.symm⟩
 have dr:d∣p*r:=da.trans (by rw[ar];exact mul_dvd_mul_right ap _)
 have dp:d∣p*u:=uBPM dr (uBPM ab ac)
 have d0:gcd d p∣A:=core _ (gcd_dvd_right _ _) ((gcd_dvd_left _ _).trans da)
 have d1:d∣A*u:=(dvd_gcd_mul_of_dvd_mul dp).trans (mul_dvd_mul_right d0 _)
 refine ⟨u,a0,b0,c0,un,ae,rb,rc,?_,?_⟩
 ·have d2:=natDegree_le_of_dvd d1 au
  have eqd:=congrArg natDegree ae
  rw[natDegree_mul au a0n] at eqd
  unfold d at d2
  have de:=natDegree_mul (left_ne_zero_of_mul au) un
  omega
 ·by_cases n:b0=0
  ·simp[n]
  rw[rb,natDegree_mul un n] at bd
  omega
end udK
end
end ubr
end
section
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
open ucl
namespace Square.Frame
local notation "L₀" =>AlgebraicClosure K
local notation "EL" =>FractionRing L₀[X]
variable {s} {g:s.Square} {r:f.Rich} {l:g.ws3 r} (j:Frame l)
section
private def ulp (a:K[X]) (k:ℕ):=a.natDegree<= k
namespace ulp
variable {a b:K[X]} {i k:ℕ}
private theorem add (ha:ulp a i) (hb:ulp b k):ulp (a+b) (max i k):=
 (natDegree_add_le _ _).trans (max_le_max ha hb)
private theorem mul (ha:ulp a i) (hb:ulp b k):ulp (a*b) (i+k):=
 natDegree_mul_le.trans (Nat.add_le_add ha hb)
private theorem pow (ha:ulp a i) (d:ℕ):ulp (a^d) (d*i):=by
 unfold ulp
 rw[natDegree_pow];exact Nat.mul_le_mul_left _ ha
private theorem deriv (ha:ulp a i):ulp a.derivative i:=
 (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ha)
end ulp
theorem qNE (w:K) (hw:w∈S):(j.jKj w).natDegree<=40000000:=by
 have a:ulp (f.a w) 371107:=f.ad w hw
 have b:ulp (f.b w) 371107:=f.bd w hw
 have h:ulp f.H 2097152:=f.hu
 have t:ulp g.t 728352:=g.td
 have M:ulp Ndom 2097152:=udu.le
 have μ:ulp (C (Ndom.coeff 1)) 0:=(natDegree_C _).le
 have y:ulp j.ys 164800:=j.ybound
 have e:ulp j.e 172800:=j.ed ⟨w,hw⟩
 have m:ulp (j.mz w) 172800:=j.Fv9 w
 have G:ulp j.G 714480:=by
  have d:=j.gd
  unfold ulp at *
  omega
 have u:=a.mul (h.mul b)
 have d:=(((e.pow 4).mul u.deriv).mul (M.pow 2)).add ((G.pow 4).mul (u.mul M).deriv)
 have z:=(d.pow 2).mul (t.pow 4)
 have c:=((((μ.pow 2).mul (a.pow 4)).mul (G.pow 8)).mul (h.pow 4)).mul (m.pow 4)
 have p:=(e.pow 4).mul (c.add (((u.deriv.mul d).mul (M.pow 2)).mul (t.pow 4)))
 have test:=(y.mul p).add ((M.mul (e.pow 4)).mul z)
 have f0:=(((test.mul y).mul M).mul h).mul (t.pow 4)
 unfold ulp at f0
 exact f0.trans (by decide)
end
section
theorem xLw (w z:K) (hz:z∈S) (eq:j.num z*j.den w=j.num w*j.den z):
  denominator (f.a z)∣j.jKj w*f.b z/\denominator (f.a z)∣j.jKj w*f.c z:=by
 let d:=denominator (f.a z)
 let t:=j.test w*j.ys*Ndom
 have b:d∣t*g.t^2*(f.H*f.b z):=
  uDiO (f.a z) (f.H*f.b z) j.G j.e f.H g.t (j.mz z) (j.num w) (j.den w) (f.an z hz) eq
 have f0:j.jKj w=t*g.t^2*f.H*g.t^2:=by change t*f.H*g.t^4=_;ring
 obtain ⟨k,_,ka,_⟩:=uAcs (f.a z) (f.an z hz)
 have da:d∣f.a z:=⟨k,by rw[mul_comm];exact ka.symm⟩
 have row:=(s.eq_row z hz).1
 rw[g.dn] at row
 rw[f0]
 constructor
 ·rw[show t*g.t^2*f.H*g.t^2*f.b z=t*g.t^2*(f.H*f.b z)*g.t^2 by ring]
  exact dvd_mul_of_dvd_left b _
 ·rw[show t*g.t^2*f.H*g.t^2*f.c z=f.H*(t*g.t^2*(g.t^2*f.c z)) by ring,<-row,mul_add (t*g.t^2),
   <-mul_assoc (t*g.t^2) (f.H*f.b z)]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right
   (dvd_mul_of_dvd_left da _) _) (dvd_mul_of_dvd_left b _)) _
include j in
theorem pick (h:f.urN) (hq:q=1\/q=2) (hs:10000000000<= S.card) (wide:f.Wider):
  ∃ U⊆S,500000000<= U.card/\∃A:K[X],A≠0/\A.natDegree<= l.cap/\
    ∀z∈U,∃b0:K[X],f.b z≠0/\f.b z=f.roots52^2*b0/\(f.b z).natDegree<=l.cap/\
     qDu (zmr f) l.cap A (f.a z) b0 (f.c z):=by
 obtain ⟨T,ts,tc,e⟩:=j.cross h hq hs
 obtain ⟨w,hw⟩:=Finset.card_pos.mp (show 0< T.card by omega)
 have deg:=j.qNE w (ts hw)
 have pre:f.roots52∣f.a w:=(f.rootRows52 w (ts hw)).1
 have fn:=ne_zero_of_dvd_ne_zero (f.an _ (ts hw)) pre
 have top:=(natDegree_le_of_dvd pre (f.an _ (ts hw))).trans (f.ad _ (ts hw))
 let fixed:=j.jKj w*f.roots52^2
 have pn:fixed≠0:=mul_ne_zero (j.VBh w (ts hw)) (pow_ne_zero 2 fn)
 have fd:fixed.natDegree<=41000000:=by
  have bound:=natDegree_mul_le (p:=j.jKj w) (q:=f.roots52^2)
  rw[natDegree_pow] at bound
  unfold fixed
  omega
 obtain ⟨U,ut,uc,A,an,ap,core⟩:=
  h.1.zR8 ts (fun z hz=>f.an z (ts hz)) fixed pn (by omega)
 have us:=ut.trans ts
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (show 0< U.card by omega)
 have ad:=(natDegree_le_of_dvd (core x hx).1 (f.an x (us hx))).trans (l.limits x (us hx)).1
 refine ⟨U,us,by omega,A,an,ad,?_⟩
 intro z hz
 obtain ⟨b,c⟩:=j.xLw w z (us hz) (e z (ut hz) w hw)
 have gap:(f.a z).natDegree<=(denominator (f.a z)).natDegree+zmr f:=by
  have le:(f.a z).natDegree-(denominator (f.a z)).natDegree<= zmr f:=
   Finset.le_sup (f:=fun y=>(f.a y).natDegree-(denominator (f.a y)).natDegree) (us hz)
  omega
 obtain ⟨d,σ,v,_,_,be,_⟩:=l.rows z (us hz)
 have non:f.b z≠0:=right_ne_zero_of_mul (show f.H*f.b z≠0 by rw[be];exact v.input.bn)
 obtain ⟨b0,hb⟩:=(f.rootRows52 _ (us hz)).2.1
 have bb:=(l.limits z (us hz)).2
 have lim:=natDegree_le_of_dvd (show b0∣f.b z by rw[hb];exact dvd_mul_left _ _) non
 refine ⟨b0,non,hb,bb,FZL (f.an z (us hz)) (l.limits z (us hz)).1
  (lim.trans bb) gap ap (core z hz).1 (core z hz).2 ?_ ?_⟩
 ·unfold fixed
  rw[mul_assoc,<-hb]
  exact b
 ·unfold fixed
  rw[mul_right_comm]
  exact dvd_mul_of_dvd_left c _
end
end Square.Frame
end udK
end
end ubr
end
section
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
section
def Prim:Prop:=
 ∀ c:K[X],c∣s.D->(∀i,c∣s.u i)->(∀i,c∣s.v i)->IsUnit c
private theorem zGY {c g:K[X]} (cn:c≠0):g.natDegree<=(c*g).natDegree:=by
 by_cases n:g=0
 ·simp[n]
 rw[natDegree_mul cn n]
 omega
theorem primitive (flat: ∀ i,s.T i=0):
  ∃ r:f.udK,(∀i,r.T i=0)/\r.Prim:=by
 classical
 let pred (n:ℕ):= ∃ t:f.udK,(∀i,t.T i=0)/\t.D.natDegree=n
 have someP: ∃n,pred n:=⟨_,s,flat,rfl⟩
 obtain ⟨t,tflat,te⟩:=Nat.find_spec someP
 refine ⟨t,tflat,?_⟩
 intro c cd cu cv
 obtain ⟨m,md⟩:=cd
 choose u ue using cu
 choose v ve using cv
 have cn:c≠0:=by intro h;apply t.dn;rw[md,h,zero_mul]
 have mn:m≠0:=by intro h;apply t.dn;rw[md,h,mul_zero]
 let U:=fun i=>m*(f.recv i)^2+f.H^2*u i
 let V:=fun i=>m*(f.recv i)^4+f.H^3*v i
 have eU (i:Fin 2):t.U i=c*U i:=by
  rw[t.ui,ue,md];unfold U;ring
 have eV (i:Fin 2):t.V i=c*V i:=by
  rw[t.vi,ve,md];unfold V;ring
 have mdg:=t.dd
 rw[md,natDegree_mul cn mn] at mdg
 let r:f.udK:=⟨m,mn,by omega,U,V,u,v,fun i=>
  (zGY cn).trans (by rw[<-eU];exact t.ud i),fun i=>
  (zGY cn).trans (by rw[<-eV];exact t.vd i),fun i=>
  (Nat.add_le_add_right (zGY cn) _).trans (by rw[<-eU];exact t.sharpU i),fun i=>
  (zGY cn).trans (by rw[<-eV];exact t.sharpV i),fun _=>rfl,fun _=>rfl⟩
 have rf (i:Fin 2):r.T i=0:=by
  have d:=tflat i
  rw[T,md,ue,show c*m*(c*u i)=c^2*(m*u i) by ring,derivative_mul,
    uc9,zero_mul,zero_add] at d
  exact (mul_eq_zero.mp d).resolve_left (pow_ne_zero _ cn)
 have bd:Nat.find someP<= m.natDegree:=Nat.find_min' someP ⟨r,rf,rfl⟩
 rw[md,natDegree_mul cn mn] at te
 apply isUnit_iff_degree_eq_zero.mpr
 rw[degree_eq_natDegree cn,show c.natDegree=0 by omega]
 rfl
theorem uAvE (flat: ∀ i,s.T i=0):
  ∃ d k:K[X],d≠0/\s.D=d*k^2/\∀ i,d∣s.u i:=by
 let g:=EuclideanDomain.gcd s.D s.D.derivative
 have gd:g∣s.D:=EuclideanDomain.gcd_dvd_left _ _
 have ge:g∣s.D.derivative:=EuclideanDomain.gcd_dvd_right _ _
 have gn:g≠0:=by intro h;rw[h] at gd;exact s.dn (zero_dvd_iff.mp gd)
 have gf:g.derivative=0:=by
  have eg:=congrArg derivative (EuclideanDomain.gcd_eq_gcd_ab s.D s.D.derivative)
  simp only[derivative_add,derivative_mul,ukK,zero_mul,zero_add] at eg
  have dg:g∣g.derivative:=by
   change g∣(EuclideanDomain.gcd s.D s.D.derivative).derivative
   rw[eg]
   exact dvd_add (dvd_add (dvd_mul_of_dvd_left ge _) (dvd_mul_of_dvd_left gd _))
    (dvd_mul_of_dvd_left ge _)
  by_cases h:g.natDegree=0
  ·exact derivative_of_natDegree_zero h
  by_contra nz
  exact (Nat.not_le_of_lt (natDegree_derivative_lt h)) (natDegree_le_of_dvd dg nz)
 obtain ⟨k,ke⟩:=(uiP _).mp gf
 obtain ⟨d,de⟩:=gd
 refine ⟨d,k,fun h=>s.dn (by rw[de,h,mul_zero]),by rw[de,ke,mul_comm],?_⟩
 intro i
 have u:=flat i
 rw[T,derivative_mul] at u
 have sv:s.D∣s.D.derivative*s.u i:=by
  rw[(eq_neg_of_add_eq_zero_left u).trans (CharTwo.neg_eq _)]
  exact dvd_mul_right _ _
 have e:s.D∣g*s.u i:=by
  unfold g
  rw[EuclideanDomain.gcd_eq_gcd_ab,add_mul,mul_right_comm s.D.derivative]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left sv _)
 rw[de] at e
 exact (mul_dvd_mul_iff_left gn).mp e
end
section
theorem uAwL {D:K[X]} (dn:D≠0) (F:K->K[X]) (S:Finset K)
  (pair: ∀{z y:K},z≠y-> ∀{x:K[X]},x∣D->x∣F z->x∣F y->IsUnit x):
  ∃ U⊆S,S.card<= U.card+D.natDegree/\∀ z∈U,IsCoprime D (F z):=by
 classical
 let G:K-> K[X]:=fun z=>EuclideanDomain.gcd D (F z)
 let E:=S.filter fun z=> ¬IsCoprime D (F z)
 have gD (z:K):G z∣D:=EuclideanDomain.gcd_dvd_left _ _
 have gF (z:K):G z∣F z:=EuclideanDomain.gcd_dvd_right _ _
 have nz (z:K):G z≠0:=by
  intro e
  have:=gD z
  rw[e] at this
  exact dn (zero_dvd_iff.mp this)
 have pos (z:K) (hz:z∈E):1<=(G z).natDegree:=by
  by_contra! h
  apply (Finset.mem_filter.mp hz).2
  apply EuclideanDomain.gcd_isUnit_iff.mp
  change IsUnit (G z)
  apply isUnit_iff_degree_eq_zero.mpr
  rw[degree_eq_natDegree (nz z),show (G z).natDegree=0 by omega]
  rfl
 have dvd:(∏ z∈E,G z)∣D:=by
  apply Finset.prod_dvd_of_coprime _ (fun z _=>gD z)
  intro z _ y _ h
  apply EuclideanDomain.gcd_isUnit_iff.mp
  have l:EuclideanDomain.gcd (G z) (G y)∣G z:=EuclideanDomain.gcd_dvd_left _ _
  have r:EuclideanDomain.gcd (G z) (G y)∣G y:=EuclideanDomain.gcd_dvd_right _ _
  exact pair h (l.trans (gD z)) (l.trans (gF z)) (r.trans (gF y))
 have cap:=natDegree_le_of_dvd dvd dn
 rw[natDegree_prod _ _ (fun z _=>nz z)] at cap
 have size:=(Finset.sum_le_sum pos).trans cap
 simp only[Finset.sum_const,nsmul_eq_mul,mul_one] at size
 refine ⟨S\E,Finset.sdiff_subset,?_,?_⟩
 ·exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add (le_refl _) size)
 intro z hz
 obtain ⟨a,b⟩:=Finset.mem_sdiff.mp hz
 exact by_contra fun h=>b (Finset.mem_filter.mpr ⟨a,h⟩)
theorem zSY (pr:s.Prim) (hq:q=1\/q=2)
  {d:K[X]} (dn:d≠0) (de:d∣s.D) (du: ∀ i,d∣s.u i):
  ∃ U⊆S,S.card<= U.card+d.natDegree/\
   ∀ z∈U,d∣f.a z:=by
 have pair {z y:K} (h:z≠y) {x:K[X]} (xd:x∣d) (xz:x∣s.vz z)
   (xy:x∣s.vz y):IsUnit x:=by
  have dif:IsUnit (zc47 q z^2-zc47 q y^2):=by
   have e:zc47 q z^2-zc47 q y^2=(zc47 q z-zc47 q y)^2:=by
    rw[sub_eq_add_neg,CharTwo.neg_eq,sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2]
   rw[e]
   exact (uoh hq h).pow _
  have xv:x∣s.v 1:=by
   have d0:=dvd_sub xz xy
   rw[vz,vz,part,part,show s.v 0+zc47 q z^2*s.v 1-(s.v 0+zc47 q y^2*s.v 1)=
    (zc47 q z^2-zc47 q y^2)*s.v 1 by ring] at d0
   obtain ⟨a,e⟩:=dif.exists_right_inv
   exact d0.trans ⟨a,by rw[mul_right_comm,e,one_mul]⟩
  refine pr x (xd.trans de) (fun i=>xd.trans (du i)) ?_
  intro i
  fin_cases i
  ·have h0:=dvd_sub xz (dvd_mul_of_dvd_right xv (zc47 q z^2))
   rw[vz,part,show s.v 0+zc47 q z^2*s.v 1-zc47 q z^2*s.v 1=s.v 0 by ring] at h0
   exact h0
  ·exact xv
 obtain ⟨U,sub,large,good⟩:=uAwL dn s.vz S pair
 refine ⟨U,sub,large,?_⟩
 intro z hz
 have dv:=de.trans (s.vz_dvd z (sub hz))
 have uz:d∣s.uz z:=dvd_add (du 0) (dvd_mul_of_dvd_right (du 1) _)
 apply (good z hz).dvd_of_dvd_mul_right
 simpa only [add_sub_cancel_right] using dvd_sub dv (dvd_mul_of_dvd_right uz (f.b z))
end
section
theorem qP3 (A:Matrix (Fin 4) (Fin 4) K[X]) (B:Fin 4->K[X])
  (D:K[X]) (a: ∀ i,D∣A i 0) (b: ∀ i,D∣A i 1)
  (j:Fin 4):D∣A.cramer B j:=by
 rw[Matrix.cramer_apply,Matrix.det_apply']
 apply Finset.dvd_sum
 intro σ _
 apply dvd_mul_of_dvd_right
 by_cases e:j=0
 ·have u:(1:Fin 4)≠j:=by rw[e];decide
  have d:D∣A.updateCol j B (σ 1) 1:=by rw[Matrix.updateCol_ne u];exact b _
  exact d.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
 have d:D∣A.updateCol j B (σ 0) 0:=by rw[Matrix.updateCol_ne (Ne.symm e)];exact a _
 exact d.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
theorem u1r (A:Matrix (Fin 4) (Fin 4) K[X]) (B V:Fin 4->K[X])
  (D:K[X]) (h: ∀ i,A i ⬝ᵥ V=D*B i) (j:Fin 4):
  A.det*V j=D*A.cramer B j:=by
 have v:A *ᵥ V=D • B:=funext h
 have w:=congrArg (fun x=>A.adjugate *ᵥ x) v
 rw[Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,
  Matrix.one_mulVec,Matrix.mulVec_smul,<-Matrix.cramer_eq_adjugate_mulVec] at w
 exact congrFun w j
theorem uBdh (pr:s.Prim) {E:K[X]}
  (du: ∀i,s.D∣E*s.u i) (dv: ∀i,s.D∣E*s.v i):s.D∣E:=by
 obtain ⟨g,r,t,gn,cop,e,e'⟩:=split_pair (A:=s.D) (B:=E) (Or.inl s.dn)
 have reduce {x:K[X]} (h:s.D∣E*x):r∣x:=by
  rw[e,e',mul_assoc,mul_dvd_mul_iff_left gn] at h
  exact cop.dvd_of_dvd_mul_left h
 have ru:=pr r (by rw[e];exact dvd_mul_left _ _)
   (fun i=>reduce (du i)) (fun i=>reduce (dv i))
 rw[e,e']
 exact mul_dvd_mul_left _ ru.dvd
theorem uAal (pr:s.Prim) {E d:K[X]}
  (de:d∣s.D) (sd: ∀i,d∣s.u i)
  (du: ∀i,s.D∣E*s.u i) (dv: ∀i,s.D*d∣E*s.v i):s.D*d∣E:=by
 obtain ⟨t,te⟩:=s.uBdh pr du (fun i=>(dvd_mul_right _ _).trans (dv i))
 have tv (i:Fin 2):d∣t*s.v i:=by
  have h:=dv i
  rw[te,mul_assoc,mul_dvd_mul_iff_left s.dn] at h
  exact h
 obtain ⟨g,r,w,gn,cop,e,e'⟩:=split_pair (A:=d) (B:=t)
  (Or.inl (fun h=>s.dn (zero_dvd_iff.mp (h ▸ de))))
 have rd:r∣d:=by rw[e];exact dvd_mul_left _ _
 have ru:=pr r (rd.trans de) (fun i=>rd.trans (sd i)) (fun i=>by
  have h:=tv i
  rw[e,e',mul_assoc,mul_dvd_mul_iff_left gn] at h
  exact cop.dvd_of_dvd_mul_left h)
 rw[te,e,e']
 exact mul_dvd_mul_left _ (mul_dvd_mul_left _ ru.dvd)
end
section
def wzj:Fin 4->K[X]:= ![s.v 0,s.v 1,s.u 0,s.u 1]
def wwR:Fin 4->K[X]:= ![s.V 0,s.V 1,f.H*s.U 0,f.H*s.U 1]
theorem qms (z:K) (hz:z∈S):s.D∣f.row z ⬝ᵥ s.wzj:=by
 convert (s.eq_row z hz).2 using 1
 simp[row,wzj,part,dotProduct,Fin.sum_univ_four]
 ring
theorem qti (z:K) (hz:z∈S):
  f.row z ⬝ᵥ s.wwR=s.D*f.c z:=by
 rw[<-(s.eq_row z hz).1]
 simp[row,wwR,part,dotProduct,Fin.sum_univ_four]
 ring
theorem qnn (pr:s.Prim) {d:K[X]} (de:d∣s.D) (du: ∀i,d∣s.u i)
  (A:Matrix (Fin 4) (Fin 4) K[X])
  (rows: ∀i,∃z∈S,A i=f.row z/\d∣f.a z):s.D*d∣A.det:=by
 choose z hz e using rows
 have d0 (i:Fin 4):d∣A i 0:=by rw[(e i).1];exact (e i).2
 have d1 (i:Fin 4):d∣A i 1:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2 (C ((z i)^q)^4)
 have ex (i:Fin 4):s.D∣A i ⬝ᵥ s.wzj:=by rw[(e i).1];exact s.qms _ (hz i)
 choose B sol using ex
 have dv (j:Fin 4):s.D*d∣A.det*s.wzj j:=by
  rw[u1r A B s.wzj s.D sol j]
  exact mul_dvd_mul_left _ (qP3 A B d d0 d1 j)
 apply s.uAal pr de du
 ·intro i;fin_cases i
  ·exact (dvd_mul_right _ _).trans (dv 2)
  ·exact (dvd_mul_right _ _).trans (dv 3)
 ·intro i;fin_cases i
  ·exact dv 0
  ·exact dv 1
private theorem uBk4 {F:Type*} [Field F] [CharP F 2] (a:F[X]) (an:a≠0):
  (denominator a).natDegree<= a.natDegree:=by
 let h:=EuclideanDomain.gcd a a.derivative
 have dvd:h∣a:=EuclideanDomain.gcd_dvd_left _ _
 have he:h*denominator a=a:=EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_ne_zero an dvd) dvd
 exact natDegree_le_of_dvd ⟨h,by rw[mul_comm];exact he.symm⟩ an
private theorem uDiu (hard:f.Hard) (z:K) (hz:z∈S):
  let l:=2097152-f.H.natDegree
  (f.b z).natDegree+l<=min 390619 (min ((1115650+l)/3) ((3436485+l)/9))/\
  (f.c z).natDegree+2*l<=4194300+min 390619 (min ((1115650+l)/3) ((3436485+l)/9)):=by
 obtain ⟨_,_,r,data⟩:=hard
 obtain ⟨bn,D,σ,a,b,c,h,⟨cap,strong,⟨priced,branches⟩,_⟩,_⟩:=data z hz
 have deg:=degABC D
 have len:=D.n_sum_eq_N
 have hl:=congrArg natDegree h
 rw[loc_deg,uk0] at hl
 have db:=congrArg natDegree b
 rw[natDegree_mul f.hn bn] at db
 have dn:(denominator (D.gj 2)).natDegree<=(D.gj 2).natDegree:=by
  exact uBk4 _ D.ucc
 rw[c]
 unfold wY at deg
 unfold N at len
 dsimp only
 omega
open ucb
private theorem uDdT {D:ubN} (σ:ubh D):
  loc (ugY D)=loc (off σ)*loc (ueL σ):=by
 have hd:Disjoint (off σ) (ueL σ):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h g
  exact (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp g).1
 have e:ugY D=off σ∪ueL σ:=by
  ext x;by_cases g:x∈planeIndices σ<;>simp[ugY,off,ueL,g]
 rw[e,loc,Finset.prod_union hd]
 rfl
private theorem uCcD (l b E n:K[X]) (ln:l≠0) (sf:Squarefree l) (en:E≠0)
 (sq:n^2=l*(b*E)):l∣b*denominator E:=by
 obtain ⟨g,gn,flat,eq⟩:=u6m E en
 have d:g*(l*(b*denominator E))=n^2:=by rw[sq];linear_combination l*b*eq
 have dx:=congrArg derivative d
 rw[derivative_mul,flat,zero_mul,zero_add,uc9] at dx
 obtain ⟨m,e⟩:=(uiP _).mp ((mul_eq_zero.mp dx).resolve_left gn)
 have v:l∣m:=(sf.dvd_pow_iff_dvd (by decide:2≠0)).mp ⟨_,e.symm⟩
 obtain ⟨k,eq⟩:=v
 refine ⟨k^2,mul_left_cancel₀ ln ?_⟩
 rw[e,eq]
 ring
private theorem uCcA {D:ubN} {σ:ubh D} (t:Twin σ):
 (D.gj 2).natDegree+(denominator t.E).natDegree<=
 (denominator (D.gj 2)).natDegree+t.E.natDegree:=by
 let i:=algebraMap K (AlgebraicClosure K)
 let M:=((D.gj 2).map i).roots.toFinset ∪ (t.E.map i).roots.toFinset
 have odd (a:K[X]) (n:a≠0) (sub:(a.map i).roots.toFinset⊆M):
     (∑x∈M,v4 i x a%2)=((denominator a).natDegree:ℤ):=by
  rw[unq i a n M sub,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold v4 mult
  omega
 have pt (x:AlgebraicClosure K):
   v4 i x (D.gj 2)+v4 i x t.E%2<=v4 i x (D.gj 2)%2+v4 i x t.E:=by
  have:=t.uAX1 i x
  omega
 have h:=Finset.sum_le_sum (s:=M) (fun x _=>pt x)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,odd _ D.ucc Finset.subset_union_left,
    odd _ t.en Finset.subset_union_right,vFull i _ M Finset.subset_union_left,
    vFull i _ M Finset.subset_union_right] at h
 omega
private theorem uBS2 {D:ubN} {σ:ubh D} (h:ui1 σ):
  1000000*(cost D:ℤ)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-1146553*(D.n3:ℤ)-
  75293*((denominator (D.gj 2)).natDegree:ℤ)<295336000000:=by
 obtain ⟨_,_,bad,_⟩:=h
 by_contra paid
 apply bad
 unfold ujH
 iterate 7 right
 left
 have lo:=D.hWF_lo
 unfold cost at paid
 rw[show wY=1048575 from rfl] at paid lo
 have ex:=Int.natCast_nonneg (ucu.nativeExceptional D)
 omega
private theorem uBS1 (t n m v d e:ℤ)
  (nn:0<=n) (mn:0<=m) (vn:0<=v) (high:3*v<=e)
  (even:t-d+2097166+11*v<=7*t+8*(n+m))
  (raw:e+2097166+8*v<=7*t+8*(n+m)) (dt:d<=t)
  (low:1000000*t+2460846*n+1230349*m-1146553*v-75293*d<295336000000):
  t+2*(n+m)+e<2*d\/t+3*e<2*d:=by
 by_contra h
 push Not at h
 linarith only[nn,mn,vn,high,even,raw,dt,low,h.1,h.2]
open ucl BetaKernel.Table
private theorem uBjt (A U W:K[X]) (z₀:RatK) (P:K[X]) (sf:Squarefree A)
 (sep:Squarefree W) (pn:P≠0) (eq:planeMap P=z₀^4*planeMap (W*U^2))
 (dv:A^3∣P):A^4∣P*U:=by
 obtain ⟨x,y,yn,ex⟩:=Square.Frame.uBFc eq
 have e:P*U^2*y^4=(x*U)^4*W:=by
  rw[show P*U^2*y^4=P*y^4*U^2 by ring,ex];ring
 have div:(A*y)^4∣(x*U)^4*(A*W):=by
  rw[show (x*U)^4*(A*W)=A*(P*U^2*y^4) by rw[e];ring]
  obtain ⟨u,hu⟩:=dv
  exact ⟨u*U^2,by rw[hu];ring⟩
 obtain ⟨g,r,t,gn,cop,eg,et⟩:=split_pair (A:=A*y) (B:=x*U)
   (Or.inl (mul_ne_zero sf.ne_zero yn))
 rw[eg,et,mul_pow,mul_pow,mul_assoc,mul_dvd_mul_iff_left (pow_ne_zero 4 gn)] at div
 have rd:r^4∣A*W:=cop.pow_left.pow_right.dvd_of_dvd_mul_left div
 have unit:IsUnit r:=by
  apply sep r
  apply sf.dvd_of_squarefree_of_mul_dvd_mul_right
  rw[show r*r*(r*r)=r^4 by ring]
  exact rd
 have div2:A*y∣x*U:=by rw[eg,et];exact mul_dvd_mul_left _ unit.dvd
 have div4:A^4∣P*U^2:=by
  have h:=(pow_dvd_pow_of_dvd div2 4).trans (dvd_mul_right _ W)
  rw[<-e,mul_pow,mul_dvd_mul_iff_right (pow_ne_zero 4 yn)] at h
  exact h
 obtain ⟨d,hd⟩:=dv
 rw[hd,mul_assoc,show A^4=A^3*A by ring,mul_dvd_mul_iff_left (pow_ne_zero 3 sf.ne_zero)] at div4 ⊢
 apply (sf.dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[mul_pow]
 exact div4.trans (mul_dvd_mul (dvd_pow_self _ (by decide:2≠0)) (dvd_refl _))
private theorem FAC {x:ℕ->ℚ} (r:DegreeRows x):
  524293<=2*x 1+x 14+3*(x 4+x 5):=by
 have a:=r.p8
 have b:=r.p11
 have c:=r.p14
 have d:=r.s
 have e:=r.n3
 have f:=r.n1
 unfold terminalSmall.uhN at a
 unfold terminalSmall.uhP at b
 unfold terminalSmall.uhY at c
 unfold sRow qDegree at d
 unfold terminalSmall.uhZ at e
 unfold terminalSmall.uhV at f
 linarith only[a,b,c,d,e,f]
private theorem uCbV {D:ubN} {σ:ubh D}
 (inp:uqd σ) (b l H:K[X]) (hb:H*b=D.gj 1) (hl:H*l=Ndom)
 (ul:l.natDegree=2097152-H.natDegree)
 (len:H.natDegree+(D.n0+D.n1)=2097152) (bn:b≠0):
 ¬ (denominator (D.gj 2))^3∣D.gj 2*b*l^3:=by
 intro dv
 obtain ⟨v⟩:=uAzd inp
 let U:=alphaY (C v.A.eta) v.B.num v.B.den
 have un:U≠0:=(uic v.B.coprime).ne_zero
 have ws:Squarefree v.A.Y:=(uic v.A.layer.coprime).squarefree
 let A:=denominator (D.gj 2)
 have sf:Squarefree A:=by
  have cop:=ueT (D.gj 2) D.ucc
  intro x h
  obtain ⟨y,e⟩:=h
  apply cop.isUnit_of_dvd'
  ·exact ⟨x*y,by change A=_;rw[e];ring⟩
  ·refine ⟨x*y.derivative,?_⟩
   change A.derivative=_
   rw[show A=x^2*y by rw[e];ring,derivative_mul,uc9]
   ring
 have ln:l≠0:=right_ne_zero_of_mul (show H*l≠0 by rw[hl];exact ndomN)
 have hn:H≠0:=left_ne_zero_of_mul (show H*l≠0 by rw[hl];exact ndomN)
 have pn:=mul_ne_zero (mul_ne_zero D.ucc bn) (pow_ne_zero 3 ln)
 have eq:planeMap (D.gj 2*b*l^3)=(v.B.next*planeMap l)^4*planeMap (v.A.Y*U^2):=by
  have a:udN D=v.A.layer.next^2*planeMap v.A.Y:=v.A.layer.factor
  have b':v.A.layer.next=v.B.next^2*planeMap U:=v.B.factor
  rw[b'] at a
  calc
   _=udN D*(planeMap l)^4:=by
    unfold udN
    rw[<-hb,<-hl,map_mul,map_mul,map_mul,map_mul,map_mul,map_pow]
    field_simp[plane_ne hn,plane_ne ln]
   _=_:=by
    conv_lhs =>rw[a]
    rw[map_mul,map_pow];ring
 have big:=uBjt A U v.A.Y (v.B.next*planeMap l) _ sf ws pn eq dv
 have paid:=natDegree_le_of_dvd big (mul_ne_zero pn un)
 rw[natDegree_pow,natDegree_mul pn un,natDegree_mul (mul_ne_zero D.ucc bn) (pow_ne_zero 3 ln),
  natDegree_mul D.ucc bn,natDegree_pow] at paid
 have raw:=FAC (u7r v.data v.input)
 simp only [terminalCoordinates] at raw
 have lower:(524293:ℤ)<=2*((D.W_F:ℤ)-5242874)+spatialDegree v.R+3*((D.n0:ℤ)+D.n1):=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast at raw ⊢
  exact raw
 have vol:=v.volume
 have db:=congrArg natDegree hb
 rw[natDegree_mul hn bn] at db
 have deg:=degABC D
 have lo:=D.hWF_lo
 have bd:=inp.uu3
 unfold cost wY at deg
 unfold wY at lo
 unfold A U at paid
 clear*-ul len paid vol db deg lo bd lower
 omega
private theorem uCHx (hard:f.Hard) (cases60:f.urN\/f.utM) (z:K) (hz:z∈S)
 (u:f.Rich):FZm (f.a z) (f.b z) u.l (denominator (f.a z)):=by
 have ul:u.l.natDegree=2097152-f.H.natDegree:=by
  have a:=congrArg natDegree u.hl
  have n:u.l≠0:=by intro e;exact ndomN (by rw[<-u.hl,e,mul_zero])
  rw[natDegree_mul f.hn n,udu] at a
  omega
 rcases cases60 with h|h
 ·left
  obtain ⟨_,_,r,κ,w⟩:=h
  obtain ⟨D,σ,inp,_,a,b,_,_,ld,_⟩:=w z hz
  have bn:=right_ne_zero_of_mul (show f.H*f.b z≠0 by rw[b];exact inp.nonzero)
  have db:=congrArg natDegree b
  rw[natDegree_mul f.hn bn] at db
  have len:=congrArg natDegree r.hl
  have ln:r.l≠0:=by intro e;exact ndomN (by rw[<-r.hl,e,mul_zero])
  rw[natDegree_mul f.hn ln,udu,ld] at len
  rw[a]
  exact uCbV inp (f.b z) u.l f.H b u.hl ul len bn
 ·obtain ⟨_,_,r,wt,orders,w⟩:=h
  obtain ⟨D,σ,inp,_,_,a,b,_,_,_,_,_,_,hh⟩:=w z hz
  have lo65:=uBS2 inp
  have dd65:=inp.ql1.1
  have bn:=right_ne_zero_of_mul (show f.H*f.b z≠0 by rw[b];exact inp.nonzero)
  obtain ⟨twin,flat,_⟩:=inp
  obtain ⟨cool⟩:=twin.cool flat
  have ho:=hh.trans (uDdT σ)
  have lh:u.l=loc (low D):=by
   apply mul_left_cancel₀ f.hn
   rw[u.hl,loc_split σ,ho]
   ring
  have mm:twin.m=f.b z*u.l:=by
   apply mul_left_cancel₀ ndomN
   rw[<-twin.mm,<-b,<-lh,<-u.hl]
   ring
  have sq:cool.n^2=u.l*(f.b z*twin.E):=by rw[cool.m2,mm];ring
  have sf:Squarefree u.l:=by rw[lh];exact uAGD _
  have ln:u.l≠0:=by rw[lh];exact udS _
  have div:=uCcD _ _ _ _ ln sf twin.en sq
  have denE:=(uta _ twin.en).1
  have odd:=uCcA twin
  refine Or.inr (Or.inr ⟨denominator twin.E,denE,div,?_⟩)
  have raw:=twin.cap.raw
  have sy:=twin.cap.syz
  rw[loc_deg,low_card] at raw sy
  have pairGap:=uBS1 (cost D) D.n0 D.n1 D.n3 _ twin.E.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) twin.cap.high twin.even67 (by omega) (by omega) lo65
  have db:=congrArg natDegree b
  rw[natDegree_mul f.hn bn] at db
  have deg:=degABC D
  have hlen:=congrArg natDegree hh
  rw[loc_deg,uk0] at hlen
  have nsum:=D.n_sum_eq_N
  unfold N at nsum
  unfold wY at deg
  have ldeg:u.l.natDegree=D.n0+D.n1:=by rw[lh,loc_deg,low_card]
  have eodd:=(Twin.unP _ twin.en)
  rw[a]
  clear*-pairGap db deg hlen nsum odd eodd ldeg
  rcases pairGap with pg|pg
  ·left;omega
  ·right;omega
theorem wdp (hard:f.Hard) (cases60:f.urN\/f.utM) (A:Matrix (Fin 4) (Fin 4) K[X])
  (an:A.det≠0) (rows: ∀i,∃z∈S,A i=f.row z) (div:s.D.natDegree+4*f.roots52.natDegree<=A.det.natDegree):s.qyH:=by
 choose z hz e using rows
 let B:Fin 4->K[X]:=fun i=>f.c (z i)
 let l:=2097152-f.H.natDegree
 have hd:=f.hd
 have hu:=f.hu
 have le:l<=105441:=by unfold l;omega
 let w:=f.roots52.natDegree
 change s.D.natDegree+4*w<=A.det.natDegree at div
 let ca:=min ((676306-l)/2) ((316745000-278*l+210*w)/1000)
 let cb:=min 390619 (ca+w+l)
 have sum:ca+cb<=676306+w:=by
  clear*-le
  have h1:ca<=(676306-l)/2:=min_le_left _ _
  have h2:ca<=(316745000-278*l+210*w)/1000:=min_le_right _ _
  have hi:cb<=390619:=min_le_left _ _
  have low:cb<=ca+w+l:=min_le_right _ _
  omega
 have al:285432<=ca:=by clear*-le;unfold ca;omega
 have bl:285432<=cb:=by clear*-al;unfold cb;omega
 have cols (i:Fin 4):(f.b (z i)).natDegree+l<=cb/\(B i).natDegree+2*l<=4194300+cb:=by
  obtain ⟨m,n⟩:=uDiu hard _ (hz i)
  have t:=f.tight70 _ (hz i) (Nat.zero_le _)
  unfold cb ca w l B
  omega
 let colCap (u:Fin 4):ℕ:=if u.val < 2 then ca+w-l else cb-l
 have db (i j:Fin 4):(A i j).natDegree<=colCap j:=by
  have mid:(f.b (z i)).natDegree+l<=cb:=(cols i).1
  have up:(f.a (z i)).natDegree + l <= ca+w:=by
   have y:=(f.tight70 _ (hz i) (Nat.zero_le _)).1
   unfold ca l w
   omega
  rw[e i]
  have aux (n:ℕ) {p:K[X]} {m:ℕ} (a:p.natDegree<=m):
    (C ((z i)^q)^n*p).natDegree<=m:=by
   apply natDegree_mul_le.trans
   rw[<-map_pow,natDegree_C,zero_add]
   exact a
  fin_cases j<;>norm_num [colCap]
  · change (f.a (z i)).natDegree <= _;omega
  · exact aux 4 (by omega)
  · change (f.b (z i)).natDegree <= _;omega
  · exact aux 2 (by omega)
 have dd:=det_degree A colCap db
 norm_num[colCap,Fin.sum_univ_four] at dd
 have m (i:Fin 4):A i ⬝ᵥ s.wwR=s.D*B i:=by rw[e];exact s.qti _ (hz i)
 have bound (j:Fin 4):(s.wwR j).natDegree+5*l <= if j.val < 2 then 5546912+l else 5546912:=by
  let load:Fin 4->ℕ:=fun u=>if u=j then (if j.val < 2 then 4194300+ca+w-l else 4194300+cb-2*l) else colCap u
  have b (i u:Fin 4):((A.updateCol j B) i u).natDegree<=load u:=by
   by_cases eq:u=j
   ·subst u
    rw[Matrix.updateCol_self]
    have nn:(B i).natDegree+2*l<=4194300+cb:=(cols i).2
    have hcf:(B i).natDegree+l<=4194300+ca+w:=by
     have y:=(f.tight70 _ (hz i) (Nat.zero_le _)).2.1
     unfold B ca l w
     omega
    have eq:l+f.H.natDegree=2097152:=by unfold l;omega
    simp only[load,if_true]
    split<;>omega
   rw[Matrix.updateCol_ne eq]
   simp only[load,if_neg eq]
   exact db i u
  have md:(A.cramer B j).natDegree+5*l <= if j.val < 2 then 5546912+l+4*w else 5546912+4*w:=by
   rw[Matrix.cramer_apply]
   have v:=det_degree _ load b
   fin_cases j<;>simp[load,colCap,Fin.sum_univ_four] at v ⊢<;>omega
  by_cases n:s.wwR j=0
  ·rw[n,natDegree_zero];fin_cases j<;>simp<;>omega
  have d:=natDegree_mul_le (p:=s.D) (q:=A.cramer B j)
  rw[<-u1r A B s.wwR s.D m j,natDegree_mul an n] at d
  fin_cases j<;>simp at d md ⊢<;>omega
 have aux (p:K[X]) (b:(f.H*p).natDegree+5*l<=5546912):p.natDegree+4*l<=3449760:=by
  by_cases n:p=0
  ·rw[n,natDegree_zero];omega
  rw[natDegree_mul f.hn n] at b
  unfold l at *
  omega
 refine ⟨?_,?_,?_,uCHx hard cases60⟩
 ·change s.D.natDegree+4*l<=1352612;omega
 ·intro i
  fin_cases i
  ·exact aux _ (by simpa [udK.wwR] using bound 2)
  ·exact aux _ (by simpa [udK.wwR] using bound 3)
 ·intro i
  fin_cases i
  ·change (s.V 0).natDegree+4*l<=5546912;have h:=bound 0;norm_num [udK.wwR] at h;omega
  ·change (s.V 1).natDegree+4*l<=5546912;have h:=bound 1;norm_num [udK.wwR] at h;omega
theorem zVs {d:K[X]} (A:Matrix (Fin 4) (Fin 4) K[X])
  (an:A.det≠0) (rows: ∀i,∃z∈S,A i=f.row z) (div:s.D*d∣A.det):
  (s.D*d).natDegree<=1484428/\
  (∀ i,(d*s.U i).natDegree<=3581576)/\(∀ i,(d*s.V i).natDegree<=5678728)/\
  (∀ i,(d*s.U i).natDegree+4194304<=3581576+2*f.H.natDegree)/\
  (∀ i,(d*s.V i).natDegree<=3581576+f.H.natDegree):=by
 choose z hz e using rows
 let B:Fin 4->K[X]:=fun i=>f.c (z i)
 have m (i:Fin 4):A i ⬝ᵥ s.wwR=s.D*B i:=by rw[e];exact s.qti _ (hz i)
 have bd (i j:Fin 4):(A i j).natDegree<=371107:=by rw[e i];exact f.row_degree _ (hz i) _
 have col (i j:Fin 4) (low:j=0\/j=1):
   (A i j).natDegree<=f.H.natDegree-1726045:=by
  have lim:=f.support (z i) (hz i)
  rw[e i]
  rcases low with rfl|rfl
  ·change (f.a (z i)).natDegree<=_
   omega
  ·change (C ((z i)^q)^4*f.a (z i)).natDegree<=_
   apply natDegree_mul_le.trans
   rw[<-map_pow,natDegree_C,zero_add]
   omega
 have uc (j:Fin 4) (hi:j=2\/j=3):
   (A.cramer B j).natDegree+4194304<=3581576+3*f.H.natDegree:=by
  let load:Fin 4->ℕ:=fun l=>if l=j then 2468255+f.H.natDegree
   else if l=0\/l=1 then f.H.natDegree-1726045 else 371107
  have db (i l:Fin 4):((A.updateCol j B) i l).natDegree<=load l:=by
   by_cases eq:l=j
   ·subst l
    rw[Matrix.updateCol_self]
    exact (f.cf _ (hz i)).trans (by simp[load])
   rw[Matrix.updateCol_ne eq]
   dsimp only[load]
   rw[if_neg eq]
   split
   ·exact col _ _ (by assumption)
   ·exact bd _ _
  rw[Matrix.cramer_apply]
  have v:=det_degree _ load db
  have hd:=f.hd
  rcases hi with rfl|rfl<;>simp[load,Fin.sum_univ_four] at v<;>omega
 have u:=uAsg f.H.natDegree A B
  (fun i j=>by rw[e i];exact f.row_degree _ (hz i) _)
  (fun i=>f.cf _ (hz i))
 refine ⟨(natDegree_le_of_dvd div an).trans u.1,?_⟩
 obtain ⟨r,re⟩:=div
 have rn:r≠0:=by intro h;rw[re,h,mul_zero] at an;exact an rfl
 have deg (j:Fin 4):(d*s.wwR j).natDegree<=3581576+f.H.natDegree:=by
  have g:=u1r A B s.wwR s.D m j
  rw[re,mul_assoc s.D,mul_assoc s.D] at g
  have g:=mul_left_cancel₀ s.dn g
  have dg:=u.2 j
  rw[<-g,show d*r*s.wwR j=r*(d*s.wwR j) by ring] at dg
  by_cases h:d*s.wwR j=0
  ·simp[h]
  rw[natDegree_mul rn h] at dg
  omega
 have strict (j:Fin 4) (hj:j=2\/j=3):(d*s.wwR j).natDegree+4194304<=3581576+3*f.H.natDegree:=by
  have g:=u1r A B s.wwR s.D m j
  rw[re,mul_assoc s.D,mul_assoc s.D] at g
  have g:=mul_left_cancel₀ s.dn g
  have dg:=uc j hj
  rw[<-g,show d*r*s.wwR j=r*(d*s.wwR j) by ring] at dg
  by_cases h:d*s.wwR j=0
  ·rw[h,natDegree_zero];have:=f.hd;omega
  rw[natDegree_mul rn h] at dg
  omega
 have low (p:K[X]) (h:(d*(f.H*p)).natDegree+4194304<=3581576+3*f.H.natDegree):
    (d*p).natDegree+4194304<=3581576+2*f.H.natDegree:=by
  have:=f.hd
  by_cases n:d*p=0
  ·rw[n,natDegree_zero];omega
  rw[mul_left_comm,natDegree_mul f.hn n] at h
  omega
 have hu (i:Fin 2):(d*s.U i).natDegree+4194304<=3581576+2*f.H.natDegree:=by
  fin_cases i
  ·exact low _ (strict 2 (.inl rfl))
  ·exact low _ (strict 3 (.inr rfl))
 have hv (i:Fin 2):(d*s.V i).natDegree<=3581576+f.H.natDegree:=by
  fin_cases i
  ·exact deg 0
  ·exact deg 1
 refine ⟨?_,?_,hu,hv⟩
 ·intro i;have:=f.hu;have:=hu i;omega
 ·intro i;have:=f.hu;have:=hv i;omega
end
section
private theorem uAmS (x:Fin 4-> K[X]):
  ∏i,x i=x 0*x 1*(x 2*x 3):=by
 rw[Fin.prod_univ_four];ring
theorem uBi7 (M:Matrix (Fin 4) (Fin 4) K[X]) (k:Fin 4-> K[X])
  (a b:K[X]) (d0:∀ i,a∣M i 0) (d1:∀ i,a∣M i 1)
  (d2:∀ i,b∣M i 2) (d3:∀ i,b∣M i 3) (j:Fin 4):
  a*b∣M.cramer k j:=by
 rw[Matrix.cramer_apply,Matrix.det_apply']
 apply Finset.dvd_sum
 intro σ _
 apply dvd_mul_of_dvd_right
 rw[uAmS]
 apply mul_dvd_mul
 ·by_cases h:j=0
  ·have h1:(1:Fin 4)≠j:=by rw[h];decide
   rw[Matrix.updateCol_ne h1]
   exact dvd_mul_of_dvd_right (d1 _) _
  rw[Matrix.updateCol_ne (Ne.symm h)]
  exact dvd_mul_of_dvd_left (d0 _) _
 ·by_cases h:j=2
  ·have h3:(3:Fin 4)≠j:=by rw[h];decide
   rw[Matrix.updateCol_ne h3]
   exact dvd_mul_of_dvd_right (d3 _) _
  rw[Matrix.updateCol_ne (Ne.symm h)]
  exact dvd_mul_of_dvd_left (d2 _) _
theorem xuI (M:Matrix (Fin 4) (Fin 4) K[X])
  (a b:K[X]) (d0:∀ i,a∣M i 0) (d1:∀ i,a∣M i 1)
  (d2:∀ i,b∣M i 2) (_d3:∀ i,b∣M i 3):
  a^2*b∣M.det:=by
 rw[Matrix.det_apply',pow_two]
 apply Finset.dvd_sum
 intro σ _
 apply dvd_mul_of_dvd_right
 rw[uAmS]
 exact mul_dvd_mul (mul_dvd_mul (d0 _) (d1 _)) (dvd_mul_of_dvd_left (d2 _) _)
theorem uCTe (z:K) (hz:z∈S):
    s.D*f.roots52^2∣f.row z ⬝ᵥ s.wzj:=by
 obtain ⟨J,fit⟩:=f.fit67 z hz
 let R:=f.a z*part s.V (C (z^q)^4)+f.H*f.b z*part s.U (C (z^q)^2)
 let r:=f.a z*part s.v (C (z^q)^4)+f.b z*part s.u (C (z^q)^2)
 have e:R+s.D*f.c z=f.H^3*(r+s.D*f.roots52^2*J):=by
  unfold R r
  rw[s.u_part,s.v_part]
  linear_combination s.D*fit
 have eq:R=s.D*f.c z:=(s.eq_row z hz).1
 rw[eq,CharTwo.add_self_eq_zero] at e
 have ev:=(mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero 3 f.hn)
 have a:f.row z ⬝ᵥ s.wzj=r:=by
  simp[row,wzj,part,dotProduct,Fin.sum_univ_four,r]
  ring
 rw[a]
 exact ⟨J,(eq_neg_of_add_eq_zero_left ev).trans (CharTwo.neg_eq _)⟩
theorem uBlT (M:Matrix (Fin 4) (Fin 4) K[X])
  (a b:K[X]) (d0:∀ i,a∣M i 0) (d1:∀ i,a∣M i 1)
  (d2:∀ i,b∣M i 2) (d3:∀ i,b∣M i 3):
  a^2*b^2∣M.det:=by
 rw[Matrix.det_apply',pow_two,pow_two]
 apply Finset.dvd_sum
 intro σ _
 apply dvd_mul_of_dvd_right
 rw[uAmS]
 exact mul_dvd_mul (mul_dvd_mul (d0 _) (d1 _)) (mul_dvd_mul (d2 _) (d3 _))
theorem zJO (pr:s.Prim) {d:K[X]} (de:d∣s.D) (du:∀i,d∣s.u i)
  (M:Matrix (Fin 4) (Fin 4) K[X]) (B P:K[X]) (hb:B=f.roots52^2)
  (rows:∀i,∃z∈S,M i=f.row z/\d∣f.a z/\B∣f.b z/\P∣f.a z)
  (cp:IsCoprime (s.D*d) P):s.D*d*B^2*P^2∣M.det:=by
 choose z hz e using rows
 have d0 (i:Fin 4):d∣M i 0:=by rw[(e i).1];exact (e i).2.1
 have d1 (i:Fin 4):d∣M i 1:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.1 (C ((z i)^q)^4)
 have p0 (i:Fin 4):P∣M i 0:=by rw[(e i).1];exact (e i).2.2.2
 have p1 (i:Fin 4):P∣M i 1:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.2.2 (C ((z i)^q)^4)
 have b2 (i:Fin 4):B∣M i 2:=by rw[(e i).1];exact (e i).2.2.1
 have b3 (i:Fin 4):B∣M i 3:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.2.1 (C ((z i)^q)^2)
 obtain ⟨r,re⟩:=uBlT M P B p0 p1 b2 b3
 by_cases bn:B=0
 ·simp[bn,re]
 let E:=P^2*r
 have me:M.det=B^2*E:=by rw[re];unfold E;ring
 have ex (i:Fin 4):s.D*B∣M i ⬝ᵥ s.wzj:=by rw[(e i).1,hb];exact s.uCTe _ (hz i)
 choose k sol using ex
 have dv (j:Fin 4):s.D*d∣E*s.wzj j:=by
  obtain ⟨x,xe⟩:=uBi7 M k d B d0 d1 b2 b3 j
  have eq:=u1r M k s.wzj (s.D*B) sol j
  rw[me,xe] at eq
  refine ⟨x,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 bn)
  linear_combination eq
 have div:s.D*d∣E:=by
  apply s.uAal pr de du
  ·intro i;fin_cases i
   ·exact (dvd_mul_right _ _).trans (dv 2)
   ·exact (dvd_mul_right _ _).trans (dv 3)
  ·intro i;fin_cases i
   ·exact dv 0
   ·exact dv 1
 have dr:s.D*d∣r:=(cp.pow_right (n:=2)).dvd_of_dvd_mul_left div
 rw[re,show s.D*d*B^2*P^2=P^2*B^2*(s.D*d) by ring]
 exact mul_dvd_mul_left _ dr
theorem zKE (hard:f.Hard) (gready:f.urN) (hq:q=1\/q=2) (hs:1000000000<= S.card)
  (flat: ∀i,s.T i=0):
  (∃U:Finset K,∃sub:U⊆S,600000000<= U.card/\(f.restrict sub).Dependent)\/
  ∃s':f.udK,∃T:K[X],s'.qyH/\s'.D=T^2/\(∀i,s'.T i=0)/\
   (∀b:ℕ,(∀z∈S,(f.a z).natDegree<=b/\(f.b z).natDegree<=b)->s'.D.natDegree+2*f.roots52.natDegree<=4*b):=by
 obtain ⟨r,rf,rp⟩:=s.primitive flat
 obtain ⟨d,k,dn,eq,du⟩:=r.uAvE rf
 have de:d∣r.D:=⟨_,eq⟩
 obtain ⟨U,sub,large,da⟩:=r.zSY rp hq dn de du
 by_cases e:(f.restrict sub).Dependent
 ·have:=(natDegree_le_of_dvd de r.dn).trans r.dd
  exact Or.inl ⟨U,sub,by omega,e⟩
 right
 obtain ⟨A,an,rows⟩:=(f.restrict sub).uABw e
 have full (i:Fin 4): ∃z∈S,A i=f.row z/\d∣f.a z:=by
  obtain ⟨z,hz,g⟩:=rows i
  exact ⟨z,sub hz,g,da z hz⟩
 have dv:=r.qnn rp de du A full
 have bd:=r.zVs A an (fun i=>by
  obtain ⟨z,hz,g,_⟩:=full i
  exact ⟨z,hz,g⟩) dv
 let t:f.udK:=
  ⟨r.D*d,mul_ne_zero r.dn dn,bd.1,fun i=>d*r.U i,fun i=>d*r.V i,
   fun i=>d*r.u i,fun i=>d*r.v i,bd.2.1,bd.2.2.1,bd.2.2.2.1,bd.2.2.2.2,
   fun i=>by rw[r.ui];ring,fun i=>by rw[r.vi];ring⟩
 have lower (b:ℕ) (lim:∀z∈S,(f.a z).natDegree<=b/\(f.b z).natDegree<=b):
   t.D.natDegree+2*f.roots52.natDegree<=4*b:=by
  have db (i j:Fin 4):(A i j).natDegree<=b:=by
   obtain ⟨z,hz,ze,_⟩:=full i
   rw[ze]
   have aux (n:ℕ) {p:K[X]} (a:p.natDegree<=b):
     (C (z^q)^n*p).natDegree<=b:=by
    apply natDegree_mul_le.trans
    rw[<-map_pow,natDegree_C,zero_add]
    exact a
   fin_cases j
   ·exact (lim z hz).1
   ·exact aux 4 (lim z hz).1
   ·exact (lim z hz).2
   ·exact aux 2 (lim z hz).2
  have h:=det_degree A (fun _=>b) db
  simp only[Fin.sum_univ_four] at h
  have full2 (i:Fin 4):∃z∈S,A i=f.row z/\d∣f.a z/\f.roots52^2∣f.b z/\(1:K[X])∣f.a z:=by
   obtain ⟨z,hz,e,u⟩:=full i
   exact ⟨z,hz,e,u,(f.rootRows52 _ hz).2.1,one_dvd _⟩
  have strong:=r.zJO rp de du A (f.roots52^2) 1 rfl full2 (isCoprime_one_right)
  rw[one_pow,mul_one] at strong
  have rn:=ne_zero_of_dvd_ne_zero an strong
  have hi:=natDegree_le_of_dvd strong an
  rw[natDegree_mul (left_ne_zero_of_mul rn) (right_ne_zero_of_mul rn),natDegree_pow,natDegree_pow] at hi
  change (r.D*d).natDegree+2*f.roots52.natDegree<=4*b
  omega
 have full2 (i:Fin 4):∃z∈S,A i=f.row z/\d∣f.a z/\f.roots52^2∣f.b z/\(1:K[X])∣f.a z:=by
  obtain ⟨z,hz,e,u⟩:=full i
  exact ⟨z,hz,e,u,(f.rootRows52 _ hz).2.1,one_dvd _⟩
 have strong:=r.zJO rp de du A (f.roots52^2) 1 rfl full2 (isCoprime_one_right)
 rw[one_pow,mul_one] at strong
 have rn:=ne_zero_of_dvd_ne_zero an strong
 have hi:=natDegree_le_of_dvd strong an
 rw[natDegree_mul (left_ne_zero_of_mul rn) (right_ne_zero_of_mul rn),natDegree_pow,natDegree_pow] at hi
 rw[show 2*(2*f.roots52.natDegree)=4*f.roots52.natDegree by omega] at hi
 have mass:=t.wdp hard (.inl gready) A an (fun i=>by
  obtain ⟨z,hz,g,_⟩:=full i
  exact ⟨z,hz,g⟩) hi
 refine ⟨t,d*k,mass,?_,?_,lower⟩
 ·change r.D*d=(d*k)^2
  rw[eq];ring
 intro i
 change (r.D*d*(d*r.u i)).derivative=0
 have h:(r.D*r.u i).derivative=0:=rf i
 rw[show r.D*d*(d*r.u i)=d^2*(r.D*r.u i) by ring,derivative_mul,
    uc9,h,zero_mul,mul_zero,zero_add]
end
end udK
end
end ubr
end
section
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
section
theorem uDyr {U:Finset K} (sub:U⊆S) (nd: ¬(f.restrict sub).Dependent)
  {width k:ℕ} (A:K[X]) (cut: ∀z∈U,∃b0:K[X],f.b z≠0/\f.b z=f.roots52^2*b0/\(f.b z).natDegree<=k/\
    qDu width k A (f.a z) b0 (f.c z)):
  ∃D:K[X],D≠0/\D.natDegree+2*f.roots52.natDegree<=2*k+2*min width (k-A.natDegree)/\
    (∀ i,s.D∣D*(A*s.V i))/\(∀i,s.D∣D*(f.H*s.U i)):=by
 obtain ⟨M,mn,row0⟩:=(f.restrict sub).uABw nd
 change ∀i,∃z∈U,M i=f.row z at row0
 choose z hz e using row0
 have cut' (i:Fin 4):=cut _ (hz i)
 choose b0 non fb fbdeg tr using cut'
 unfold qDu at tr
 choose u a b c un ae be ce ad bd using tr
 let t (i:Fin 4):=C ((z i)^q)
 let B:Matrix (Fin 4) (Fin 4) K[X]:=Matrix.of fun i=>
  ![a i,t i^4*a i,b i,t i^2*b i]
 let d:Fin 4->K[X]:= ![A,A,f.roots52^2,f.roots52^2]
 have mat:M=diagonal u*B*diagonal d:=by
  ext i j:2
  rw[Matrix.mul_diagonal,Matrix.diagonal_mul,e i]
  fin_cases j<;>simp[row,d,B,t,ae i,fb i,be i]<;>ring
 have bn:B.det≠0:=by
  intro n
  exact mn (by rw[mat,Matrix.det_mul,Matrix.det_mul,n,mul_zero,zero_mul])
 have rn:f.roots52≠0:=ne_zero_of_dvd_ne_zero (f.an _ (sub (hz 0))) (f.rootRows52 _ (sub (hz 0))).1
 have shr (i:Fin 4):(b i).natDegree+2*f.roots52.natDegree<=k:=by
  have h:=fbdeg i
  have nz:=non i
  rw[fb i,be i] at h nz
  have ni:=right_ne_zero_of_mul (right_ne_zero_of_mul nz)
  rw[natDegree_mul (pow_ne_zero _ rn) (mul_ne_zero (un i) ni),
    natDegree_mul (un i) ni,natDegree_pow] at h
  omega
 have dg:B.det.natDegree+4*f.roots52.natDegree<=2*k+2*min width (k-A.natDegree):=by
  let r:=min width (k-A.natDegree)
  let m:=k-2*f.roots52.natDegree
  have bs:=shr 0
  suffices bound:B.det.natDegree<=∑j:Fin 4,(![r,r,m,m] j) by
   simp[Fin.sum_univ_four,r,m] at bound
   omega
  apply det_degree
  intro i j
  have low (m:ℕ) (p:K[X]) (k:ℕ) (pd:p.natDegree<= k):
    (t i^m*p).natDegree<= k:=by
   apply natDegree_mul_le.trans
   unfold t
   rw[<-map_pow,natDegree_C,zero_add];exact pd
  fin_cases j
  ·exact ad i
  ·exact low 4 _ _ (ad i)
  ·have:=shr i
   exact show (b i).natDegree<=m by unfold m;omega
  ·have:=shr i
   exact low 2 _ m (by unfold m;omega)
 let V:Fin 4->K[X]:= ![A*s.V 0,A*s.V 1,f.roots52^2*(f.H*s.U 0),f.roots52^2*(f.H*s.U 1)]
 have eq (i:Fin 4):B i ⬝ᵥ V=s.D*c i:=by
  have r:=(s.eq_row (z i) (sub (hz i))).1
  rw[ae i,fb i,be i,ce i] at r
  simp only[part] at r
  simp[B,V,t,dotProduct,Fin.sum_univ_four,-map_pow]
  apply mul_left_cancel₀ (un i)
  linear_combination r
 have dv (j:Fin 4):s.D∣B.det*V j:=⟨_,u1r B c V s.D eq j⟩
 refine ⟨B.det*f.roots52^2,mul_ne_zero bn (pow_ne_zero _ rn),?_,?_,?_⟩
 ·rw[natDegree_mul bn (pow_ne_zero _ rn),natDegree_pow]
  omega
 ·intro i
  rw[mul_right_comm]
  apply dvd_mul_of_dvd_left
  fin_cases i
  ·exact dv 0
  ·exact dv 1
 ·intro i
  rw[mul_assoc]
  fin_cases i
  ·exact dv 2
  ·exact dv 3
end
section
open ucl
namespace Square.Frame
local notation "L₀" =>AlgebraicClosure K
local notation "EL" =>FractionRing L₀[X]
variable {s} {g:s.Square} {r:f.Rich} {l:g.ws3 r} (j:Frame l)
theorem uCDH (z:K) (D:K[X]) (du: ∀i,s.D∣D*(f.H*s.U i)):
  g.t^2∣D*j.ys^3*(j.mz z)^4:=by
 have w0:=s.pay60 z D du
 rw[g.dn] at w0
 have w:g.t^2∣D*j.ys*(j.mz z)^4*f.H^2:=by
  refine w0.trans ⟨r.l,?_⟩
  have e:=j.mw z
  linear_combination -D*f.H^2*e
 have u:=l.p.aadv g z
 rw[j.az] at u
 have a:=pow_dvd_pow_of_dvd u 2
 rw[<-pow_mul,mul_pow] at a
 have y:=cut60 (e:=j.e) f.hs r.hl w (G:=j.G) a
 change g.t^2∣D*j.ys*(j.mz z)^4*j.ys^2 at y
 convert y using 1
 ring
private theorem uCDG (T D M Y₀ B P A G:ℕ) (b:4*T<=2*D+6*M+2*B+8*Y₀) (peak:A-G<=P) (deg:G+B=A):
 4*T<=2*D+6*M+2*P+8*Y₀:=by omega
set_option maxHeartbeats 1550000 in
include j in
private theorem uCDI (z:K) (hz:z∈S) (D:K[X]) (dn:D≠0)
 (du:∀i,s.D∣D*(f.H*s.U i)):
 4*g.t.natDegree<=2*D.natDegree+6*(j.mz z).natDegree+2*zmr f+8*j.ys.natDegree:=by
 have w:=s.wz_eq z
 have loc:=s.vz_dvd z hz
 rw[g.dn] at w loc
 have line (i:Fin 2):s.D∣D*f.H^3*s.u i:=by
  have t:=du i
  rw[s.ui,mul_add,mul_add] at t
  have d:s.D∣D*(f.H*(s.D*(f.recv i)^2)):=
   dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
  have rest:=(dvd_add_right d).mp t
  rw[show D*f.H^3*s.u i=D*(f.H*(f.H^2*s.u i)) by ring]
  exact rest
 have use0:g.t^2∣D*f.H^3*s.uz z:=by
  rw[<-g.dn,uz,part,mul_add,mul_left_comm _ (zc47 q z)]
  exact dvd_add (line 0) (dvd_mul_of_dvd_right (line 1) _)
 have u:=l.p.aadv g z
 rw[j.az] at u
 have unit:IsUnit Ndom.derivative:=by
  rw[ue4.1,isUnit_C,isUnit_iff_ne_zero]
  exact ue4.2.1
 have ln:r.l≠0:=ws3.ln (r:=r)
 have b:=uAok.degree (F:=K) (T:=g.t) (H:=f.H) (a:=f.a z) (b:=f.b z)
     (D:=D) (u:=s.uz z) (v:=s.vz z) (W:=s.wz z) (M:=j.mz z)
     (y0:=j.ys) (G:=j.G) (l:=r.l) (e:=j.e) (N:=Ndom)
     g.tn f.hn dn (f.an z hz) (j.xIQ z hz) j.yn j.gn ln
     w loc use0 (j.mw z) r.hl (show j.ys=j.G^4+Ndom*j.e^4 from rfl) u unit
 have peak:(f.a z).natDegree-(denominator (f.a z)).natDegree<=zmr f:=
  Finset.le_sup (f:=fun k=>(f.a k).natDegree-(denominator (f.a k)).natDegree) hz
 have deg:=Twin.unP _ (f.an z hz)
 exact uCDG _ _ _ _ (Twin.core47 (f.a z)).natDegree _ _ _ b peak deg
include j in
theorem close (td:g.t.natDegree+f.roots52.natDegree<=2*l.cap) (D A:K[X]) (dn:D≠0) (an:A≠0) (dd:D.natDegree+2*f.roots52.natDegree<=2*l.cap+2*min (zmr f) (l.cap-A.natDegree))
  (ad:A.natDegree<= l.cap) (dv: ∀ i,s.D∣D*(A*s.V i)) (du: ∀i,s.D∣D*(f.H*s.U i)):
  False:=by
 obtain ⟨z,hz,_,b⟩:=j.volume
 rcases b with b|b
 case inr =>
  have deg:=j.uCDI z hz D dn du
  change 8*l.cap+6*zmr f+6*(j.mz z).natDegree+8*j.ys.natDegree+1<=6*g.t.natDegree+6*f.roots52.natDegree at b
  clear*-dd td b deg
  omega
 have n:=j.xIQ z hz
 have y3:=pow_ne_zero 3 (show j.ys≠0 from j.yn)
 have d:=natDegree_le_of_dvd (j.uCDH z D du)
  (mul_ne_zero (mul_ne_zero dn y3) (pow_ne_zero 4 n))
 rw[natDegree_mul (mul_ne_zero dn y3) (pow_ne_zero 4 n),
   natDegree_mul dn y3,natDegree_pow,natDegree_pow,natDegree_pow] at d
 change 12*l.cap+4*zmr f+6*j.ys.natDegree+4194304+8*(j.mz z).natDegree<=4194303+8*g.t.natDegree+8*f.roots52.natDegree at b
 omega
end Square.Frame
end
end udK
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthGClose47
end
section
section UnitGroupOfFourthAbFibre47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
theorem xvC (hard:f.Hard) (wider:f.Wider) (gready:f.urN)
  (hq:q=1\/q=2) (hs:10000000000<= S.card) (flat: ∀i,s.T i=0):
  ∃U:Finset K,∃sub:U⊆S,500000000<= U.card/\(f.restrict sub).Dependent:=by
 rcases s.zKE hard gready hq (by omega) flat with ⟨U,sub,large,dep⟩|⟨t,P,mass,n,k,lower⟩
 ·exact ⟨U,sub,by omega,dep⟩
 obtain ⟨g⟩:=t.uux mass P n k
 obtain ⟨r,⟨l⟩⟩:=g.xzb hard.1 gready hq (by omega)
 obtain ⟨j⟩:=Square.frame l (Finset.card_pos.mp (by omega))
 obtain ⟨U,us,cap,A,an,ad,cut⟩:=j.pick gready hq hs wider
 refine ⟨U,us,cap,?_⟩
 by_contra nd
 obtain ⟨D,dn,dd,dv,du⟩:=t.uDyr us nd A cut
 have sh:=lower l.cap l.limits
 rw[g.dn,natDegree_pow] at sh
 exact j.close (by omega) D A dn an dd ad dv du
end udK
end
end ubr
section
local notation "L₀" =>AlgebraicClosure K
local notation "ι₀" =>algebraMap K L₀
namespace ubr
variable {S:Finset K} {q:ℕ} (f:ubr S q)
theorem uCHi (hard:f.Hard) (wider:f.Wider) (gready:f.urN)
  (hq:q=1\/q=2) (hs:10000000000<= S.card):
  ∃U:Finset K,∃sub:U⊆S,100000000<= U.card/\(f.restrict sub).Dependent:=by
 apply f.uBN5 hard gready.1 gready.2.1 hq hs
 intro s flat
 obtain ⟨U,sub,sz,dep⟩:=s.xvC hard wider gready hq hs flat
 exact ⟨U,sub,by omega,dep⟩
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1300000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} {f:ubr S q}
noncomputable section
namespace udK
variable {s:f.udK}
namespace Square
variable (g:s.Square) {r:f.Rich} (p:Parts (s:=s) r)
section
theorem qkj (a κ J:K[X]):
  op a κ J=a*L κ (a*J)+a.derivative^2*J:=by
 rw[u4F]
 unfold L op
 ring
theorem VQ1 (a κ J E:K[X]):
  op (a*E) κ (E*J)=E^3*op a κ J:=by
 have sq:L κ (E^2)=E.derivative^2:=by rw[L,ulk,uc9,mul_zero,add_zero]
 rw[qkj,qkj,show a*E*(E*J)=E^2*(a*J) by ring,u4F,
  sq,uc9,zero_mul,add_zero,derivative_mul,add_pow_char _ _ 2]
 linear_combination a^2*E*J*E.derivative^2*CharTwo.two_eq_zero (R:=K[X])
theorem uCcl (a κ J:K[X]) (flat:L κ a=0):
  op a κ (J^2)=(a*J).derivative^2:=by
 have sq:L κ (J^2)=J.derivative^2:=by rw[L,ulk,uc9,mul_zero,add_zero]
 rw[qkj,u4F,flat,sq,uc9,zero_mul,mul_zero,derivative_mul,add_pow_char _ _ 2]
 ring
theorem FhM (a κ b E l m:K[X]) (en:E≠0) (ln:l≠0)
  (flat:L κ (a*E)=0) (mm:m^2=b*l*E):
  E*l^2*op a κ (l*b^3)=b^2*(a*l*m).derivative^2:=by
 have rel:E*(l*b^3)=(m*b)^2:=by rw[mul_pow,mm];ring
 have id:l^2*((a*E)*(m*b))=m^2*(a*l*m):=by
  linear_combination-(a*l*m)*mm
 have d:=congrArg derivative id
 rw[derivative_mul,uc9,zero_mul,zero_add,derivative_mul (f:=m^2),
  uc9,zero_mul,zero_add] at d
 have o:=VQ1 a κ (l*b^3) E
 rw[rel,uCcl _ _ _ flat] at o
 have op:=congrArg (fun x:K[X]=>x^2) d
 rw[mul_pow,mul_pow,mm,o] at op
 apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero en ln))
 linear_combination op
theorem uCcg (a κ b E l m H G t δ n R:K[X])
  (en:E≠0) (ln:l≠0) (bn:b≠0) (tn:t≠0)
  (flat:L κ (a*E)=0) (mm:m^2=b*l*E)
  (opq:(b*t)^4*(G^4*E)=(H*b*t*(R*t+δ*n))^2*op a κ (l*b^3)):
  H*(R*t+δ*n)*(a*l*m).derivative=t*E*l*G^2:=by
 have d:=FhM _ _ _ _ _ _ en ln flat mm
 apply Twin.uAXW
 apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 bn) (pow_ne_zero 2 tn))
 linear_combination -E*l^2*opq-(H*b*t*(R*t+δ*n))^2*d
end
section
theorem uAdt (A β Fp d M γ m h t:K[X]):
  (A^2*Fp^2+M*β^2*d^2+γ*m*h*t)^2+M*(A*d+β*Fp)^4=
  (A^4+M*β^4)*(Fp^4+M*d^4)+γ^2*m^2*h^2*t^2:=by
 rw[add_pow_char _ _ 2,add_pow_char _ _ 2,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2]
 ring
theorem uB7g (x y M t J:K[X]) (md:IsUnit M.derivative)
  (eq:x^2+M*y^4=t^4*J):t∣y/\t^2∣x:=by
 have d0:=congrArg derivative eq
 rw[derivative_add,uc9,zero_add,derivative_mul,ufG,
  mul_zero,add_zero,derivative_mul (f:=t^4),ufG,zero_mul,zero_add] at d0
 have dl:t^4∣y^4:=md.dvd_mul_left.mp ⟨_,d0⟩
 have dL:t^4∣x^2:=by
  refine ⟨J-M*(Classical.choose dl),?_⟩
  linear_combination eq-M*Classical.choose_spec dl
 rw[show t^4=(t^2)^2 by ring] at dL
 exact ⟨(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp dl,
  (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp dL⟩
theorem uCTa (a b E l m A β γ M t v h Fp d:K[X])
  (md:IsUnit M.derivative)
  (ae:γ^2*a*E=A^4+M*β^4) (be:m^2=b*l*E)
  (jet:t^2*(l*v)=Fp^4+M*d^4)
  (row:t^2∣a*v+b*h^2):
  t^2∣d^4/\t∣A*d+β*Fp/\t^2∣A^2*Fp^2+M*β^2*d^2+γ*m*h*t:=by
 obtain ⟨P,ep⟩:=row
 have dj:=congrArg derivative jet
 rw[derivative_mul,uc9,zero_mul,zero_add,derivative_add,
  ufG,zero_add,derivative_mul (f:=M),ufG,mul_zero,add_zero] at dj
 have dd:t^2∣d^4:=md.dvd_mul_left.mp ⟨_,dj.symm⟩
 refine ⟨dd,uB7g (A^2*Fp^2+M*β^2*d^2+γ*m*h*t) (A*d+β*Fp) M t (γ^2*E*l*P) md ?_⟩
 rw[uAdt,<-ae,<-jet,be]
 linear_combination γ^2*E*l*t^2*ep
namespace Parts
variable (p:Parts (s:=s) r)
def FF (z:K):=part p.A (C (z^q))
def BB (z:K):=part p.B (C (z^q))
def dd (z:K):=g.hz z+p.BB z
theorem zw (z:K):
  r.l*s.wz z=p.FF z^4+Ndom*p.BB z^4:=by
 unfold FF BB wz part zc47
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char_pow _ _ 2 2]
 linear_combination p.eq 0+C (z^q)^4*p.eq 1
theorem jet (z:K):
  g.t^2*(r.l*s.vz z)=p.FF z^4+Ndom*(p.dd g z)^4:=by
 have e:=p.zw z
 rw[g.zUY] at e
 unfold dd
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,<-r.hl] at *
 linear_combination e-r.l*f.H*(g.hz z)^4*CharTwo.two_eq_zero (R:=K[X])
end Parts
end
section
open ucb
section
theorem uDda (σ:ubh D):
  loc (ugY D)=loc (off σ)*loc (ueL σ):=by
 have hd:Disjoint (off σ) (ueL σ):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h g
  exact (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp g).1
 have e:ugY D=off σ∪ueL σ:=by
  ext x;by_cases g:x∈planeIndices σ<;>simp[ugY,off,ueL,g]
 rw[e,loc,Finset.prod_union hd]
 rfl
structure wg0 (g:s.Square) (p:Parts (s:=s) r) (z:K) where
 hz:z∈S
 wide:f.Wide
 D:ubN
 σ:ubh D
 w:Twin σ
 c:Twin.Cool w
 unpaid: ¬ uwT D
 nop63: ¬ ujH D
 tail63:uAZU D
 a:f.a z=D.gj 2
 b:f.H*f.b z=D.gj 1
 q0:f.c z=D.gj 0
 lh:r.l=loc (low D)
 hh:f.H=loc (off σ)*loc (ueL σ)
 mh1:r.M1 z=Mi D 1
theorem uBSx (wide:f.Wide) (h:f.utM):
  ∃ r:f.Rich,∃ wt:ℕ,∃ orders:I->ℕ,∀ t:Parts (s:=s) r,∀z∈S,∃ y:wg0 g t z,cost y.D+r.l.natDegree=wt/\y.D.k=orders:=by
 obtain ⟨_,_,u,wt,orders,h⟩:=h
 refine ⟨u,wt+1-5242875+u.l.natDegree,orders,?_⟩
 intro t z hz
 obtain ⟨D,σ,⟨w,flat,nop,_,_,_,tail⟩,eqwt,ok,a,b,c,h1,_,_,_,_,hh⟩:=h z hz
 obtain ⟨e⟩:=w.cool flat
 have hq: ¬uwT D:=by
  intro o;apply nop;unfold ujH
  iterate 10 right
  right;left
  unfold uwT at o;omega
 have ho:=hh.trans (uDda σ)
 have lh:u.l=loc (low D):=by
  apply mul_left_cancel₀ f.hn
  rw[u.hl,loc_split σ,ho]
  ring
 refine ⟨⟨hz,wide,D,σ,w,e,hq,nop,tail,a,b,c,lh,ho,h1⟩,?_,ok⟩
 change D.W_F+1-5242875+u.l.natDegree=_
 rw[eqwt]
namespace wg0
variable {g:s.Square} {p:Parts (s:=s) r} {z:K}
variable (y:wg0 g p z)
def A:=y.c.α
def β:=y.c.β
def m:=C y.w.γ*y.c.n
def E:=y.w.E
def Q:=y.w.q
def Δ:=y.w.Δ
def J:=loc (off y.σ)^2*(f.a z*r.l*y.c.n).derivative
theorem an:y.A≠0:=y.c.an
theorem bn:y.β≠0:=y.c.bn
theorem mn:y.m≠0:=mul_ne_zero y.w.γn y.c.nn
theorem en:y.E≠0:=y.w.en
theorem qn:y.Q≠0:=y.w.qn
theorem dn:y.Δ≠0:=y.w.dn
theorem dn':delta y.σ≠0:=uiH _
theorem low:r.l≠0:=by intro n;exact ndomN (by rw[<-r.hl,n,mul_zero])
include y in
theorem zpj:f.b z≠0:=by
 intro h;apply y.w.m0
 apply mul_left_cancel₀ ndomN
 rw[<-y.w.mm,<-y.b,h,mul_zero,zero_mul,mul_zero]
theorem mm:y.c.n^2=f.b z*r.l*y.E:=by
 rw[y.c.m2,E]
 congr 1
 apply mul_left_cancel₀ ndomN
 rw[<-y.w.mm,<-y.b,<-y.lh,<-r.hl]
 ring
theorem aeq:Ndom.derivative*f.a z*y.E=y.A^4+Ndom*y.β^4:=by
 rw[A,β,y.c.a4,E,y.a,y.w.md,add_assoc,CharTwo.add_self_eq_zero,add_zero]
theorem beq:y.m^2=Ndom.derivative*(f.b z*r.l*y.E):=by
 rw[m,mul_pow,<-map_pow,y.w.mg,<-y.w.md,y.mm]
theorem qeq:y.Q^2=(f.a z*(f.H*f.b z)).derivative:=by rw[y.a,y.b];exact y.w.q2
theorem qmu:y.Q*r.l*y.E=y.c.n*y.A^2:=by rw[y.lh];exact y.c.qh
theorem qd:y.Δ∣y.Q:=⟨_,y.w.qd⟩
theorem dd2:y.Δ^2=delta y.σ:=y.w.dd
theorem first:g.t∣y.A*(p.dd g z)+y.β*p.FF z/\
  g.t^2∣y.A^2*p.FF z^2+Ndom*y.β^2*(p.dd g z)^2+y.m*g.hz z*g.t:=by
 have md:IsUnit Ndom.derivative:=by
  rw[y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
 have ae:(C y.w.γ)^2*f.a z*y.E=y.A^4+Ndom*y.β^4:=by
  rw[<-map_pow,y.w.mg,<-y.w.md,y.aeq]
 have e:=s.vz_dvd z y.hz
 rw[g.dn,g.zEE] at e
 exact (uCTa _ _ _ _ _ _ _ _ _ _ _ _ _ _ md ae y.mm (p.jet g z) e).2
end wg0
end
section
theorem uCEN (M a β α κ:K[X]) (μ:K) (mn:μ≠0)
  (mh:hasseDeriv 2 M=κ*M.derivative) (e:C μ*a=α^4+M*β^4):
  L κ a=0:=by
 apply mul_left_cancel₀ (C_ne_zero.mpr mn)
 rw[mul_zero]
 have z:=congrArg (L κ) e
 unfold L at *
 simp only[map_add,unR,uku,derivative_mul,ufG,
  derivative_C,show hasseDeriv 2 (C μ)=0 by simp[hasseDeriv_C],mh,zero_mul,mul_zero,zero_add,add_zero] at z
 linear_combination z+κ*M.derivative*β^4*CharTwo.two_eq_zero (R:=K[X])
namespace wg0
variable {g:s.Square} {p:Parts (s:=s) r} {z:K}
variable (y:wg0 g p z)
theorem phase:
  y.J*(y.σ.R*g.t+delta y.σ*g.nz z)=g.t*y.E*Ndom:=by
 have d:Ndom.derivative≠0:=by rw[y.w.md];exact C_ne_zero.mpr y.w.mn
 have k:g.κ=y.w.κ:=mul_right_cancel₀ d (g.mh.symm.trans y.w.mh)
 have f0:L g.κ (f.a z*y.E)=0:=by
  apply uCEN Ndom _ y.β y.A _ y.w.μ y.w.mn g.mh
  rw[<-mul_assoc,<-y.w.md,y.aeq]
 have eq:=g.VcU r y.wide z y.hz y.zpj y.σ y.a y.b y.q0 y.mh1
 rw[k,y.w.oe,<-k,twist] at eq
 have d:=uCcg (f.a z) g.κ _ y.E _ _ _ _ _ _ _ _ y.en
  (low (r:=r)) y.zpj g.tn f0 y.mm eq
 apply mul_left_cancel₀ f.hn
 rw[J,<-r.hl]
 rw[y.hh] at d ⊢
 linear_combination loc (off y.σ)^2*d
theorem jn:y.J≠0:=by
 intro e
 have n:=y.phase
 rw[e,zero_mul] at n
 exact (mul_ne_zero (mul_ne_zero g.tn y.en) ndomN) n.symm
theorem jd:y.J.derivative=0:=by rw[J,derivative_mul,uc9,
  ukK,mul_zero,zero_mul,zero_add]
theorem uCTh:
  delta y.σ*y.J*f.H*g.hz z=g.t*(y.E*Ndom+y.J*(y.σ.R+delta y.σ*f.msg z)):=by
 have e:=y.phase
 rw[nz] at e
 linear_combination e-(g.t*y.J*(y.σ.R+delta y.σ*f.msg z))*CharTwo.two_eq_zero (R:=K[X])
theorem vder:
  g.t^2*r.l^4*(part s.V (C (z^q)^4)).derivative=
   Ndom^2*Ndom.derivative*p.FF z^4:=by
 have eq:Ndom^3*(p.FF z^4+Ndom*p.BB z^4)=
   (r.l*g.nz z)^4+g.t^2*r.l^4*part s.V (C (z^q)^4):=by
  rw[<-p.zw,<-r.hl]
  linear_combination r.l^4*g.qak z
 rw[show Ndom^3*(p.FF z^4+Ndom*p.BB z^4)=
   (Ndom^2*Ndom)*p.FF z^4+(Ndom*p.BB z)^4 by ring] at eq
 have e:=congrArg derivative eq
 rw[derivative_add,ufG,add_zero,derivative_mul,ufG,mul_zero,
  add_zero,derivative_mul,uc9,zero_mul,zero_add,derivative_add,
  ufG,zero_add,derivative_mul (f:=g.t^2*r.l^4),
  derivative_mul (f:=g.t^2),uc9,ufG,mul_zero,zero_mul,
  zero_add,zero_mul,zero_add] at e
 exact e.symm
theorem residue:
  delta y.σ*(Mi y.D 2*part s.V (C (z^q)^4)+Mi y.D 1*(g.nz z)^2+g.t^2*Mi y.D 0)=
  f.a z*y.σ.R*(part s.V (C (z^q)^4)).derivative:=by
 have e:y.D.gj 2*y.σ.R*part s.V (C (z^q)^4)+y.D.gj 1*y.σ.R*(g.nz z)^2 =
    g.t^2*(y.D.gj 0*y.σ.R):=by
  rw[<-y.a,<-y.b,<-y.q0]
  linear_combination y.σ.R*g.uBFM z y.hz
 have de:=congrArg derivative e
 rw[derivative_add,derivative_mul,uk2,derivative_mul (f:=y.D.gj 1*y.σ.R),
  uk2,uc9,mul_zero,add_zero,derivative_mul (f:=g.t^2),
  uc9,zero_mul,zero_add,uk2] at de
 rw[y.a]
 unfold Mi delta
 linear_combination -de+(y.σ.p.comp (X^2)*((y.D.Pj 2).comp (X^2)*part s.V (C (z^q)^4)+(y.D.Pj 1).comp (X^2)*(g.nz z)^2))*CharTwo.two_eq_zero (R:=K[X])
end wg0
end
section
structure zyK where
 l:K[X]
 m:K[X]
 ln:l.natDegree<4
 eq:Ndom=l+m^4
theorem root4:Nonempty zyK:=by
 obtain ⟨l,m,_,ln,_,eq⟩:=usP 2 (by decide)
 exact ⟨⟨l,m,ln,eq⟩⟩
namespace wg0
variable {g:s.Square} {p:Parts (s:=s) r} {z:K}
variable (y:wg0 g p z)
def u (k:zyK):=y.A+k.m*y.β
theorem lo (k:zyK):
  Ndom.derivative*f.a z*y.E=y.u k^4+k.l*y.β^4:=by
 rw[y.aeq,u,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow,k.eq];ring
theorem acaps:
  (f.a z).natDegree<=371107/\r.l.natDegree<=105441/\y.E.natDegree<=136523/\
  (Twin.core47 (f.a z)).natDegree<=88162/\
  (Twin.core47 (f.a z)).natDegree+2*y.E.natDegree<=289947/\cost y.D<=371107:=by
 obtain ⟨_,c,e,_,_,t,_,g,_⟩:=y.w.u4d y.unpaid
 rw[y.a]
 exact ⟨(degABC _).1.trans t,r.ld,e,c,g,t⟩
theorem uD0a (k:zyK):
  4*(y.u k).natDegree+2097163+8*y.D.n3<=8*(cost y.D+r.l.natDegree):=by
 have b:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,E,β,<-y.w.js,y.c.jj,<-pow_mul]
 have bd:=congrArg natDegree b
 rw[natDegree_pow] at bd
 have d:=natDegree_derivative_le (f.a z*y.E)
 have b0:=natDegree_mul_le (p:=f.a z) (q:=y.E)
 have m:=natDegree_mul_le (p:=Ndom.derivative*f.a z) (q:=y.E)
 have mm:=natDegree_mul_le (p:=Ndom.derivative) (q:=f.a z)
 have nd:Ndom.derivative.natDegree=0:=by rw[y.w.md,natDegree_C]
 rw[nd] at mm
 have lo:y.u k^4=Ndom.derivative*f.a z*y.E+k.l*y.β^4:=by
  rw[y.lo k,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have u:=natDegree_add_le (Ndom.derivative*f.a z*y.E) (k.l*y.β^4)
 rw[<-lo,natDegree_pow] at u
 have h:=natDegree_mul_le (p:=k.l) (q:=y.β^4)
 rw[natDegree_pow] at h
 have l:=k.ln
 have a:=(degABC y.D).1
 rw[<-y.a] at a
 have sy:=y.w.cap.syz
 have raw:=y.w.cap.raw
 rw[<-y.lh] at sy raw
 unfold E at *
 omega
theorem bcaps (k:zyK):
  (y.u k).natDegree<=126907/\y.β.natDegree<=126907/\
  4*y.A.natDegree=2097152+4*y.β.natDegree:=by
 obtain ⟨a,_,e,_⟩:=y.acaps
 have b:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,E,β,<-y.w.js,y.c.jj,<-pow_mul]
 have bd:4*y.β.natDegree<=507630:=by
  rw[<-natDegree_pow,b]
  exact ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans (Nat.add_le_add a e))
 have dn:Ndom.derivative.natDegree=0:=by rw[y.w.md,natDegree_C]
 have s:(Ndom.derivative*f.a z*y.E).natDegree<=507630:=by
  refine natDegree_mul_le.trans (Nat.add_le_add (show (Ndom.derivative*f.a z).natDegree<=371107 from ?_) e)
  exact natDegree_mul_le.trans (by rw[dn,zero_add];exact a)
 have v:=zw3 _ _ _ y.aeq (s.trans (by decide)) y.bn
 have lo:y.u k^4=Ndom.derivative*f.a z*y.E+k.l*y.β^4:=by
  rw[y.lo k,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have u:=natDegree_add_le (Ndom.derivative*f.a z*y.E) (k.l*y.β^4)
 rw[<-lo,natDegree_pow] at u
 have h:=natDegree_mul_le (p:=k.l) (q:=y.β^4)
 rw[natDegree_pow] at h
 have l:=k.ln
 exact ⟨by omega,by omega,v.2⟩
theorem cgdiv {F:Type*} [Field F] {a b e:F[X]} (d0:e∣a*b) (d1:e∣a.derivative*b):
  e∣Twin.core47 a*b:=by
 rw[Twin.core47,EuclideanDomain.gcd_eq_gcd_ab,add_mul,mul_right_comm a,
    mul_right_comm a.derivative]
 exact dvd_add (dvd_mul_of_dvd_left d0 _) (dvd_mul_of_dvd_left d1 _)
theorem cgdvd {F:Type*} [Field F] (a:F[X]):Twin.core47 a∣a:=EuclideanDomain.gcd_dvd_left _ _
theorem uArN {F:Type*} [Field F] (a:F[X]):∃ u v:F[X],Twin.core47 a=a*u+a.derivative*v:=by
 exact ⟨_,_,EuclideanDomain.gcd_eq_gcd_ab _ _⟩
theorem cgne {F:Type*} [Field F] {a:F[X]} (an:a≠0):Twin.core47 a≠0:=by
 intro n
 exact an (zero_dvd_iff.mp (n ▸ cgdvd a))
theorem ldiv (k:zyK) (e:K[X]) (da:e∣y.u k) (db:e∣y.β):
  e.natDegree<=58775/\3*e.natDegree<=(Twin.core47 (y.D.gj 2)).natDegree+y.E.natDegree:=by
 obtain ⟨_,_,_,_,cap,_⟩:=y.acaps
 have u:IsUnit Ndom.derivative:=by rw[y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
 have d:e^4∣f.a z*y.E:=u.dvd_mul_left.mp (by
  rw[<-mul_assoc,y.lo k];exact dvd_add (pow_dvd_pow_of_dvd da _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd db _) _))
 have dd:e^4∣(f.a z*y.E).derivative:=by
  obtain ⟨a,ea⟩:=d
  rw[ea,derivative_mul,ufG,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have s0:e^4∣(f.a z).derivative*y.E^2:=by
  have:=dvd_sub (dvd_mul_of_dvd_right dd y.E) (dvd_mul_of_dvd_left d y.E.derivative)
  rw[derivative_mul,show y.E*((f.a z).derivative*y.E+f.a z*y.E.derivative)-
   f.a z*y.E*y.E.derivative=(f.a z).derivative*y.E^2 by ring] at this
  exact this
 have s1:e^4∣f.a z*y.E^2:=by rw[pow_two,<-mul_assoc];exact dvd_mul_of_dvd_left d _
 have t:=cgdiv s1 s0
 have cn:=cgne (f.an z y.hz)
 have h:=natDegree_le_of_dvd t (mul_ne_zero cn (pow_ne_zero _ y.en))
 rw[natDegree_mul cn (pow_ne_zero _ y.en),natDegree_pow,natDegree_pow] at h
 have d3:e^3∣f.a z*y.E:=dvd_trans (pow_dvd_pow _ (show 3<=4 from by decide)) d
 have h3:e^3∣(f.a z).derivative*y.E:=by
  let i:=algebraMap K (AlgebraicClosure K)
  have an:=f.an z y.hz
  have en:e≠0:=by
   intro ez
   rw[ez,zero_pow (by decide:4≠0)] at d
   exact mul_ne_zero an y.en (zero_dvd_iff.mp d)
  apply utX i (pow_ne_zero _ en)
  intro x nz
  have v:=vdvd i x (mul_ne_zero an y.en) d
  rw[vpow i x en,vmul i x an y.en] at v
  have dn:=left_ne_zero_of_mul nz
  have b:=(a4 i x (f.a z)).deriv dn
  have a:=vnn i x (f.a z).derivative
  have l:=vnn i x y.E
  rw[vpow i x en,vmul i x dn y.en]
  omega
 have q:=natDegree_le_of_dvd (cgdiv d3 h3) (mul_ne_zero cn y.en)
 rw[natDegree_mul cn y.en,natDegree_pow] at q
 rw[y.a] at q h
 exact ⟨(y.w.uCNF y.unpaid _ q h).1,q⟩
end wg0
end
namespace wg0
variable {g:s.Square} {p:Parts (s:=s) r} {z:K}
variable (y:wg0 g p z)
theorem rd:
  y.σ.R.natDegree<=2*y.Δ.natDegree+1048575+over47 y.σ:=by
 have e:=congrArg natDegree y.dd2
 rw[natDegree_pow] at e
 unfold over47
 norm_num[wY] at *
 omega
theorem qbound (k:zyK):
  2*y.m.natDegree+4*y.β.natDegree+over47 y.σ<=2*(cost y.D+r.l.natDegree+y.E.natDegree):=by
 obtain ⟨a,l,e,_,_,t⟩:=y.acaps
 obtain ⟨_,_,u⟩:=y.bcaps k
 have q:=congrArg natDegree y.qmu
 rw[natDegree_mul (mul_ne_zero y.qn (low (r:=r))) y.en,natDegree_mul y.qn (low (r:=r)),
  natDegree_mul y.c.nn (pow_ne_zero _ y.an),natDegree_pow] at q
 have mn:y.m.natDegree=y.c.n.natDegree:=by rw[m,natDegree_mul y.w.γn y.c.nn,natDegree_C,zero_add]
 have cb:2*y.Q.natDegree+over47 y.σ<=2097152+2*cost y.D:=by
  obtain ⟨a,b,c⟩:=degABC y.D
  by_cases h:over47 y.σ=0
  ·have hq:=natDegree_derivative_le (y.D.gj 2*y.D.gj 1)
   rw[<-y.w.q2,natDegree_pow] at hq
   have g:=natDegree_mul_le (p:=y.D.gj 2) (q:=y.D.gj 1)
   unfold Q
   norm_num[wY] at b
   omega
  have rr:y.σ.R≠0:=by intro n;apply h;rw[over47,n,natDegree_zero];omega
  have r0:y.σ.R.natDegree=(delta y.σ).natDegree+1048575+over47 y.σ:=by
   unfold over47 at *
   norm_num[wY] at *
   omega
  have op:y.Q^2*y.σ.R=delta y.σ*(y.D.gj 2*Mi y.D 1+y.D.gj 1*Mi y.D 2):=by
   rw[Q,y.w.q2,derivative_mul]
   have h1:=uk2 y.σ 1
   have h2:=uk2 y.σ 2
   rw[derivative_mul] at h1 h2
   unfold delta Mi
   linear_combination y.D.gj 2*h1+y.D.gj 1*h2-y.D.gj 2*y.D.gj 1*y.σ.R.derivative*CharTwo.two_eq_zero (R:=K[X])
  have db:=natDegree_mul_le (p:=delta y.σ) (q:=y.D.gj 2*Mi y.D 1+y.D.gj 1*Mi y.D 2)
  rw[<-op,natDegree_mul (pow_ne_zero _ y.qn) rr,natDegree_pow] at db
  have d:=natDegree_add_le (y.D.gj 2*Mi y.D 1) (y.D.gj 1*Mi y.D 2)
  have d1:=natDegree_mul_le (p:=y.D.gj 2) (q:=Mi y.D 1)
  have d2:=natDegree_mul_le (p:=y.D.gj 1) (q:=Mi y.D 2)
  have b1:=y.D.ulA 1
  have b2:=y.D.ulA 2
  norm_num[Mi,ujX,wY,cost] at db d1 d2 d a b t b1 b2 ⊢
  omega
 omega
theorem u7Z (k:zyK):
  2*y.Δ.natDegree+over47 y.σ<=742214/\
  2*y.J.natDegree+4*y.Δ.natDegree+3*over47 y.σ+4*y.β.natDegree+8*y.D.n3+10<=
  8*(cost y.D+r.l.natDegree)+2*y.E.natDegree:=by
 have short:=y.w.cap.short
 have short63:=y.w.width63
 rw[<-y.lh] at short63
 have v:=(y.w.u4d y.unpaid).2.2.2.2.1
 have l:=y.w.cap.syz
 rw[<-y.lh,<-y.dd2,natDegree_pow] at l
 rw[<-y.lh] at short
 have a:=(degABC y.D).1
 rw[<-y.a] at a
 have m:=y.qbound k
 have mn:y.m.natDegree=y.c.n.natDegree:=by rw[wg0.m,natDegree_mul y.w.γn y.c.nn,natDegree_C,zero_add]
 have j:=natDegree_mul_le (p:=loc (off y.σ)^2) (q:=(f.a z*r.l*y.c.n).derivative)
 change y.J.natDegree<=_ at j
 rw[natDegree_pow] at j
 have s:=natDegree_derivative_le (f.a z*r.l*y.c.n)
 have x:=natDegree_mul_le (p:=f.a z*r.l) (q:=y.c.n)
 have x2:=natDegree_mul_le (p:=f.a z) (q:=r.l)
 constructor<;>omega
theorem joint (k:zyK):
  2*y.Δ.natDegree+over47 y.σ<=742214/\
  2*y.J.natDegree+4*y.Δ.natDegree+3*over47 y.σ+4*y.β.natDegree<=
  2604786+2*y.E.natDegree:=by
 have h:=y.u7Z k
 have sh:=y.w.width63
 rw[<-y.lh] at sh
 have v:=(y.w.u4d y.unpaid).2.2.2.2.1
 exact ⟨h.1,by omega⟩
theorem big {B κ:ℕ} (k:zyK) (ud:2*(g.nz z).natDegree+B+2*r.l.natDegree<=2097148+4*κ):
  (1048577+y.E.natDegree<= y.J.natDegree+2*y.Δ.natDegree+over47 y.σ/\
    4*y.β.natDegree+over47 y.σ<=507632)\/
  (2097156+2*(g.t.natDegree+r.l.natDegree)+B+2*y.E.natDegree<=2*y.J.natDegree+4*y.Δ.natDegree+4*κ):=by
 have d:=natDegree_mul_le (p:=y.J) (q:=y.σ.R*g.t+delta y.σ*g.nz z)
 rw[y.phase,natDegree_mul (mul_ne_zero g.tn y.en) ndomN,
  natDegree_mul g.tn y.en,udu] at d
 have a:=natDegree_add_le (y.σ.R*g.t) (delta y.σ*g.nz z)
 have b:=natDegree_mul_le (p:=y.σ.R) (q:=g.t)
 have c:=natDegree_mul_le (p:=delta y.σ) (q:=g.nz z)
 rw[<-y.dd2,natDegree_pow] at c
 rw[<-y.dd2] at a d
 have r:=y.rd
 have w:=y.joint k
 omega
end wg0
section
structure Measure (t B j d o β m w k l v:ℤ):Prop where
 nn:0<= o/\0<= B/\0<= w/\0<= m/\0<= v/\0<= l
 tcap:2*t+B<=4*k
 bcap:B<=435850
 dcap:2*d+o+4*v+5<=2*k
 bdcap:β<=126907
 wcap:4*w+2097156+B<=2*t+4*k
 lower:(1048577+m<= j+2*d+o/\4*β+o<=507632)\/2097156+2*t+B+2*m<=2*j+4*d+4*k
 caps:k<=371107/\l<=105441/\m<=136523/\3*v<= m
 wid:1000*k+266*l<=317135000+1186*v
 joint:m+2097166+8*v<=7*k+l
 u7Z:2*j+4*d+3*o+4*β+8*v+10<=8*k+2*m
end
section
theorem uCTi (a b l t d Fp M h v L0:K[X]) (tn:t≠0)
  (jet:t^2*(l*v)=Fp^4+M*d^4) (row:t^2∣a*v+b*h^2)
  (fdiv:t∣L0*Fp) (ddiv:t∣L0*d):t^2∣l*b*L0^4*h^2:=by
 have dv:t^2∣l*v*L0^4:=by
  apply (mul_dvd_mul_iff_left (pow_ne_zero 2 tn)).mp
  rw[<-mul_assoc,jet,show t^2*t^2=t^4 by ring,
   show (Fp^4+M*d^4)*L0^4=(L0*Fp)^4+M*(L0*d)^4 by ring]
  exact dvd_add (pow_dvd_pow_of_dvd fdiv _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ddiv _) _)
 have:=dvd_sub (dvd_mul_of_dvd_left row (l*L0^4)) (dvd_mul_of_dvd_left dv a)
 rw[show (a*v+b*h^2)*(l*L0^4)-l*v*L0^4*a=l*b*L0^4*h^2 by ring] at this
 exact this
variable {F:Type*} [Field F] (i:K→+* F) (x:F)
theorem uCNp (x1 x2 z1 z2 w:K[X]) (x1n:x1≠0) (z1n:z1≠0)
  (eq:x1*x2=z1*(z2+w)) (z2n:z2≠0)
  (wx:At4 i x w (v4 i x z2+1)):
  x2≠0/\v4 i x x1+v4 i x x2=v4 i x z1+v4 i x z2:=by
 have u:z2+w≠0:=by
  intro e
  have d:=(eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _)
  rw[d] at wx
  exact (by have:=wx z2n;omega)
 have n:x2≠0:=right_ne_zero_of_mul (eq.symm ▸ mul_ne_zero z1n u)
 have v:v4 i x (z2+w)=v4 i x z2:=by
  by_cases wn:w=0
  ·rw[wn,add_zero]
  have b:=wx wn
  rw[(vtri i x u z2n wn rfl).2 (by omega)]
  omega
 rw[<-vmul i x x1n n,eq,vmul i x z1n u,v]
 exact ⟨n,rfl⟩
namespace wg0
variable {g:s.Square} {p:Parts (s:=s) r} {z:K}
variable (y:wg0 g p z)
theorem zHQ:v4 i x y.J%2=0:=by
 obtain ⟨a,b⟩:=(uiP _).mp y.jd
 have n:a≠0:=fun h=>y.jn (by rw[b,h,zero_pow (by decide:2≠0)])
 rw[b,vpow i x n]
 omega
theorem hcharge (high:v4 i x Ndom+v4 i x y.E< v4 i x y.J):
  g.hz z≠0/\v4 i x g.t+v4 i x y.E+v4 i x r.l=
   2*v4 i x y.Δ+v4 i x y.J+v4 i x (g.hz z):=by
 have e:=y.uCTh
 have a:At4 i x (y.J*(y.σ.R+delta y.σ*f.msg z)) (v4 i x (y.E*Ndom)+1):=by
  rw[vmul i x y.en ndomN]
  exact ((a4 i x y.J).mul (a40 i x _)).weaken (by omega)
 obtain ⟨n,b⟩:=uCNp i x _ _ _ _ _ (mul_ne_zero (mul_ne_zero y.dn' y.jn) f.hn)
  g.tn e (mul_ne_zero y.en ndomN) a
 rw[vmul i x (mul_ne_zero y.dn' y.jn) f.hn,vmul i x y.dn' y.jn,
  <-y.dd2,vpow i x y.dn,vmul i x y.en ndomN,<-r.hl,vmul i x f.hn (low (r:=r))] at b
 exact ⟨n,by omega⟩
theorem high (high:v4 i x Ndom+v4 i x y.E< v4 i x y.J)
  {L0:K[X]} (ln:L0≠0)
  (fd:g.t∣L0*p.FF z) (dd:g.t∣L0*p.dd g z):
  2*v4 i x y.J+4*v4 i x y.Δ <=
   4*v4 i x L0+v4 i x (f.b z)+2*v4 i x y.E+3*v4 i x r.l:=by
 obtain ⟨hn,hc⟩:=y.hcharge i x high
 have e:=s.vz_dvd z y.hz
 rw[g.dn,g.zEE] at e
 have div:=uCTi _ _ _ _ _ _ _ _ _ _ g.tn (p.jet g z) e fd dd
 have l:=low (r:=r)
 have d:=vdvd i x (mul_ne_zero (mul_ne_zero (mul_ne_zero l y.zpj) (pow_ne_zero _ ln))
  (pow_ne_zero _ hn)) div
 rw[vpow i x g.tn,vmul i x (mul_ne_zero (mul_ne_zero l y.zpj) (pow_ne_zero _ ln)) (pow_ne_zero _ hn),
  vmul i x (mul_ne_zero l y.zpj) (pow_ne_zero _ ln),vmul i x l y.zpj,vpow i x ln,vpow i x hn] at d
 omega
end wg0
end
section
variable {F:Type*} [Field F] (i:K→+* F) (x:F)
namespace wg0
variable {g:s.Square} {p:Parts (s:=s) r} {z:K}
variable (y:wg0 g p z)
theorem vmn:v4 i x y.m=v4 i x y.c.n:=by rw[m,vmul i x y.w.γn y.c.nn,vconst,zero_add]
theorem vmb:2*v4 i x y.m=v4 i x (f.b z)+v4 i x r.l+v4 i x y.E:=by
 have e:=congrArg (v4 i x) y.mm
 rw[vpow i x y.c.nn,vmul i x (mul_ne_zero y.zpj (low (r:=r))) y.en,
  vmul i x y.zpj (low (r:=r)),<-y.vmn i x] at e
 exact e
theorem vqa:4*v4 i x y.A+v4 i x (f.b z) =
  v4 i x (f.a z*(f.H*f.b z)).derivative+v4 i x r.l+v4 i x y.E:=by
 have e:=congrArg (v4 i x) y.qmu
 rw[vmul i x (mul_ne_zero y.qn (low (r:=r))) y.en,vmul i x y.qn (low (r:=r)),
  vmul i x y.c.nn (pow_ne_zero _ y.an),vpow i x y.an,<-y.vmn i x] at e
 rw[<-y.qeq,vpow i x y.qn]
 have:=y.vmb i x
 omega
theorem va:v4 i x (f.a z)+v4 i x y.m<= v4 i x y.J+1:=by
 have u:=((a40 i x (loc (off y.σ)^2)).mul
  (((a4 i x (f.a z)).mul (a40 i x r.l)).mul (a4 i x y.c.n)).deriv)
 rw[y.vmn i x];have h:=u y.jn;unfold J;omega
theorem vj:v4 i x y.J<= v4 i x g.t+v4 i x y.E+v4 i x Ndom:=by
 have dv:y.J∣g.t*y.E*Ndom:=⟨_,y.phase.symm⟩
 have h:=vdvd i x (mul_ne_zero (mul_ne_zero g.tn y.en) ndomN) dv
 rw[vmul i x (mul_ne_zero g.tn y.en) ndomN,vmul i x g.tn y.en] at h;exact h
theorem uCYm (nt:v4 i x g.t=0) (nm:v4 i x Ndom=0) (d:0< v4 i x y.Δ):
  2*v4 i x (f.a z)+2*v4 i x y.σ.R+2*v4 i x y.J<=
   3*v4 i x y.E+2*v4 i x (Twin.core47 (f.a z)):=by
 have d2:0< v4 i x (delta y.σ):=by rw[<-y.dd2,vpow i x y.dn];omega
 obtain ⟨rn,rp⟩:=dR_mul i x y.σ d2
 have an:=f.an z y.hz
 have cr:v4 i x (f.a z)-1<=v4 i x (Twin.core47 (f.a z)):=by
  apply (show At4 i x (Twin.core47 (f.a z)) (v4 i x (f.a z)-1) from ?_) (cgne an)
  obtain ⟨g₁,g₂,h₁⟩:=uArN (f.a z)
  rw[h₁]
  apply At4.add
  ·apply At4.weaken ((a4 i x (f.a z)).mul (a40 i x _))
   omega
  apply At4.weaken ((a4 i x (f.a z)).deriv.mul (a40 i x _))
  omega
 have cn:=vnn i x (Twin.core47 (f.a z))
 have bound:v4 i x y.J+v4 i x y.σ.R<=v4 i x y.E:=by
  have h:At4 i x (y.σ.R*g.t+delta y.σ*g.nz z) (v4 i x y.σ.R):=by
   apply At4.add
   ·apply At4.weaken ((a4 i x y.σ.R).mul (a40 i x g.t))
    omega
   apply At4.weaken ((a4 i x (delta y.σ)).mul (a40 i x (g.nz z)))
   omega
  have v:=(a4 i x y.J).mul h
  rw[y.phase] at v
  have b:=v (mul_ne_zero (mul_ne_zero g.tn y.en) ndomN)
  rw[vmul i x (mul_ne_zero g.tn y.en) ndomN,vmul i x g.tn y.en] at b
  omega
 have a:=y.va i x
 have j:=y.vj i x
 have m:=vnn i x y.m
 have n:=vnn i x (f.a z)
 have e:=vnn i x y.E
 by_cases ep:2<=v4 i x y.E
 ·omega
 have:=y.zHQ i x
 have mv:=y.vmb i x
 have:=vnn i x (f.b z)
 have:=vnn i x r.l
 have ar:=vparity i x y.σ d2
 rw[<-y.a] at ar
 have rp0:=vnn i x y.σ.R
 omega
theorem zGU:delta y.σ∣f.a z*y.σ.R*(Ndom^2*p.FF z^4):=by
 have un:IsUnit Ndom.derivative:=by rw[y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
 apply un.dvd_mul_left.mp
 rw[show Ndom.derivative*(f.a z*y.σ.R*(Ndom^2*p.FF z^4))=
  g.t^2*r.l^4*(f.a z*y.σ.R*(part s.V (C (z^q)^4)).derivative) by
   linear_combination -(f.a z*y.σ.R)*(vder (g:=g) (p:=p) (z:=z))]
 rw[<-y.residue]
 exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
theorem moving (nt:v4 i x g.t=0) (nm:v4 i x Ndom=0) (fn:p.FF z≠0):
  4*v4 i x y.Δ+2*v4 i x y.J<=8*v4 i x (p.FF z)+3*v4 i x y.E+2*v4 i x (Twin.core47 (f.a z)):=by
 have hc:=vnn i x (Twin.core47 (f.a z))
 by_cases d:0< v4 i x y.Δ
 case neg=>have:=vnn i x (p.FF z);have h:=vnn i x y.E;have:=y.vj i x;omega
 have r:=(dR_mul i x y.σ (by rw[<-y.dd2,vpow i x y.dn];omega)).1
 have an:=f.an z y.hz
 have mn:=pow_ne_zero 2 ndomN
 have ff:=pow_ne_zero 4 fn
 have a:=vdvd i x (mul_ne_zero (mul_ne_zero an r) (mul_ne_zero mn ff)) y.zGU
 rw[<-y.dd2,vpow i x y.dn,vmul i x (mul_ne_zero an r) (mul_ne_zero mn ff),
   vmul i x an r,vmul i x mn ff,vpow i x fn,vpow i x ndomN] at a
 have h:=y.uCYm i x nt nm d
 omega
end wg0
end
section
theorem uCPW (a b c t n v P Q R:K[X])
  (row:a*v+b*n^2=t^2*c)
  (p:P^2=(a*c).derivative)
  (q:Q^2=(a*b).derivative)
  (r:R^2=(b*c).derivative):
  t^4*(P^2+Q*R)^2=Q^4*(n^4+t^2*v)+Q^2*a*b*t^2*v.derivative+a^4*v.derivative^2:=by
 have E1:(a*b)*n^2+a^2*v=t^2*(a*c):=by linear_combination a*row
 have E2:(a*b)*v+b^2*n^2=t^2*(b*c):=by linear_combination b*row
 have e1:=congrArg derivative E1
 have e2:=congrArg derivative E2
 rw[derivative_add,derivative_mul (f:=a*b),<-q,uc9,mul_zero,add_zero,
  derivative_mul (f:=a^2),uc9,zero_mul,zero_add,
  derivative_mul (f:=t^2),uc9,zero_mul,zero_add,<-p] at e1
 rw[derivative_add,derivative_mul (f:=a*b),<-q,derivative_mul (f:=b^2),
  uc9,uc9,zero_mul,mul_zero,zero_add,add_zero,
  derivative_mul (f:=t^2),uc9,zero_mul,zero_add,<-r] at e2
 have E:=congrArg (fun x:K[X]=>x^2) e1
 change (Q^2*n^2+a^2*v.derivative)^2=(t^2*P^2)^2 at E
 rw[add_pow_char _ _ 2] at E
 rw[add_pow_char _ _ 2]
 linear_combination -E-Q^2*t^2*e2
theorem uCPV (a b t N W V Fp A G μ q l H:K[X]) (nn:N≠0)
  (hl:H*l=N) (Wf:l*W=Fp^4)
  (jet:t^2*l^4*V=N^2*μ*Fp^4)
  (id:t^4*(H^2*A)^2=q^4*(H^3*W)+q^2*a*(H*b)*t^2*V+a^4*V^2)
  (qq:(q*l)^2=μ*a*(b*l)+N*G^2):
  (t^4*l^2*A)^2=(q*l*G*Fp^2*t^2)^2+μ^2*a^4*Fp^8:=by
 have x:t^4*l^8*(H^3*W)=t^4*l^4*N^3*Fp^4:=by rw[<-hl,<-Wf];ring
 have y:t^4*l^8*(q^2*a*(H*b)*t^2*V)=t^4*l^3*q^2*a*b*N^3*μ*Fp^4:=by
  rw[<-hl] at jet ⊢
  linear_combination t^4*l^4*q^2*a*(H*b)*jet
 have y2:t^4*l^8*V^2=N^4*μ^2*Fp^8:=by
  rw[show t^4*l^8*V^2=(t^2*l^4*V)^2 by ring,jet];ring
 have e:(q*l)^2+μ*a*(b*l)=N*G^2:=by
  rw[qq,add_comm (μ*a*(b*l)),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have z:l^8*H^4=l^4*N^4:=by rw[<-hl];ring
 apply mul_left_cancel₀ (pow_ne_zero 4 nn)
 linear_combination t^4*l^8*id+q^4*x+y+a^4*y2-t^8*A^2*z+
  (q*l)^2*t^4*N^3*Fp^4*e
end
section
include g in
theorem uBQO (z:K) (hz:z∈S):s.wz z≠0:=by
 intro n
 apply f.noRoot z hz (g.nz z) _ g.tn
 rw[g.zzQ z hz,n,mul_zero]
namespace Parts
include g in
theorem uBQd (z:K):(r.l*s.wz z).natDegree+4*r.l.natDegree<=721516:=by
 have b:=part_deg (n:=721516-5*r.l.natDegree) (A:=s.W)
  (fun i=>by have:=g.W60 r i;omega) (z^q) 4
 have h:s.wz z=part s.W (C (z^q)^4):=by
  rw[wz,zc47,<-pow_mul]
 rw[h]
 have d:=natDegree_mul_le (p:=r.l) (q:=part s.W (C (z^q)^4))
 have:=r.ld
 omega
include g in
theorem qzi (z:K):(r.l*s.wz z).natDegree<=721516:=by
 have:=uBQd (r:=r) g z;omega
include g in
theorem fn (z:K) (hz:z∈S):p.FF z≠0:=by
 by_cases n:p.BB z=0
 ·intro a
  have d:r.l*s.wz z≠0:=mul_ne_zero (wg0.low (r:=r)) (uBQO (g:=g) z hz)
  apply d;rw[p.zw,n,a];simp
 ·exact (zw3 _ _ _ (p.zw z) (qzi g z) n).1
theorem fd (z:K):g.t∣(p.FF z)^2:=by
 rw[FF,part,add_pow_char _ _ 2,mul_pow]
 exact dvd_add (p.adiv g _) (dvd_mul_of_dvd_right (p.adiv g _) _)
include g in
theorem pair (z y:K):p.FF z*p.BB y=p.FF y*p.BB z:=by
 unfold FF BB part
 linear_combination (C (y^q)-C (z^q))*p.qcs g 0 1
end Parts
theorem uDAm (T A0 l Fq μ a G Q:K[X])
  (tn:T≠0) (gn:G≠0) (qn:Q≠0) (fn:Fq≠0) (vd:T∣Fq^2)
  (fd:4*Fq.natDegree+4*l.natDegree<=729256) (ad:a.natDegree<=325600+G.natDegree) (ld:l.natDegree<=105441)
  (cap:A0.natDegree<=2*(325600+G.natDegree)) (md:μ.natDegree=0)
  (qd:Q.natDegree=1048576+G.natDegree)
  (e:(T^4*l^2*A0)^2=(Q*G*Fq^2*T^2)^2+μ^2*a^4*Fq^8):False:=by
 have eq:(Q*G*Fq^2*T^2)^2=(T^4*l^2*A0)^2+μ^2*a^4*Fq^8:=by
  rw[e,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have v:=natDegree_add_le ((T^4*l^2*A0)^2) (μ^2*a^4*Fq^8)
 rw[<-eq,natDegree_pow,natDegree_mul (mul_ne_zero (mul_ne_zero qn gn) (pow_ne_zero _ fn))
  (pow_ne_zero _ tn),natDegree_mul (mul_ne_zero qn gn) (pow_ne_zero _ fn),
  natDegree_mul qn gn,natDegree_pow,natDegree_pow,natDegree_pow] at v
 have t:=natDegree_le_of_dvd vd (pow_ne_zero _ fn)
 have h:=natDegree_mul_le (p:=T^4*l^2) (q:=A0)
 have h0:=natDegree_mul_le (p:=T^4) (q:=l^2)
 have h1:=natDegree_mul_le (p:=μ^2*a^4) (q:=Fq^8)
 have h2:=natDegree_mul_le (p:=μ^2) (q:=a^4)
 simp only[natDegree_pow] at t h0 h1 h2
 omega
end
namespace wg0
variable {g:s.Square} {p:Parts (s:=s) r} {z:K}
variable (y:wg0 g p z)
def orig:=delta y.σ*loc (off y.σ)^2*y.w.C0
theorem uCHj:y.D.n3<=y.w.g.natDegree:=by
 let H:=Finset.univ.filter fun j:I=>3<=y.D.k j
 have div:loc H∣y.w.g:=by
  let i:=algebraMap K (AlgebraicClosure K)
  apply utX i (udS _)
  intro x gn
  by_cases pos:0<v4 i x (loc H)
  case neg=>exact (le_of_not_gt pos).trans (vnn ..)
  have dv:loc H∣Ndom:=by
   rw[uAXz]
   exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  have upper:=vdvd i x ndomN dv
  have simple:=vnode i x
  obtain ⟨j,hj,hx⟩:=vloc i x pos
  have jk:3<=y.D.k j:=(Finset.mem_filter.mp hj).2
  let ℓ:K[X]:=X-C (BinaryIRSProfile.domain j)
  have yn:ℓ≠0:=X_sub_C_ne_zero _
  have yl:0<v4 i x ℓ:=by
   apply (vroot i x yn).mpr
   rw[hx,veval];simp[ℓ]
  have prod:=mul_ne_zero ndomN y.w.m0
  have bn:y.D.gj 1≠0:=left_ne_zero_of_mul (show y.D.gj 1*loc (ub2.low y.D)^2≠0 by
   rw[y.w.mm];exact prod)
  have d:ℓ^3∣y.D.gj 1:=(pow_dvd_pow _ (by omega:3<=2*y.D.k j-3)).trans
    (ujA.ul2 (D:=y.D) j)
  have v:=vdvd i x bn d
  rw[vpow i x yn] at v
  have m:=(a4 i x (y.D.gj 1)).mul (a40 i x (loc (ub2.low y.D)^2))
  rw[y.w.mm] at m
  have mb:=m prod
  rw[vmul i x ndomN y.w.m0] at mb
  have h:=((a40 i x (y.D.gj 2)).mul (a4 i x y.w.m)).deriv
  rw[<-y.w.gg] at h
  have b:=h (pow_ne_zero _ gn)
  rw[vpow i x gn] at b
  omega
 have a:=natDegree_le_of_dvd div y.w.gn
 unfold ubN.n3
 exact (loc_deg H).symm.le.trans a
theorem kg67:cost y.D+r.l.natDegree<=325600+y.w.g.natDegree:=by
 have sh:=y.w.width63
 rw[<-y.lh] at sh
 have v:=(y.w.u4d y.unpaid).2.2.2.2.1
 have tr:=y.uCHj
 omega
theorem opcap:y.orig.natDegree<=2*(325600+y.w.g.natDegree):=by
 have kg:=y.kg67
 obtain ⟨_,l,_,_,_,t⟩:=y.acaps
 have sh:=y.w.cap.short
 have wt:=y.w.uAnS
 rw[<-y.lh] at wt
 rw[<-y.lh] at sh
 have v:=(y.w.u4d y.unpaid).2.2.2.2.1
 have b:=y.w.cd
 rw[<-y.lh] at b
 have a:=natDegree_mul_le (p:=delta y.σ*loc (off y.σ)^2) (q:=y.w.C0)
 have c:=natDegree_mul_le (p:=delta y.σ) (q:=loc (off y.σ)^2)
 rw[natDegree_pow] at c
 unfold orig
 omega
include y in
theorem bb:p.BB z≠0:=by
 intro b
 have fn:=p.fn g z y.hz
 have w:r.l*s.wz z=p.FF z^4:=by rw[p.zw,b,zero_pow (by decide:4≠0),mul_zero,add_zero]
 have fd:=Parts.uBQd (s:=s) (r:=r) g z
 rw[w,natDegree_pow] at fd
 have eq:=uCPW (f.a z) (f.H*f.b z) (f.c z) g.t (g.nz z)
  (part s.V (C (z^q)^4)) y.w.p y.w.q y.w.r (g.uBFM z y.hz)
  (by rw[y.a,y.q0];exact y.w.p2) (by rw[y.a,y.b];exact y.w.q2)
  (by rw[y.b,y.q0];exact y.w.r2)
 have ck:y.w.p^2+y.w.q*y.w.r=f.H^2*y.orig:=by rw[y.w.ck,y.hh,orig];ring
 rw[ck,<-g.qak z] at eq
 have mb:y.w.m=f.b z*r.l:=by
  apply mul_right_cancel₀ y.w.en
  rw[<-y.c.m2,y.mm,E]
 have qq:(y.w.q*r.l)^2=Ndom.derivative*f.a z*(f.b z*r.l)+Ndom*y.w.g^2:=by
  rw[y.w.md,y.a,<-mb,y.lh,y.w.qq]
 have iv:=uCPV _ _ _ _ _ _ _ _ _ _ _ _ _ ndomN r.hl w
  (vder (g:=g) (p:=p) (z:=z)) eq qq
 obtain ⟨_,l,_⟩:=y.acaps
 have a:(f.a z).natDegree<=325600+y.w.g.natDegree:=by
  rw[y.a]
  exact (degABC _).1.trans ((Nat.le_add_right _ _).trans y.kg67)
 exact uDAm g.t y.orig r.l (p.FF z) Ndom.derivative (f.a z) y.w.g y.w.Q
  g.tn y.w.gn y.w.nQ fn (p.fd g z) (fd.trans (by decide)) a l y.opcap (by rw[y.w.md,natDegree_C])
  (y.w.deg_Q y.w.gn) (by rw[Twin.Q,<-y.lh];exact iv)
end wg0
namespace Parts
include g
theorem tmin {z:K} (y:wg0 g p z):691168<=2*g.t.natDegree:=by
 by_contra! h
 have b (j:Fin 2):p.B j=0:=by by_contra n;have:=p.zF5 g j n;omega
 apply y.bb
 simp[BB,part,b]
theorem bd {z:K} (y:wg0 g p z) (j:Fin 2):
  4*(p.B j).natDegree+691168<=2*g.t.natDegree:=by
 by_cases n:p.B j=0
 ·rw[n,natDegree_zero];exact p.tmin g y
 ·have:=p.zF5 g _ n;omega
theorem bdz {z:K} (y:wg0 g p z):
  4*(p.BB z).natDegree+691168<=2*g.t.natDegree:=by
 have b:=natDegree_add_le (p.B 0) (C (z^q)*p.B 1)
 have t:=natDegree_mul_le (p:=C (z^q)) (q:=p.B 1)
 rw[natDegree_C] at t
 have b0:=p.bd g y 0
 have b1:=p.bd g y 1
 unfold BB part
 omega
theorem fdz {z:K} (y:wg0 g p z):(p.FF z).natDegree<=714480:=by
 have a:=(zw3 _ _ _ (p.zw z) (qzi g z) y.bb).2
 have b:=p.bdz g y
 have t:=g.XoA
 omega
end Parts
end
end Square
end udK
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthAbFibre47
end
