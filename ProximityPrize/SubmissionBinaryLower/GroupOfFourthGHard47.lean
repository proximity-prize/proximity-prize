import ProximityPrize.SubmissionBinaryLower.FourthAb47
import ProximityPrize.SubmissionBinaryLower.RootBudget67
set_option Elab.async false
set_option linter.all false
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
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
variable {u v:K→ K[X]} {i j:ℕ}
theorem mono (hu:ueG S i u) (k:i≤ j):ueG S j u:=by
 intro n
 obtain ⟨p,h,e⟩:=hu n
 exact ⟨p,h.trans k,e⟩
theorem congr (hu:ueG S i u) (k: ∀z∈S,u z=v z):ueG S i v:=by
 intro n
 obtain ⟨p,h,e⟩:=hu n
 exact ⟨p,h,fun z hz=> by rw[←k z hz,e z hz]⟩
theorem const (a:K[X]):ueG S 0 (fun _=> a):=by
 intro n
 exact ⟨C (a.coeff n),by simp,fun _ _=> (eval_C).symm⟩
theorem scalar (m:ℕ):ueG S m (fun z=> C (z^m)):=by
 intro n
 by_cases e:n=0
 ·exact ⟨X^m,by simp,fun z _=> by rw[coeff_C];simp[e]⟩
 exact ⟨0,by simp,fun z _=> by rw[coeff_C];simp[e]⟩
theorem add (hu:ueG S i u) (hv:ueG S j v):
  ueG S (max i j) (fun z=> u z+v z):=by
 intro n
 obtain ⟨p,h,e⟩:=hu n
 obtain ⟨r,h',e'⟩:=hv n
 refine ⟨p+r,(natDegree_add_le _ _).trans (max_le_max h h'),?_⟩
 intro z hz
 simp only[coeff_add,eval_add,e z hz,e' z hz]
theorem mul (hu:ueG S i u) (hv:ueG S j v):
  ueG S (i+j) (fun z=> u z*v z):=by
 intro n
 choose p h e using hu
 choose r h' e' using hv
 refine ⟨∑ a∈_root_.Finset.HasAntidiagonal.antidiagonal n,p a.1*r a.2,?_,?_⟩
 ·apply natDegree_sum_le_of_forall_le
  exact fun a _=> natDegree_mul_le.trans (Nat.add_le_add (h _) (h' _))
 ·intro z hz
  simp only[coeff_mul,eval_finsetSum,eval_mul,e _ z hz,e' _ z hz]
theorem deriv (hu:ueG S i u):ueG S i (fun z=> (u z).derivative):=by
 intro n
 obtain ⟨p,h,e⟩:=hu (n+1)
 refine ⟨p*C ((n+1:ℕ):K),natDegree_mul_le.trans (by simpa using h),?_⟩
 intro z hz
 simp[coeff_derivative,e z hz,mul_comm]
theorem pow (hu:ueG S i u) (m:ℕ):ueG S (m*i) (fun z=> (u z)^m):=by
 induction m with
 | zero=> simpa only [zero_mul,pow_zero] using (const (S:=S) 1)
 | succ m ih=> simpa only [Nat.succ_mul,pow_succ] using ih.mul hu
theorem interpolate (hu:ueG S i u) {T:Finset K} (sub:T⊆S) (many:i< T.card)
  (t:K) (ht:t∈S):
  u t = ∑ z∈T,C ((Lagrange.basis T id z).eval t)*(u z):=by
 apply Polynomial.ext
 intro n
 obtain ⟨p,pd,pe⟩:=hu n
 have intp:=Lagrange.eq_interpolate (s:=T) (v:=id) (f:=p)
  (Function.injective_id.injOn) ((degree_le_natDegree).trans_lt (by exact_mod_cast pd.trans_lt many))
 have h:=congrArg (fun p:K[X]=> p.eval t) intp
 simp only[Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,id_eq] at h
 simp only[finsetSum_coeff,coeff_C_mul,pe t ht]
 rw[h]
 exact Finset.sum_congr rfl fun z hz=> by rw[pe z (sub hz),mul_comm]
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
-- Keep the support size on both sides of the root degree comparison.
private theorem uDIK {a b c H n t p:K[X]}
  (an:a≠0) (ad:a.natDegree+2*t.natDegree+1719154≤H.natDegree)
  (bd:b.natDegree≤377998) (cd:c.natDegree≤2475146+H.natDegree) (hd:H.natDegree≤2097152)
  (pd:p.natDegree≤1048575) (e:a*n^4+H*b*n^2+c*t^2=0):
  (a*(t*p+n)).natDegree+620572<H.natDegree:=by
 have cap:a.natDegree+n.natDegree+620572<H.natDegree:=by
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
  (ad:a.natDegree+1719154≤H.natDegree) (bd:b.natDegree≤377998) (cd:c.natDegree≤2475146+H.natDegree)
  (hd:H.natDegree≤2097152) (hs:Squarefree H) (pd:p.natDegree≤1048575)
  (jd:H.natDegree≤J.natDegree+620572) (jh:J∣H)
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
 have dA:A.natDegree+2*t.natDegree+1719154≤H.natDegree:=by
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
-- The residual row has contact five at every site of multiplicity
-- at least three. Restoring the received value costs one order in Y,
-- hence four in its fourth power and two in its square.
theorem uBhY (D:ubN) (i:I) (hi:3≤D.k i) (Yp:K[X])
 (ey:Yp.eval (BinaryIRSProfile.domain i)=D.y i):
 (X-C (BinaryIRSProfile.domain i))^5∣D.gj 0+D.gj 2*Yp^4+D.gj 1*Yp^2:=by
 let π:=X-C (BinaryIRSProfile.domain i)
 let y:=D.y i
 have ep:π∣Yp+C y:=dvd_iff_isRoot.mpr (by rw[IsRoot,eval_add,eval_C,ey];exact CharTwo.add_self_eq_zero _)
 have a:π^1∣D.gj 2:=(pow_dvd_pow _ (by omega:1≤2*D.k i-5)).trans (D.utB i)
 have b:π^3∣D.gj 1:=(pow_dvd_pow _ (by omega:3≤2*D.k i-3)).trans
   (ujA.ul2 (D:=D) i)
 have c:π^5∣D.gj 2*C y^4+D.gj 1*C y^2+D.gj 0:=
  (pow_dvd_pow _ (by omega:5≤2*D.k i-1)).trans (recv47 D i)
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
 have rel:IsRelPrime (loc B) Q:=IsRelPrime.of_squarefree_mul (by rw[←e];exact uAGD _)
 have q:Q^3∣P:=(pow_dvd_pow_of_dvd (show Q∣loc A from ⟨loc B,by rw[e,mul_comm]⟩) 3).trans a
 rw[e,show (loc B*Q)^3*loc B^2=loc B^5*Q^3 by ring]
 exact rel.pow.mul_dvd b q

theorem uCQ9 (D:ubN) (A:Finset I) (Yp:K[X])
  (high:A=ugY D) (fit: ∀i∈A,Yp.eval (BinaryIRSProfile.domain i)=D.y i):
  loc A∣D.gj 1 ∧
  loc A^3∣D.gj 0+D.gj 2*Yp^4+D.gj 1*Yp^2 ∧
  loc A^2∣Mi D 1+(D.gj 1*Yp).derivative ∧
  loc A^4∣Mi D 0+Mi D 1*Yp^2+Mi D 2*Yp^4+
    ((D.gj 2*Yp^4+D.gj 1*Yp^2+D.gj 0)*Yp).derivative:=by
 have h (i:I) (hi:i∈A):2≤ D.k i:=(Finset.mem_filter.mp (high ▸ hi:i∈ugY D)).2
 have jet (i:I) (hi:i∈A):=uAhb D i (h i hi) Yp (fit i hi)
 refine ⟨?_,umV _ _ (fun i hi=> (jet i hi).1),
  umV _ _ (fun i hi=> (jet i hi).2.1),umV _ _ (fun i hi=> (jet i hi).2.2)⟩
 rw[←pow_one (loc A)]
 apply umV
 intro i hi
 rw[pow_one]
 exact dvd_iff_isRoot.mpr (upT i (h i hi))
theorem uCQ5 (D:ubN) (A:Finset I) (Yp:K[X])
  (high:A=ugY D) (fit: ∀i∈A,Yp.eval (BinaryIRSProfile.domain i)=D.y i):
  let J:=loc (A∩D.Az)
  (loc A).natDegree≤J.natDegree+620572∧J∣loc A∧J∣D.P+Yp∧J^3∣D.f1.eval D.P:=by
 intro J
 have sites (i:I) (hi:i∈A∩D.Az):i∈ugY D:=
  high ▸ (Finset.mem_inter.mp hi).1
 refine ⟨?_,?_,?_,?_⟩
 ·have u:=Finset.card_union_add_card_inter A D.Az
  have m:(A∪D.Az).card≤2097152:=
   (Finset.card_le_univ _).trans (by rw[BinaryLargeGap.index_card];decide)
  have k:1476580≤ D.Az.card:=le_trans (by decide) D.hAz_card
  unfold J;rw[loc_deg,loc_deg];omega
 ·rw[←pow_one J]
  apply umV
  intro i hi
  rw[pow_one]
  exact loc_factor i A (Finset.mem_inter.mp hi).1
 ·rw[←pow_one J]
  apply umV
  intro i hi
  obtain ⟨ha,hb⟩:=Finset.mem_inter.mp hi
  rw[pow_one,dvd_iff_isRoot,IsRoot,eval_add,fit i ha,D.hagree i hb,CharTwo.add_self_eq_zero]
 ·apply umV
  intro i hi
  have h:2≤ D.k i:=(Finset.mem_filter.mp (sites i hi)).2
  exact (pow_dvd_pow _ (by omega:3≤2*D.k i-1)).trans
    (D.uABc i (Finset.mem_inter.mp hi).2)
theorem uCQ6 (D:ubN) (A:Finset I) (b:K[X]) (hb:D.gj 1=loc A*b)
  (high:A=ugY D) (cap:cost D+(D.n0+D.n1)≤377998):
  (D.gj 2).natDegree≤377998∧b.natDegree≤377998∧(D.gj 0).natDegree≤4572298 ∧
  (Mi D 0).natDegree≤5620872∧(Mi D 1).natDegree≤3523722∧(Mi D 2).natDegree≤1426572:=by
 obtain ⟨a,d,c⟩:=degABC D
 have h:b.natDegree≤377998:=by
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
  (bt:B=Finset.univ.filter (fun j:I=>3≤D.k j))
  (cap:cost D+(D.n0+D.n1)≤(min 328105 (318431+21*D.n3/100))+D.n3):
  loc B∣D.gj 2∧loc B^2∣b ∧
  (D.gj 2).natDegree≤(min 328105 (318431+21*(loc B).natDegree/100))+(loc B).natDegree∧b.natDegree≤(min 328105 (318431+21*(loc B).natDegree/100))+(loc B).natDegree:=by
 have cnt:(loc B).natDegree=D.n3:=by
  rw[bt]
  unfold ubN.n3
  exact loc_deg (Finset.univ.filter (fun j:I=>3≤D.k j))
 have c (i:I) (h:i∈B):3≤D.k i:=by rw[bt] at h;exact (Finset.mem_filter.mp h).2
 refine ⟨?_,?_,?_,?_⟩
 ·rw[←pow_one (loc B)]
  apply umV
  intro j hj
  have:=c j hj
  exact (pow_dvd_pow _ (by omega:1≤2*D.k j-5)).trans (D.utB j)
 ·have e:loc B^3∣loc A*b:=by
   rw[←hb]
   apply umV
   intro j hj
   have:=c j hj
   exact (pow_dvd_pow _ (by omega:3≤2*D.k j-3)).trans
    (ujA.ul2 (D:=D) j)
  obtain ⟨p,hp⟩:=e
  have d:loc A∣loc B*p:=by
   apply ((uAGD A).dvd_pow_iff_dvd (by decide:3≠0)).mp
   rw[mul_pow]
   exact ⟨b*p^2,by rw[←mul_assoc,hp];ring⟩
  obtain ⟨r,hr⟩:=d
  exact ⟨r,mul_left_cancel₀ (udS A) (by rw[hp,show loc B^3*p=loc B^2*(loc B*p) by ring,hr];ring)⟩
 ·have:= (degABC D).1
  omega
 ·by_cases bn:b=0
  ·simp[bn]
  have d:=(degABC D).2.1
  have s:=D.n_sum_eq_N
  rw[hb,natDegree_mul (udS _) bn,loc_deg,high,uk0] at d
  norm_num[wY,N] at s d
  omega
theorem uA8g (S:Finset K) (q:ℕ) (D:K→ ubN) (A:Finset I)
  (Y0 Y1:K[X]) (hd:1981805≤ A.card)
  (high: ∀z∈S,A=ugY (D z))
  (fit: ∀z∈S,∀i∈A,(Y0+C (z^q)*Y1).eval (BinaryIRSProfile.domain i)=(D z).y i)
  (cap: ∀z∈S,cost (D z)+((D z).n0+(D z).n1)≤377998)
  (B:Finset I) (bt:∀z∈S,B=Finset.univ.filter (fun j:I=>3≤(D z).k j))
  (sh:∀z∈S,cost (D z)+((D z).n0+(D z).n1)≤(min 328105 (318431+21*(D z).n3/100))+(D z).n3)
  (cut:∀z∈S,0≤(D z).n0+(D z).n1→cost (D z)+((D z).n0+(D z).n1)≤min ((681581-((D z).n0+(D z).n1))/2) ((318431000-278*((D z).n0+(D z).n1)+210*(D z).n3)/1000)+(D z).n3)
  (rel72:∀x∈S,94000+(denominator ((D x).gj 2)).natDegree <
    cost (D x)+((D x).n0+(D x).n1) → ∀z∈S,cost (D z)+((D z).n0+(D z).n1)≤342071):
  ∃ f:ubr S q,∃ r:f.Rich,f.H=loc A∧f.roots52=loc B ∧
   (∀z∈S,r.M0 z=Mi (D z) 0∧r.M1 z=Mi (D z) 1∧r.M2 z=Mi (D z) 2∧r.P z=(D z).P) ∧
   ∀z∈S,f.a z=(D z).gj 2∧f.H*f.b z=(D z).gj 1∧f.c z=(D z).gj 0:=by
 classical
 let b:=fun z=> (D z).gj 1/loc A
 let Yz:=fun z=> Y0+C (z^q)*Y1
 let J:=fun z=> loc (A∩(D z).Az)
 have pack (z:K) (hz:z∈S):=uCQ9 (D z) A (Yz z) (high z hz) (fit z hz)
 have agree (z:K) (hz:z∈S):=uCQ5 (D z) A (Yz z) (high z hz) (fit z hz)
 have hb (z:K) (hz:z∈S):(D z).gj 1=loc A*b z:=
  (EuclideanDomain.mul_div_cancel' (udS _) (pack z hz).1).symm
 have deg (z:K) (hz:z∈S):=uCQ6 (D z) A (b z) (hb z hz) (high z hz) (cap z hz)
 have ub:(loc A).natDegree≤2097152:=by
  rw[loc_deg]
  exact (Finset.card_le_univ A).trans (by rw[BinaryLargeGap.index_card];decide)
 have fp (z:K) (hz:z∈S):
   J z^3∣(D z).gj 2*(D z).P^4+loc A*b z*(D z).P^2+(D z).gj 0:=by
  rw[←hb z hz,←fp_eq]
  exact (agree z hz).2.2.2
 have fn (z:K) (hz:z∈S):
   (D z).gj 2*(D z).P^4+loc A*b z*(D z).P^2+(D z).gj 0≠0:=by
  rw[←hb z hz,←fp_eq]
  exact (D z).u0K
 have joint (z:K) (hz:z∈S):((D z).gj 0).natDegree≤2475146+(loc A).natDegree:=by
  have:=cap z hz
  have c:=(degABC (D z)).2.2
  have g:=(D z).n_sum_eq_N
  unfold wY at c
  unfold N at g
  rw[loc_deg,high _ hz,uk0]
  omega
 have support (z:K) (hz:z∈S):((D z).gj 2).natDegree+1719154≤(loc A).natDegree:=by
  have bound:=cap z hz
  have a:=(degABC (D z)).1
  have g:=(D z).n_sum_eq_N
  unfold N at g
  rw[loc_deg,high _ hz,uk0]
  omega
 have support53 (z:K) (hz:z∈S):
   ((D z).gj 2).natDegree+2097152≤(min 328105 (318431+21*(loc B).natDegree/100))+(loc B).natDegree+(loc A).natDegree:=by
  have h:=(degABC (D z)).1
  have m:=sh z hz
  have g:=(D z).n_sum_eq_N
  unfold N at g
  have cnt:(loc B).natDegree=(D z).n3:=by
   rw[bt _ hz]
   unfold ubN.n3
   exact loc_deg (Finset.univ.filter (fun j:I=>3≤(D z).k j))
  rw[cnt,loc_deg,high _ hz,uk0]
  omega
 have cf60 (z:K) (hz:z∈S):
   ((D z).gj 0).natDegree≤2097148+(min 328105 (318431+21*(loc B).natDegree/100))+(loc B).natDegree+(loc A).natDegree:=by
  have h:=(degABC (D z)).2.2
  unfold wY at h
  have m:=sh z hz
  have g:=(D z).n_sum_eq_N
  unfold N at g
  have cnt:(loc B).natDegree=(D z).n3:=by
   rw[bt _ hz]
   unfold ubN.n3
   exact loc_deg (Finset.univ.filter (fun j:I=>3≤(D z).k j))
  rw[cnt,loc_deg,high _ hz,uk0]
  omega
 have tight70 (z:K) (hz:z∈S) (hi:0≤2097152-(loc A).natDegree):
   ((D z).gj 2).natDegree+2097152≤min ((681581-(2097152-(loc A).natDegree))/2) ((318431000-278*(2097152-(loc A).natDegree)+210*(loc B).natDegree)/1000)+(loc B).natDegree+(loc A).natDegree ∧
   ((D z).gj 0).natDegree≤2097148+min ((681581-(2097152-(loc A).natDegree))/2) ((318431000-278*(2097152-(loc A).natDegree)+210*(loc B).natDegree)/1000)+(loc B).natDegree+(loc A).natDegree ∧
   (b z).natDegree≤min ((681581-(2097152-(loc A).natDegree))/2) ((318431000-278*(2097152-(loc A).natDegree)+210*(loc B).natDegree)/1000)+(loc B).natDegree:=by
  have cnt:(loc B).natDegree=(D z).n3:=by
   rw[bt _ hz]
   unfold ubN.n3
   exact loc_deg (Finset.univ.filter (fun j:I=>3≤(D z).k j))
  have hd:=(D z).n_sum_eq_N
  unfold N at hd
  rw[cnt,loc_deg,high _ hz,uk0]
  rw[loc_deg,high _ hz,uk0] at hi
  have count_eq:2097152-((D z).n2+(D z).n3)=(D z).n0+(D z).n1:=by clear * - hd;omega
  rw[count_eq]
  have bnd:=cut z hz (Nat.zero_le _)
  have d:=degABC (D z)
  have db:(b z).natDegree≤cost (D z)+((D z).n0+(D z).n1):=by
   by_cases bn:b z=0
   ·simp[bn]
   have d1:=d.2.1
   rw[hb z hz,natDegree_mul (udS _) bn,loc_deg,high _ hz,uk0] at d1
   unfold wY at d1
   omega
  unfold wY at d
  clear * - d db bnd hd
  generalize min ((681581-((D z).n0+(D z).n1))/2) ((318431000-278*((D z).n0+(D z).n1)+210*(D z).n3)/1000)=M at bnd ⊢
  omega
 have rootHigh (z:K) (hz:z∈S):loc B∣loc A:=by
  rw[←pow_one (loc B)]
  apply umV
  intro i hi
  rw[pow_one]
  apply loc_factor
  rw[bt z hz] at hi
  rw[high z hz]
  have h:3≤(D z).k i:=(Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,by omega⟩
 have full67 (z:K) (hz:z∈S):loc A^3*loc B^2∣
     (D z).gj 0+(D z).gj 2*(Yz z)^4+loc A*b z*(Yz z)^2:=by
  rw[←hb z hz]
  apply uBhd A B (rootHigh z hz) (pack z hz).2.1
  apply umV
  intro j hj
  rw[bt z hz] at hj
  have k:3≤(D z).k j:=(Finset.mem_filter.mp hj).2
  apply uBhY _ _ k
  apply fit z hz
  rw[high z hz]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
 let f:ubr S q:=
  ⟨fun z=> (D z).gj 2,b,fun z=> (D z).gj 0,loc A,Y0,Y1,udS _,
   by rw[loc_deg];exact hd,ub,uAGD _,fun z _=> (D z).ucc,
   fun z hz=> (deg z hz).1,fun z hz=> (deg z hz).2.1,fun z hz=> (deg z hz).2.2.1,
   joint,fun z hz=> by rw[←hb z hz];exact (pack z hz).2.1,
   support,fun z hz=> uCbW (D z).ucc (support z hz) (deg z hz).2.1 (joint z hz)
    ub (uAGD _) (D z).hPdeg (agree z hz).1 (agree z hz).2.1
    (fp z hz) (fn z hz),loc B,
   fun z hz=>uDIM (D z) A B (b z) (hb z hz) (high z hz) (bt z hz) (sh z hz),support53,cf60,rootHigh,full67,tight70⟩
 have strong (z:K) (hz:z∈S):f.H.natDegree≤(J z).natDegree+620572:=(agree z hz).1
 have md54 (z:K) (hz:z∈S):
   (Mi (D z) 0).natDegree+(2097152-f.H.natDegree)≤5620872 ∧
   (Mi (D z) 1).natDegree+(2097152-f.H.natDegree)≤3523722 ∧
   (Mi (D z) 2).natDegree+(2097152-f.H.natDegree)≤1426572:=by
  have hh:f.H.natDegree+(D z).n0+(D z).n1=2097152:=by
   change (loc A).natDegree+_+_=_
   rw[loc_deg,high z hz,uk0]
   have :=(D z).n_sum_eq_N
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
   (Mi (D z) 0).natDegree+(2097152-f.H.natDegree)≤5584945 ∧
   (Mi (D z) 1).natDegree+(2097152-f.H.natDegree)≤3487795 ∧
   (Mi (D z) 2).natDegree+(2097152-f.H.natDegree)≤1390645:=by
  have hh:f.H.natDegree+(D z).n0+(D z).n1=2097152:=by
   change (loc A).natDegree+_+_=_
   rw[loc_deg,high z hz,uk0]
   have :=(D z).n_sum_eq_N
   unfold N at *
   omega
  have hhx:f.H.natDegree+(D x).n0+(D x).n1=2097152:=by
   change (loc A).natDegree+_+_=_
   rw[loc_deg,high x hx,uk0]
   have :=(D x).n_sum_eq_N
   unfold N at *
   omega
  have cc:=rel72 x hx (by
   change 94000+(denominator ((D x).gj 2)).natDegree < ((D x).gj 2).natDegree+(2097152-f.H.natDegree) at big
   have da:=(degABC (D x)).1
   clear * - big hhx da
   omega) z hz
  have d0:=(D z).ulA 0
  have d1:=(D z).ulA 1
  have d2:=(D z).ulA 2
  unfold cost at cc
  norm_num[Mi,ujX,wY] at d0 d1 d2 cc ⊢
  omega
 let r:f.Rich:=
  ⟨loc (Finset.univ \ A),?_,?_,fun z=> (D z).P,J,
  fun z _=> (D z).hPdeg,strong,
  fun z hz=> (agree z hz).2.1,fun z hz=> (agree z hz).2.2.1,fp,fn,
  fun z=> Mi (D z) 0,fun z=> Mi (D z) 1,fun z=> Mi (D z) 2,
  fun z hz=> (deg z hz).2.2.2.1,fun z hz=> (deg z hz).2.2.2.2.1,
  fun z hz=> (deg z hz).2.2.2.2.2,
  fun z _=> uif _,fun z _=> uif _,
  fun z _=> uif _,?_,?_,md54,strongCore72⟩
 ·exact ⟨f,r,rfl,rfl,fun _ _=> ⟨rfl,rfl,rfl,rfl⟩,fun z hz=> ⟨rfl,(hb z hz).symm,rfl⟩⟩
 ·rw[show Ndom=loc Finset.univ by unfold Ndom;rfl]
  change loc A*loc (Finset.univ \ A)=loc Finset.univ
  unfold loc
  rw[←Finset.prod_union (Finset.disjoint_left.mpr fun i hi hu=> (Finset.mem_sdiff.mp hu).2 hi),Finset.union_sdiff_of_subset (Finset.subset_univ _)]
 ·rw[loc_deg,Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ,
    BinaryLargeGap.index_card]
  unfold N
  omega
 ·intro z hz
  change loc A^2∣Mi (D z) 1+(loc A*b z*Yz z).derivative
  rw[←hb z hz]
  exact (pack z hz).2.2.1
 ·intro z hz
  change loc A^4∣Mi (D z) 0+Mi (D z) 1*Yz z^2+Mi (D z) 2*Yz z^4+
    (((D z).gj 2*Yz z^4+loc A*b z*Yz z^2+(D z).gj 0)*Yz z).derivative
  rw[←hb z hz]
  exact (pack z hz).2.2.2
end
section
open ucb ucZ ucK ubw
open ukA (uep)
def urN:Prop:=
 udK.ueG S 84 f.a∧udK.ueG S 84 (fun z=> f.H*f.b z) ∧
 ∃ r:f.Rich,∃κ:ℕ,∀z∈S,∃D:ubN,∃s:ubh D,
  uqd s∧cost D=κ∧f.a z=D.gj 2∧f.H*f.b z=D.gj 1∧f.c z=D.gj 0 ∧
   r.M1 z=Mi D 1∧r.l.natDegree=D.n0+D.n1∧f.roots52.natDegree=D.n3 ∧
   r.M0 z=Mi D 0∧r.M2 z=Mi D 2∧r.P z=D.P
theorem urN.restrict {f:ubr S q} (h:f.urN) {U:Finset K} (sub:U⊆S):
  (f.restrict sub).urN:=by
 obtain ⟨pa,pb,r,κ,h⟩:=h
 refine ⟨?_,?_,r.restrict sub,κ,fun z hz=> h z (sub hz)⟩
 ·intro n
  obtain ⟨p,d,e⟩:=pa n
  exact ⟨p,d,fun z hz=> e z (sub hz)⟩
 ·intro n
  obtain ⟨p,d,e⟩:=pb n
  exact ⟨p,d,fun z hz=> e z (sub hz)⟩
private theorem uCSE {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (n:NativeAt f z P Az):
  n.D.gj 2=((f.F.coeff 1).coeff 4).map (evalRingHom z):=by
 have even:n.D.f1.coeff 4=n.D.gj 2:=by simpa only [Fin.val_two] using n.D.ukh 2
 have eq:n.D.f1=(ubu f.F z).coeff 1:=by
  rw[←n.contact]
  unfold ubY.ubN.f1
  rfl
 rw[←even,eq]
 simp only[ubu,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
private theorem uCXP {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (n:NativeAt f z P Az):
  n.D.gj 1=((f.F.coeff 1).coeff 2).map (evalRingHom z):=by
 have even:n.D.f1.coeff 2=n.D.gj 1:=by simpa only [Fin.val_one] using n.D.ukh 1
 have eq:n.D.f1=(ubu f.F z).coeff 1:=by
  rw[←n.contact]
  unfold ubY.ubN.f1
  rfl
 rw[←even,eq]
 simp only[ubu,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
private theorem linearPrice76 {D:ubN} (bad:¬ujH D):
    924707*cost D+2460846*D.n0+1230349*D.n1≤297055000000+1146553*D.n3:=by
 have gross:1000000*((D.W_F:ℤ)-5242874)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-
     1146553*(D.n3:ℤ)-75293*((denominator (D.gj 2)).natDegree:ℤ)<297055000000:=by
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

theorem uCZW {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
  (hq:q=1∨q=2) (height:mixed q g.F≤42*q) (hs:S.Nonempty)
  (route:ubN→Prop)
  (native: ∀z∈S,∃ d:NativeAt g z (P z) (Az z),∃ s:ubh d.D,
   uqd s∧route d.D):
  ∃ f:ubr S q,f.Hard∧f.Wider∧f.urN∧∃ r:f.Rich,∀z∈S,∃d:NativeAt g z (P z) (Az z),
   route d.D∧f.a z=d.D.gj 2∧f.H*f.b z=d.D.gj 1∧f.c z=d.D.gj 0 ∧
   r.M0 z=Mi d.D 0∧r.M1 z=Mi d.D 1∧r.M2 z=Mi d.D 2∧r.P z=d.D.P ∧
   f.H=loc (ugY d.D):=by
 classical
 obtain ⟨z,hz⟩:=hs
 choose w s giv keep using native
 have cap (x:K) (h:x∈S):
   cost (w x h).D+((w x h).D.n0+(w x h).D.n1)≤377998:=by
  have e:=(giv x h).bound
  have d:=e.1
  have n:=e.2.1
  unfold cost wY
  omega
 have stronger (x:K) (h:x∈S):
   (100*cost (w x h).D+200*((w x h).D.n0+(w x h).D.n1)≤39915713∧250*cost (w x h).D+493*((w x h).D.n0+(w x h).D.n1)≤99146187) ∧
    (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)≤1136119+(denominator ((w x h).D.gj 2)).natDegree ∧
     (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)≤1048577+(denominator ((w x h).D.gj 2)).natDegree ∨
       16*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)≤3506397+7*(denominator ((w x h).D.gj 2)).natDegree)) ∧
    1000*cost (w x h).D+1278*(2*(w x h).D.n0+(w x h).D.n1)≤318431000+1210*(w x h).D.n3∧
    cost (w x h).D+((w x h).D.n0+(w x h).D.n1)≤115347+(denominator ((w x h).D.gj 2)).natDegree ∧
    u9c (w x h).D:=by
  have bound:=(giv x h).uu3
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,bad79,_,sg,_⟩:=giv x h
  have sh:=sg.short41b
  simp only[ucl.terminalCoordinates] at sh
  have short:1000*(((w x h).D.W_F:ℤ)-5242874)+1278*(2*((w x h).D.n0:ℤ)+(w x h).D.n1)≤318431000+1210*((w x h).D.n3:ℤ):=by
   exact_mod_cast sh
  have lo:=(w x h).D.hWF_lo
  have d:=Twin.unP _ (w x h).D.ucc
  have a:=(degABC (w x h).D).1
  have saved79: ¬ 296314*1000000≤1000000*(((w x h).D.W_F:ℤ)-5242874)+2434298*((w x h).D.n0:ℤ)+
    1217079*((w x h).D.n1:ℤ)-1122903*((w x h).D.n3:ℤ)-74742*((denominator ((w x h).D.gj 2)).natDegree:ℤ):=by
   intro paid
   apply bad79
   unfold ujH
   iterate 9 right
   left
   right
   left
   clear * - paid
   omega
  have smallWidth79:=sg.short63
  simp only[ucl.terminalCoordinates] at smallWidth79
  have savedWidth79:1000*(((w x h).D.W_F:ℤ)-5242874)+1266*(2*((w x h).D.n0:ℤ)+(w x h).D.n1)≤318825000+1186*((w x h).D.n3:ℤ):=by
   exact_mod_cast smallWidth79
  clear * - bound short lo saved79 savedWidth79
  refine ⟨?_,⟨?_,Or.inl ?_⟩,?_,?_,⟨?_,?_,Or.inl ?_⟩⟩ <;> unfold cost <;> norm_num[wY] at lo ⊢ <;> omega
 have small (x:K) (h:x∈S):(w x h).D.n0+(w x h).D.n1≤115347:=by have:=(giv x h).bound.2.1;omega
 have big:=fun x h=> (giv x h).bound.2.2.2
 have mid:=fun x h=> (giv x h).nonzero
 let d:=w z hz
 let D:=fun x=> if h:x∈S then (w x h).D else d.D
 have ed (x:K) (h:x∈S):D x=(w x h).D:=dite_eq_left h
 have same (x:K) (h:x∈S):(D x).k=d.D.k:=by rw[ed _ h,(w x h).orders,d.orders]
 let A:=ugY d.D
 have hd:1981805≤ A.card:=by
  have m:d.D.n0+d.D.n1≤115347:=small z hz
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
 have bd (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)≤377998:=by
  rw[ed _ h];exact cap x h
 let B:=Finset.univ.filter (fun j:I=>3≤d.D.k j)
 have bt (x:K) (h:x∈S):B=Finset.univ.filter (fun j:I=>3≤(D x).k j):=by rw[same x h]
 have sh (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)≤(min 328105 (318431+21*(D x).n3/100))+(D x).n3:=by
  rw[ed x h]
  have bnd:=(giv x h).bound
  have v:=bnd.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,short,_,_,_,guard,_⟩:=giv x h
  have le:=guard.short41b
  simp only[ucl.terminalCoordinates] at le
  have pr:1000*(((w x h).D.W_F:ℤ)-5242874)+1278*(2*((w x h).D.n0:ℤ)+(w x h).D.n1)≤318431000+1210*((w x h).D.n3:ℤ):=by exact_mod_cast le
  unfold cost wY
  clear * - pr v bnd short
  omega
 have cut (x:K) (h:x∈S):0≤(D x).n0+(D x).n1→cost (D x)+((D x).n0+(D x).n1)≤min ((681581-((D x).n0+(D x).n1))/2) ((318431000-278*((D x).n0+(D x).n1)+210*(D x).n3)/1000)+(D x).n3:=by
  rw[ed x h]
  have bnd:=(giv x h).bound
  have v:=bnd.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,short,_,_,_,guard,_⟩:=giv x h
  have le:=guard.short41b
  simp only[ucl.terminalCoordinates] at le
  have pr:1000*(((w x h).D.W_F:ℤ)-5242874)+1278*(2*((w x h).D.n0:ℤ)+(w x h).D.n1)≤318431000+1210*((w x h).D.n3:ℤ):=by exact_mod_cast le
  unfold cost wY
  intro _
  clear * - pr short v bnd
  omega
 have rel72:∀x∈S,94000+(denominator ((D x).gj 2)).natDegree <
    cost (D x)+((D x).n0+(D x).n1) → ∀z∈S,cost (D z)+((D z).n0+(D z).n1)≤342071:=by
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
  clear * - b72 big72 lo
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
 have pb:udK.ueG S 84 (fun z=> f.H*f.b z):=by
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
 refine ⟨f,⟨fun x h=> le_trans (by decide:167771≤167771) (wide x h),?_,r,?_⟩,wide,⟨pa,pb,r,cost d.D,?_⟩,r,?_⟩
 ·intro T sub many B all x h
  rw[pa.interpolate sub (by omega) x h]
  exact Finset.dvd_sum fun y hy=> dvd_mul_of_dvd_right (all y hy) _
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
  have extra:=linearPrice76 (by
   obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,bad,_⟩:=giv x h
   exact bad)
  refine ⟨?_,(w x h).D,s x h,a.1,a.2.1,a.2.2,by rw[hA,l],⟨cap x h,cSpan,cFund,cShort,cGap,cSim,cRoot,extra⟩,small x h,b.1,b.2.1,b.2.2.1,
   ucg.u7M (w x h) (fun i=>BinaryOrderCap.uv1
    (by decide) _ _ g.fc g.F g.eq g.irreducible g.slope g.degree (g.ord i)),?_⟩
  ·intro n
   exact mid x h (by rw[←a.2.1,n,mul_zero])
  intro y hy
  rw[(rp y hy).2.2,ed y hy]
  have samecost:cost (w y hy).D=cost (w x h).D:=by
   unfold cost
   rw[(w y hy).weight,(w x h).weight]
  rw[←samecost]
  exact (degABC (w y hy).D).2.2
 ·intro x h
  have a:=rp x h
  have b:=Mc x h
  have l:=high x h
  rw[ed _ h] at a b l
  refine ⟨(w x h).D,s x h,giv x h,by unfold cost;rw[(w x h).weight,d.weight],a.1,a.2.1,a.2.2,b.2.1,?_,?_,b.1,b.2.2⟩
  ·have e:=congrArg natDegree r.hl
   have ln:r.l≠0:=by intro hl;exact ndomN (by rw[←r.hl,hl,mul_zero])
   rw[natDegree_mul f.hn ln,udu,hA,loc_deg,l,uk0] at e
   have s:=(w x h).D.n_sum_eq_N
   unfold N at s
   omega
  rw[hB,bt x h,ed x h]
  unfold ubN.n3
  exact loc_deg (Finset.univ.filter (fun j:I=>3≤(w x h).D.k j))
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
 udK.ueG S 84 f.a∧udK.ueG S 84 (fun z=> f.H*f.b z) ∧
 ∃ r:f.Rich,∃ wt:ℕ,∃ orders:I→ℕ,∀z∈S,∃D:ubN,∃s:ubh D,
  ui1 s∧D.W_F=wt∧D.k=orders∧f.a z=D.gj 2∧f.H*f.b z=D.gj 1∧f.c z=D.gj 0 ∧
   r.M1 z=Mi D 1∧r.l.natDegree=D.n0+D.n1 ∧
   r.M0 z=Mi D 0∧r.M2 z=Mi D 2∧r.P z=D.P∧f.H=loc (ugY D)
theorem utM.restrict {f:ubr S q} (h:f.utM) {U:Finset K} (sub:U⊆S):
  (f.restrict sub).utM:=by
 obtain ⟨pa,pb,r,wt,orders,h⟩:=h
 refine ⟨?_,?_,r.restrict sub,wt,orders,fun z hz=> h z (sub hz)⟩
 ·intro n
  obtain ⟨p,d,e⟩:=pa n
  exact ⟨p,d,fun z hz=> e z (sub hz)⟩
 ·intro n
  obtain ⟨p,d,e⟩:=pb n
  exact ⟨p,d,fun z hz=> e z (sub hz)⟩
private theorem uCSD {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (n:NativeAt f z P Az):
  n.D.gj 2=((f.F.coeff 1).coeff 4).map (evalRingHom z):=by
 have even:n.D.f1.coeff 4=n.D.gj 2:=by simpa only [Fin.val_two] using n.D.ukh 2
 have eq:n.D.f1=(ubu f.F z).coeff 1:=by
  rw[←n.contact]
  unfold ubY.ubN.f1
  rfl
 rw[←even,eq]
 simp only[ubu,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
private theorem uCXO {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (n:NativeAt f z P Az):
  n.D.gj 1=((f.F.coeff 1).coeff 2).map (evalRingHom z):=by
 have even:n.D.f1.coeff 2=n.D.gj 1:=by simpa only [Fin.val_one] using n.D.ukh 1
 have eq:n.D.f1=(ubu f.F z).coeff 1:=by
  rw[←n.contact]
  unfold ubY.ubN.f1
  rfl
 rw[←even,eq]
 simp only[ubu,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
private theorem uCc1 {D:ubN} {s:ubh D} (h:ui1 s):u9c D:=by
 obtain ⟨f,flat,bad,_⟩:=h
 apply f.uCc0 flat
 have bonus: ¬ 296314*1000000≤1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+
   1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ):=by
  intro paid
  apply bad
  unfold ujH
  iterate 9 right
  left
  right
  left
  clear * - paid
  omega
 have lo:=D.hWF_lo
 clear * - lo bonus
 unfold cost
 unfold wY at lo ⊢
 omega
theorem uCZV {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
  (hq:q=1∨q=2) (height:mixed q g.F≤42*q) (hs:S.Nonempty)
  (route:ubN→Prop)
  (native: ∀z∈S,∃ d:NativeAt g z (P z) (Az z),∃ s:ubh d.D,
   ui1 s∧route d.D):
  ∃ f:ubr S q,f.Hard∧f.Wider∧f.utM∧∃ r:f.Rich,∀z∈S,∃d:NativeAt g z (P z) (Az z),
   route d.D∧f.a z=d.D.gj 2∧f.H*f.b z=d.D.gj 1∧f.c z=d.D.gj 0 ∧
   r.M0 z=Mi d.D 0∧r.M1 z=Mi d.D 1∧r.M2 z=Mi d.D 2∧r.P z=d.D.P ∧
   f.H=loc (ugY d.D):=by
 classical
 obtain ⟨z,hz⟩:=hs
 choose w s giv keep using native
 have cap (x:K) (h:x∈S):
   cost (w x h).D+((w x h).D.n0+(w x h).D.n1)≤377998:=by
  have e:=(giv x h).bound
  have d:=e.1
  have n:=e.2.1
  unfold cost wY
  omega
 have stronger (x:K) (h:x∈S):
   (100*cost (w x h).D+200*((w x h).D.n0+(w x h).D.n1)≤39915713∧250*cost (w x h).D+493*((w x h).D.n0+(w x h).D.n1)≤99146187) ∧
    (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)≤1136119+(denominator ((w x h).D.gj 2)).natDegree ∧
     (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)≤1048577+(denominator ((w x h).D.gj 2)).natDegree ∨
       16*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)≤3506397+7*(denominator ((w x h).D.gj 2)).natDegree)) ∧
    1000*cost (w x h).D+1278*(2*(w x h).D.n0+(w x h).D.n1)≤318431000+1210*(w x h).D.n3∧
    cost (w x h).D+((w x h).D.n0+(w x h).D.n1)≤115347+(denominator ((w x h).D.gj 2)).natDegree ∧
    u9c (w x h).D:=by
  have two:=(giv x h).all60
  have b:=(giv x h).uu3
  have gap:=two.2.2.2.2.2.2.2.2.2.2
  have strong:=uCc1 (giv x h)
  obtain ⟨_,_,_,_,_,_,tail⟩:=giv x h
  exact ⟨b.1,⟨b.2.1,Or.inr b.2.2⟩,tail.1,by clear * - gap;omega,strong⟩
 have small:=fun x h=> (giv x h).bound.2.1
 have big:=fun x h=> (giv x h).bound.2.2.2
 have mid:=fun x h=> (giv x h).nonzero
 let d:=w z hz
 let D:=fun x=> if h:x∈S then (w x h).D else d.D
 have ed (x:K) (h:x∈S):D x=(w x h).D:=dite_eq_left h
 have same (x:K) (h:x∈S):(D x).k=d.D.k:=by rw[ed _ h,(w x h).orders,d.orders]
 let A:=ugY d.D
 have hd:1981805≤ A.card:=by
  have m:d.D.n0+d.D.n1≤115347:=small z hz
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
 have bd (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)≤377998:=by
  rw[ed _ h];exact cap x h
 let B:=Finset.univ.filter (fun j:I=>3≤d.D.k j)
 have bt (x:K) (h:x∈S):B=Finset.univ.filter (fun j:I=>3≤(D x).k j):=by rw[same x h]
 have sh (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)≤(min 328105 (318431+21*(D x).n3/100))+(D x).n3:=by
  rw[ed x h]
  have broad:=(giv x h).all60
  have lim:=broad.2.2.2.2.1
  have v:=broad.2.2.1
  obtain ⟨fr72,_,_,_,short,_,cheap,_⟩:=giv x h
  have wr:=cheap
  clear * - v lim wr
  omega
 have cut (x:K) (h:x∈S):0≤(D x).n0+(D x).n1→cost (D x)+((D x).n0+(D x).n1)≤min ((681581-((D x).n0+(D x).n1))/2) ((318431000-278*((D x).n0+(D x).n1)+210*(D x).n3)/1000)+(D x).n3:=by
  rw[ed x h]
  have broad:=(giv x h).all60
  have lim:=broad.2.2.2.2.1
  have v:=broad.2.2.1
  obtain ⟨_,_,_,_,short,_,cheap,_⟩:=giv x h
  have wr:=cheap
  intro _
  clear * - v short broad wr
  omega
 have rel72:∀x∈S,94000+(denominator ((D x).gj 2)).natDegree <
    cost (D x)+((D x).n0+(D x).n1) → ∀z∈S,cost (D z)+((D z).n0+(D z).n1)≤342071:=by
  intro x hx big72 y hy
  rw[ed x hx] at big72
  have b72:=(giv x hx).all60
  have common73:cost (D y)+((D y).n0+(D y).n1)=
      cost (w x hx).D+((w x hx).D.n0+(w x hx).D.n1):=by
   rw[ed y hy]
   unfold cost ubN.n0 ubN.n1
   rw[(w y hy).weight,(w x hx).weight,(w y hy).orders,(w x hx).orders]
  rw[common73]
  clear * - b72 big72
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
 have pb:udK.ueG S 84 (fun z=> f.H*f.b z):=by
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
 refine ⟨f,⟨fun x h=> le_trans (by decide:167771≤167771) (wide x h),?_,r,?_⟩,wide,⟨pa,pb,r,g.WF,g.k,?_⟩,r,?_⟩
 ·intro T sub many B all x h
  rw[pa.interpolate sub (by omega) x h]
  exact Finset.dvd_sum fun y hy=> dvd_mul_of_dvd_right (all y hy) _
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
  have extra:=linearPrice76 (by
   obtain ⟨_,_,bad,_⟩:=giv x h
   exact bad)
  refine ⟨?_,(w x h).D,s x h,a.1,a.2.1,a.2.2,by rw[hA,l],⟨cap x h,cSpan,cFund,cShort,cGap,cSim,cRoot,extra⟩,small x h,b.1,b.2.1,b.2.2.1,
   ucg.u7M (w x h) (fun i=>BinaryOrderCap.uv1
    (by decide) _ _ g.fc g.F g.eq g.irreducible g.slope g.degree (g.ord i)),?_⟩
  ·intro n
   exact mid x h (by rw[←a.2.1,n,mul_zero])
  intro y hy
  rw[(rp y hy).2.2,ed y hy]
  have samecost:cost (w y hy).D=cost (w x h).D:=by
   unfold cost
   rw[(w y hy).weight,(w x h).weight]
  rw[←samecost]
  exact (degABC (w y hy).D).2.2
 ·intro x h
  have a:=rp x h
  have b:=Mc x h
  have l:=high x h
  rw[ed _ h] at a b l
  refine ⟨(w x h).D,s x h,giv x h,(w x h).weight,(w x h).orders,a.1,a.2.1,a.2.2,b.2.1,?_,b.1,b.2.2.1,b.2.2.2,by rw[hA,l]⟩
  have e:=congrArg natDegree r.hl
  have ln:r.l≠0:=by intro hl;exact ndomN (by rw[←r.hl,hl,mul_zero])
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
