import ProximityPrize.SubmissionBinaryLower.BinPack50
import ProximityPrize.SubmissionBinaryLower.RootBudget67
set_option linter.all false
set_option Elab.async false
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
  (an:a≠0) (ad:a.natDegree+2*t.natDegree+1730664≤H.natDegree)
  (bd:b.natDegree≤366488) (cd:c.natDegree≤2463636+H.natDegree) (hd:H.natDegree≤2097152)
  (pd:p.natDegree≤1048575) (e:a*n^4+H*b*n^2+c*t^2=0):
  (a*(t*p+n)).natDegree+620172<H.natDegree:=by
 have cap:a.natDegree+n.natDegree+620172<H.natDegree:=by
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
  (ad:a.natDegree+1730664≤H.natDegree) (bd:b.natDegree≤366488) (cd:c.natDegree≤2463636+H.natDegree)
  (hd:H.natDegree≤2097152) (hs:Squarefree H) (pd:p.natDegree≤1048575)
  (jd:H.natDegree≤J.natDegree+620172) (jh:J∣H)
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
 have dA:A.natDegree+2*t.natDegree+1730664≤H.natDegree:=by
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
  (loc A).natDegree≤J.natDegree+620172∧J∣loc A∧J∣D.P+Yp∧J^3∣D.f1.eval D.P:=by
 intro J
 have sites (i:I) (hi:i∈A∩D.Az):i∈ugY D:=
  high ▸ (Finset.mem_inter.mp hi).1
 refine ⟨?_,?_,?_,?_⟩
 ·have u:=Finset.card_union_add_card_inter A D.Az
  have m:(A∪D.Az).card≤2097152:=
   (Finset.card_le_univ _).trans (by rw[BinaryLargeGap.index_card];decide)
  have k:1476980≤ D.Az.card:=le_trans (by decide) D.hAz_card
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
  (high:A=ugY D) (cap:cost D+(D.n0+D.n1)≤366488):
  (D.gj 2).natDegree≤366488∧b.natDegree≤366488∧(D.gj 0).natDegree≤4560788 ∧
  (Mi D 0).natDegree≤5609362∧(Mi D 1).natDegree≤3512212∧(Mi D 2).natDegree≤1415062:=by
 obtain ⟨a,d,c⟩:=degABC D
 have h:b.natDegree≤366488:=by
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
  (cap:cost D+(D.n0+D.n1)≤(min 323920 (315615+21*D.n3/100))+D.n3):
  loc B∣D.gj 2∧loc B^2∣b ∧
  (D.gj 2).natDegree≤(min 323920 (315615+21*(loc B).natDegree/100))+(loc B).natDegree∧b.natDegree≤(min 323920 (315615+21*(loc B).natDegree/100))+(loc B).natDegree:=by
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
  (Y0 Y1:K[X]) (hd:1998493≤ A.card)
  (high: ∀z∈S,A=ugY (D z))
  (fit: ∀z∈S,∀i∈A,(Y0+C (z^q)*Y1).eval (BinaryIRSProfile.domain i)=(D z).y i)
  (cap: ∀z∈S,cost (D z)+((D z).n0+(D z).n1)≤366488)
  (B:Finset I) (bt:∀z∈S,B=Finset.univ.filter (fun j:I=>3≤(D z).k j))
  (sh:∀z∈S,cost (D z)+((D z).n0+(D z).n1)≤(min 323920 (315615+21*(D z).n3/100))+(D z).n3)
  (cut:∀z∈S,0≤(D z).n0+(D z).n1→cost (D z)+((D z).n0+(D z).n1)≤min ((3239197-3*((D z).n0+(D z).n1))/10) ((315615000-278*((D z).n0+(D z).n1)+210*(D z).n3)/1000)+(D z).n3)
  (rel72:∀x∈S,99500+(denominator ((D x).gj 2)).natDegree <
    cost (D x)+((D x).n0+(D x).n1) → ∀z∈S,cost (D z)+((D z).n0+(D z).n1)≤340196):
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
 have joint (z:K) (hz:z∈S):((D z).gj 0).natDegree≤2463636+(loc A).natDegree:=by
  have:=cap z hz
  have c:=(degABC (D z)).2.2
  have g:=(D z).n_sum_eq_N
  unfold wY at c
  unfold N at g
  rw[loc_deg,high _ hz,uk0]
  omega
 have support (z:K) (hz:z∈S):((D z).gj 2).natDegree+1730664≤(loc A).natDegree:=by
  have bound:=cap z hz
  have a:=(degABC (D z)).1
  have g:=(D z).n_sum_eq_N
  unfold N at g
  rw[loc_deg,high _ hz,uk0]
  omega
 have support53 (z:K) (hz:z∈S):
   ((D z).gj 2).natDegree+2097152≤(min 323920 (315615+21*(loc B).natDegree/100))+(loc B).natDegree+(loc A).natDegree:=by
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
   ((D z).gj 0).natDegree≤2097148+(min 323920 (315615+21*(loc B).natDegree/100))+(loc B).natDegree+(loc A).natDegree:=by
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
   ((D z).gj 2).natDegree+2097152≤min ((3239197-3*(2097152-(loc A).natDegree))/10) ((315615000-278*(2097152-(loc A).natDegree)+210*(loc B).natDegree)/1000)+(loc B).natDegree+(loc A).natDegree ∧
   ((D z).gj 0).natDegree≤2097148+min ((3239197-3*(2097152-(loc A).natDegree))/10) ((315615000-278*(2097152-(loc A).natDegree)+210*(loc B).natDegree)/1000)+(loc B).natDegree+(loc A).natDegree ∧
   (b z).natDegree≤min ((3239197-3*(2097152-(loc A).natDegree))/10) ((315615000-278*(2097152-(loc A).natDegree)+210*(loc B).natDegree)/1000)+(loc B).natDegree:=by
  have cnt:(loc B).natDegree=(D z).n3:=by
   rw[bt _ hz]
   unfold ubN.n3
   exact loc_deg (Finset.univ.filter (fun j:I=>3≤(D z).k j))
  have hd:=(D z).n_sum_eq_N
  unfold N at hd
  rw[cnt,loc_deg,high _ hz,uk0]
  rw[loc_deg,high _ hz,uk0] at hi
  have bnd:=cut z hz (by omega)
  have d:=degABC (D z)
  have db:(b z).natDegree≤cost (D z)+((D z).n0+(D z).n1):=by
   by_cases bn:b z=0
   ·simp[bn]
   have d1:=d.2.1
   rw[hb z hz,natDegree_mul (udS _) bn,loc_deg,high _ hz,uk0] at d1
   unfold wY at d1
   omega
  unfold wY at d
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
 have strong (z:K) (hz:z∈S):f.H.natDegree≤(J z).natDegree+620172:=(agree z hz).1
 have md54 (z:K) (hz:z∈S):
   (Mi (D z) 0).natDegree+(2097152-f.H.natDegree)≤5609362 ∧
   (Mi (D z) 1).natDegree+(2097152-f.H.natDegree)≤3512212 ∧
   (Mi (D z) 2).natDegree+(2097152-f.H.natDegree)≤1415062:=by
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
 have strongCore72 (x:K) (hx:x∈S) (big:99500+(denominator (f.a x)).natDegree <
   (f.a x).natDegree+(2097152-f.H.natDegree)) (z:K) (hz:z∈S):
   (Mi (D z) 0).natDegree+(2097152-f.H.natDegree)≤5583311 ∧
   (Mi (D z) 1).natDegree+(2097152-f.H.natDegree)≤3486161 ∧
   (Mi (D z) 2).natDegree+(2097152-f.H.natDegree)≤1389011:=by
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
   change 99500+(denominator ((D x).gj 2)).natDegree < ((D x).gj 2).natDegree+(2097152-f.H.natDegree) at big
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
   cost (w x h).D+((w x h).D.n0+(w x h).D.n1)≤366488:=by
  have e:=(giv x h).bound
  have d:=e.1
  have n:=e.2.1
  unfold cost wY
  omega
 have stronger (x:K) (h:x∈S):
   100*cost (w x h).D+200*((w x h).D.n0+(w x h).D.n1)≤38466429 ∧
    (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)≤1101568+(denominator ((w x h).D.gj 2)).natDegree ∧
     (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)≤1048577+(denominator ((w x h).D.gj 2)).natDegree ∨
       16*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)≤3386742+7*(denominator ((w x h).D.gj 2)).natDegree)) ∧
    1000*cost (w x h).D+1278*(2*(w x h).D.n0+(w x h).D.n1)≤315615000+1210*(w x h).D.n3∧
    cost (w x h).D+((w x h).D.n0+(w x h).D.n1)≤106850+(denominator ((w x h).D.gj 2)).natDegree ∧
    u9c (w x h).D:=by
  have bound:=(giv x h).uu3
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,sg,_⟩:=giv x h
  have sh:=sg.short41b
  simp only[ucl.terminalCoordinates] at sh
  have short:1000*(((w x h).D.W_F:ℤ)-5242874)+1278*(2*((w x h).D.n0:ℤ)+(w x h).D.n1)≤315615000+1210*((w x h).D.n3:ℤ):=by
   exact_mod_cast sh
  have lo:=(w x h).D.hWF_lo
  have d:=Twin.unP _ (w x h).D.ucc
  have a:=(degABC (w x h).D).1
  refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> unfold cost at a ⊢ <;> norm_num[wY] at lo a ⊢ <;> omega
 have small (x:K) (h:x∈S):(w x h).D.n0+(w x h).D.n1≤98659:=by have:=(giv x h).bound.2.1;omega
 have big:=fun x h=> (giv x h).bound.2.2.2
 have mid:=fun x h=> (giv x h).nonzero
 let d:=w z hz
 let D:=fun x=> if h:x∈S then (w x h).D else d.D
 have ed (x:K) (h:x∈S):D x=(w x h).D:=dite_eq_left h
 have same (x:K) (h:x∈S):(D x).k=d.D.k:=by rw[ed _ h,(w x h).orders,d.orders]
 let A:=ugY d.D
 have hd:1998493≤ A.card:=by
  have m:d.D.n0+d.D.n1≤98659:=small z hz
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
 have bd (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)≤366488:=by
  rw[ed _ h];exact cap x h
 let B:=Finset.univ.filter (fun j:I=>3≤d.D.k j)
 have bt (x:K) (h:x∈S):B=Finset.univ.filter (fun j:I=>3≤(D x).k j):=by rw[same x h]
 have sh (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)≤(min 323920 (315615+21*(D x).n3/100))+(D x).n3:=by
  rw[ed x h]
  have bnd:=(giv x h).bound
  have v:=bnd.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,short,_,_,_,guard,_⟩:=giv x h
  have le:=guard.short41b
  simp only[ucl.terminalCoordinates] at le
  have pr:1000*(((w x h).D.W_F:ℤ)-5242874)+1278*(2*((w x h).D.n0:ℤ)+(w x h).D.n1)≤315615000+1210*((w x h).D.n3:ℤ):=by exact_mod_cast le
  unfold cost wY
  clear * - pr v bnd short
  omega
 have cut (x:K) (h:x∈S):0≤(D x).n0+(D x).n1→cost (D x)+((D x).n0+(D x).n1)≤min ((3239197-3*((D x).n0+(D x).n1))/10) ((315615000-278*((D x).n0+(D x).n1)+210*(D x).n3)/1000)+(D x).n3:=by
  rw[ed x h]
  have bnd:=(giv x h).bound
  have v:=bnd.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,short,_,_,_,guard,_⟩:=giv x h
  have le:=guard.short41b
  simp only[ucl.terminalCoordinates] at le
  have pr:1000*(((w x h).D.W_F:ℤ)-5242874)+1278*(2*((w x h).D.n0:ℤ)+(w x h).D.n1)≤315615000+1210*((w x h).D.n3:ℤ):=by exact_mod_cast le
  unfold cost wY
  intro _
  clear * - pr short v bnd
  omega
 have rel72:∀x∈S,99500+(denominator ((D x).gj 2)).natDegree <
    cost (D x)+((D x).n0+(D x).n1) → ∀z∈S,cost (D z)+((D z).n0+(D z).n1)≤340196:=by
  intro x hx big72 y hy
  rw[ed y hy]
  have b72:=(giv y hy).bound
  unfold cost wY
  clear * - b72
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
 refine ⟨f,⟨fun x h=> le_trans (by decide:186842≤186842) (wide x h),?_,r,?_⟩,wide,⟨pa,pb,r,cost d.D,?_⟩,r,?_⟩
 ·intro T sub many B all x h
  rw[pa.interpolate sub (by omega) x h]
  exact Finset.dvd_sum fun y hy=> dvd_mul_of_dvd_right (all y hy) _
 ·intro x h
  have a:=rp x h
  have b:=Mc x h
  have l:=high x h
  rw[ed _ h] at a b l
  refine ⟨?_,(w x h).D,s x h,a.1,a.2.1,a.2.2,by rw[hA,l],⟨cap x h,stronger x h⟩,small x h,b.1,b.2.1,b.2.2.1,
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
 have bonus: ¬ 293474*1000000≤1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+
   1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ):=by
  intro paid
  apply bad
  unfold ujH
  iterate 9 right
  left
  right
  left
  omega
 have lo:=D.hWF_lo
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
   cost (w x h).D+((w x h).D.n0+(w x h).D.n1)≤366488:=by
  have e:=(giv x h).bound
  have d:=e.1
  have n:=e.2.1
  unfold cost wY
  omega
 have stronger (x:K) (h:x∈S):
   100*cost (w x h).D+200*((w x h).D.n0+(w x h).D.n1)≤38466429 ∧
    (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)≤1101568+(denominator ((w x h).D.gj 2)).natDegree ∧
     (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)≤1048577+(denominator ((w x h).D.gj 2)).natDegree ∨
       16*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)≤3386742+7*(denominator ((w x h).D.gj 2)).natDegree)) ∧
    1000*cost (w x h).D+1278*(2*(w x h).D.n0+(w x h).D.n1)≤315615000+1210*(w x h).D.n3∧
    cost (w x h).D+((w x h).D.n0+(w x h).D.n1)≤106850+(denominator ((w x h).D.gj 2)).natDegree ∧
    u9c (w x h).D:=by
  have v:=(giv x h).narrow.2.2.1
  have n:=(giv x h).narrow.2.1
  have two:=(giv x h).all60
  have b:=(giv x h).uu3
  have den:=(giv x h).bound.2.2.2
  obtain ⟨frame63,_,_,lower,_,_,tail⟩:=giv x h
  have short:=tail.1
  have e63:=frame63.even60
  refine ⟨?_,?_,?_,?_,uCc1 (giv x h)⟩ <;> omega
 have small:=fun x h=> (giv x h).bound.2.1
 have big:=fun x h=> (giv x h).bound.2.2.2
 have mid:=fun x h=> (giv x h).nonzero
 let d:=w z hz
 let D:=fun x=> if h:x∈S then (w x h).D else d.D
 have ed (x:K) (h:x∈S):D x=(w x h).D:=dite_eq_left h
 have same (x:K) (h:x∈S):(D x).k=d.D.k:=by rw[ed _ h,(w x h).orders,d.orders]
 let A:=ugY d.D
 have hd:1998493≤ A.card:=by
  have m:d.D.n0+d.D.n1≤98659:=small z hz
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
 have bd (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)≤366488:=by
  rw[ed _ h];exact cap x h
 let B:=Finset.univ.filter (fun j:I=>3≤d.D.k j)
 have bt (x:K) (h:x∈S):B=Finset.univ.filter (fun j:I=>3≤(D x).k j):=by rw[same x h]
 have sh (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)≤(min 323920 (315615+21*(D x).n3/100))+(D x).n3:=by
  rw[ed x h]
  have broad:=(giv x h).all60
  have lim:=broad.2.2.2.2.1
  have v:=broad.2.2.1
  obtain ⟨fr72,_,_,_,short,_,cheap,_⟩:=giv x h
  have wr:=cheap
  clear * - v lim wr
  omega
 have cut (x:K) (h:x∈S):0≤(D x).n0+(D x).n1→cost (D x)+((D x).n0+(D x).n1)≤min ((3239197-3*((D x).n0+(D x).n1))/10) ((315615000-278*((D x).n0+(D x).n1)+210*(D x).n3)/1000)+(D x).n3:=by
  rw[ed x h]
  have broad:=(giv x h).all60
  have lim:=broad.2.2.2.2.1
  have v:=broad.2.2.1
  obtain ⟨_,_,_,_,short,_,cheap,_⟩:=giv x h
  have wr:=cheap
  intro _
  clear * - v short broad wr
  omega
 have rel72:∀x∈S,99500+(denominator ((D x).gj 2)).natDegree <
    cost (D x)+((D x).n0+(D x).n1) → ∀z∈S,cost (D z)+((D z).n0+(D z).n1)≤340196:=by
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
 refine ⟨f,⟨fun x h=> le_trans (by decide:186842≤186842) (wide x h),?_,r,?_⟩,wide,⟨pa,pb,r,g.WF,g.k,?_⟩,r,?_⟩
 ·intro T sub many B all x h
  rw[pa.interpolate sub (by omega) x h]
  exact Finset.dvd_sum fun y hy=> dvd_mul_of_dvd_right (all y hy) _
 ·intro x h
  have a:=rp x h
  have b:=Mc x h
  have l:=high x h
  rw[ed _ h] at a b l
  refine ⟨?_,(w x h).D,s x h,a.1,a.2.1,a.2.2,by rw[hA,l],⟨cap x h,stronger x h⟩,small x h,b.1,b.2.1,b.2.2.1,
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
end
section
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace ubr
variable {S:Finset K} {q:ℕ} {f:ubr S q}
theorem Hard.uBUs (hard:f.Hard) (wide:f.Wider) (hs:S.Nonempty)
  (stable:∃den:ℕ,∀z∈S,(denominator (f.a z)).natDegree=den) :
  (∃k den:ℕ,∃p:f.Bands k den 0,
   k≤366488∧186842≤den∧(4*k+p.r.l.natDegree≤1048577+den∨16*k+p.r.l.natDegree≤3386742+7*den)∧
    4*k+p.r.l.natDegree≤1101568+den∧k+p.r.l.natDegree≤384664)∧∀ z∈S,f.b z≠0:=by
 obtain ⟨den,st⟩:=stable
 obtain ⟨_,_,r,w⟩:=hard
 let k:=min (min 366488 ((1101568+den-r.l.natDegree)/4))
    (min (max ((1048577+den-r.l.natDegree)/4) ((3386742+7*den-r.l.natDegree)/16)) (384664-r.l.natDegree))
 have ln:r.l≠0:=right_ne_zero_of_mul (show f.H*r.l≠0 by rw[r.hl];exact ndomN)
 have hn:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn ln,udu] at hn
 have wd:186842≤den:=by
  obtain ⟨z,hz⟩:=hs
  rw[←st z hz]
  exact wide z hz
 have costs (z:K) (hz:z∈S): (f.a z).natDegree+r.l.natDegree≤k ∧
   (f.b z).natDegree≤k∧(f.c z).natDegree+r.l.natDegree≤4194300+k:=by
  obtain ⟨D,s,ha,hb,hc,hh,cap,_⟩:=(w z hz).2
  have v:=st z hz
  rw[ha] at v
  have hl:=congrArg natDegree hh
  rw[loc_deg,uk0] at hl
  have:=D.n_sum_eq_N
  norm_num[N] at this
  have bound:cost D+(D.n0+D.n1)≤k:=by unfold k;omega
  obtain ⟨a,b,c⟩:=degABC D
  rw[←ha] at a
  rw[←hb,natDegree_mul f.hn (w z hz).1] at b
  rw[←hc] at c
  norm_num[wY] at b c
  omega
 refine ⟨⟨k,den,⟨r,fun z hz=>(costs z hz).1,fun z hz=>(costs z hz).2.1,
   fun z hz=>(costs z hz).2.2,fun z hz=>le_of_eq (st z hz).symm,
   fun z _=>Nat.zero_le _,fun _=>r.ld⟩,?_⟩,fun z h=>(w z h).1⟩
 change _∧_∧(4*k+r.l.natDegree≤1048577+den∨16*k+r.l.natDegree≤3386742+7*den)∧
    4*k+r.l.natDegree≤1101568+den∧k+r.l.natDegree≤384664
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
theorem uCWR (hq:q=1∨q=2) (hs:100000001≤ S.card) (dep:f.Dependent)
  (hard:f.Hard) (wide:f.Wider) (choice:f.urN∨f.utM)
  (stable49:∃den:ℕ,∀z∈S,(denominator (f.a z)).natDegree=den) :
  ∃ U:Finset K,∃sub:U⊆S,100000000≤ U.card∧(f.restrict sub).Hard ∧
    (f.restrict sub).Wider∧((f.restrict sub).urN∨(f.restrict sub).utM) ∧
    (f.restrict sub).Linear:=by
 rcases f.to_linear hq hs dep with aa|⟨U,sub,big,lin⟩
 ·obtain ⟨a⟩:=aa
  exfalso
  obtain ⟨⟨k,den,p,pick⟩,bn⟩:=hard.uBUs wide (Finset.card_pos.mp (by omega)) stable49
  exact a.impossible p hq (by omega) wide bn hard pick.2.2
 ·refine ⟨U,sub,big,hard.restrict sub,wide.restrict sub,?_,lin⟩
  exact choice.imp (fun g => g.restrict sub) (fun ab => ab.restrict sub)
end ubr
end
section
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace ubr
variable {S:Finset K} {q:ℕ} {f:ubr S q}
theorem Linear.uBk5 (h:f.Linear) (hb:∀z∈S,f.b z≠0) (hn:S.Nonempty) :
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
     rw[add_pow_char _ _ 2,mul_pow,←pow_mul],
    pow_two (U+C (z^q)^2*V),←mul_assoc,e z hz]
  ring
variable (f)
theorem uBN5 (hard:f.Hard) (pa:udK.ueG S 84 f.a) (pb:udK.ueG S 84 (fun z=>f.H*f.b z)) (hq:q=1∨q=2) (hs:10000000000≤ S.card)
  (flat:∀s:f.udK,(∀i,s.T i=0) →
   ∃U:Finset K,∃sub:U⊆S,100000000≤ U.card∧(f.restrict sub).Dependent) :
  ∃U:Finset K,∃sub:U⊆S,100000000≤ U.card∧(f.restrict sub).Dependent:=by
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
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
open uby (denominator)
noncomputable def uAg7 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):ℤ :=
   4*spatialDegree (ext A.terminalK)+4*(2*spatialDegree (ext (A.terminalD B))+
    spatialDegree (ext (A.terminalY B)))+spatialDegree (ext R)-
    5*spatialDegree (ext (planeMap (A.secondG B)))+
    4*(B.den.natDegree:ℤ)+10*((D.n0:ℤ)+(D.n1:ℤ))
structure GRecord47 {D:ubN} (s:ubh D) where
 p:K[X]
 q:K[X]
 r:K[X]
 R:E
 T:E
 A:NativeAlphaData s p q R T
 B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q
 input:NativeInputs A r
 data:A.TerminalData B r
 variation:uAg7 A B<4*(D.n3:ℤ)+max (D.n3:ℤ) (uqW A B)
 volume:2*spatialDegree R+3*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+
  2*(D.n0:ℤ)+2*(D.n1:ℤ)≤169077
 joint:4*(((D.gj 2).natDegree:ℤ)-(denominator (D.gj 2)).natDegree)+
   6*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+8*spatialDegree R+
   8*((D.n0:ℤ)+(D.n1:ℤ))+
   12*((D.W_F:ℤ)-5242874+D.n0+D.n1)≤4194303+8*(D.n3:ℤ) ∨
   8*((D.W_F:ℤ)-5242874+D.n0+D.n1)+
   6*(((D.gj 2).natDegree:ℤ)-(denominator (D.gj 2)).natDegree)+
   6*((D.n0:ℤ)+(D.n1:ℤ))+6*spatialDegree R+
   8*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)≤3145727+6*(D.n3:ℤ)
theorem uAzd (unpaid:uqd s):Nonempty (GRecord47 s):=by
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
 rw[← cu,← uqq (A:=A) (B:=B) (r:=r),← cy] at var
 rw[← cy] at vol peak
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 refine ⟨⟨p,q,r,R,T,A,B,input,data,?_,?_,?_⟩⟩
 ·have t:2*spatialDegree (udG p q r)+
    4*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ))+
    spatialDegree R-5*(524288+(B.den.natDegree:ℤ))+4*(B.den.natDegree:ℤ)+
    10*((D.n0:ℤ)+(D.n1:ℤ))<4*(D.n3:ℤ)+max (D.n3:ℤ) (uqW A B):=by
   apply (Int.cast_lt (R:=ℚ)).mp
   simp only[terminalCoordinates] at var
   push_cast at var ⊢
   rw[max_eq_right (show (0:ℚ)≤max (D.n3:ℚ) (uqW A B:ℚ) from (Nat.cast_nonneg _).trans (le_max_left _ _))] at var
   exact var
  unfold uAg7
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
noncomputable def den47 (a b G e:K[X]) :=
  e^4*(a*b).derivative*Ndom^2+G^4*(a*b*Ndom).derivative
noncomputable def qden47 (a b G e t:K[X]):=den47 a b G e^2*t^4
noncomputable def qnum47 (a b G e H t m:K[X]) :=
  e^4*((C (Ndom.coeff 1))^2*a^4*G^8*H^4*m^4+
    (a*b).derivative*den47 a b G e*Ndom^2*t^4)
noncomputable def j47 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) :=
  A.layer.next*(A.terminalCross B)^2
theorem j_ne47 (data:A.TerminalData B r):j47 A B≠0 :=
 mul_ne_zero A.layer.next_ne (pow_ne_zero _ data.terminalCross_ne)
theorem uCPh (data:A.TerminalData B r) :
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
theorem uCPg (data:A.TerminalData B r) (input:NativeInputs A r) :
  planeMap (den47 (D.gj 2) (D.gj 1) (A.secondG B) B.den)=
   (planeMap Ndom)^2*(j47 A B)^2:=by
 have n:planeMap Ndom≠0:=plane_ne (by intro h;have d:=ucP.udu;rw[h,natDegree_zero] at d;omega)
 have h:(rationalOdd (udN D))^2 =
   planeMap ((D.gj 2*D.gj 1)*Ndom).derivative/(planeMap Ndom)^2:=by
  change rationalDerivative (planeMap (D.gj 2*D.gj 1)/planeMap Ndom)=_
  rw[uv7 _ _ n,ufU,
   ufU,derivative_mul (g:=Ndom)]
  simp only[map_add,map_mul (planeMap)]
 rw[uCPh data,h,den47,←input.q2]
 simp only[map_add,map_mul,map_pow]
 field_simp
 <;> ring
theorem uCRj (data:A.TerminalData B r) :
  A.terminalK^2=planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*
   (planeMap (A.secondG B))^4*data.direction^4+planeMap q*j47 A B*data.direction^2:=by
 have qeq:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 have gam:planeMap (C (Ndom.coeff 1))=planeMap (C A.gamma)^4:=by
  rw[←map_pow,←C_pow,A.gamma_eq]
 conv_rhs =>
  rhs
  lhs
  lhs
  rw[qeq]
 rw[data.K_eq,add_pow_char _ _ 2,gam,j47]
 ring
theorem uBEx (data:A.TerminalData B r) :
  rho data=ext (planeMap B.den*A.terminalK/(j47 A B*data.direction)):=by
 have fact:A.terminalD B ^2*A.terminalY B=j47 A B:=by
  rw[j47,NativeAlphaData.terminalD,NativeAlphaData.terminalY,mul_pow,
    mul_right_comm,←B.factor]
 have e:planeMap B.den*(A.terminalD B*A.terminalV B)^4/
    (A.terminalV B*data.S*A.terminalY B)=planeMap B.den*A.terminalK/(j47 A B*data.direction):=by
  rw[←fact,NativeAlphaData.terminalV,NativeAlphaData.TerminalData.S,data.det]
  field_simp[data.den_ne,data.root_ne,data.direction_ne,A.ulL B]
 rw[←e]
 simp only[rho,map_mul,map_pow,map_div₀]
end
section
private theorem g_weigh (e G P m M H l t a b d k j q F:E)
  (jn:j≠0) (dn:d≠0)
  (hl:H*l=M) (pm:P*m=t*l*d)
  (kd:k^2=b*a^2*G^4*d^4+q*j*d^2)
  (fd:F=P^4*(M^2*j^2)) :
  (e*P)^4*(b^2*a^4*(G*P)^8*H^4*m^4+q^2*F*M^2*t^4)=
   (e*k/(j*d))^4*(F^2*t^4):=by
 have k4:k^4=b^2*a^4*G^8*d^8+q^2*j^2*d^4:=by
  rw[show k^4=(k^2)^2 by ring,kd,add_pow_char _ _ 2];ring
 have pm4:=congrArg (fun x:E => x^4) pm
 rw[fd,←hl,div_pow,mul_pow e k,k4]
 field_simp[jn,dn]
 linear_combination e^4*P^8*H^4*b^2*a^4*G^8*pm4
theorem uBk2 (a b G e P:K[X]) :
  den47 a b (G*P) (e*P)=P^4*den47 a b G e:=by
 unfold den47
 ring
theorem uDA0 (data:A.TerminalData B r) (input:NativeInputs A r)
  {G e H l t m P:K[X]} (pn:P≠0)
  (g:G=A.secondG B*P) (e0:e=B.den*P)
  (hl:H*l=Ndom) (tn:t≠0)
  (pm:planeMap (P*m)=planeMap (t*l)*data.direction) :
  qden47 (D.gj 2) (D.gj 1) G e t≠0 ∧
   ext (planeMap (qnum47 (D.gj 2) (D.gj 1) G e H t m))=
    (rho data)^4*ext (planeMap (qden47 (D.gj 2) (D.gj 1) G e t)):=by
 have dn:Ndom≠0:=by
  intro h
  have d:=ucP.udu
  rw[h,natDegree_zero] at d
  omega
 have jn:=j_ne47 data
 have h:planeMap H*planeMap l=planeMap Ndom:=by rw[←map_mul,hl]
 have fd:planeMap (den47 (D.gj 2) (D.gj 1) G e)=
   planeMap P^4*(planeMap Ndom^2*j47 A B^2):=by
  rw[g,e0,uBk2,map_mul,map_pow,uCPg data input]
 constructor
 ·have an:planeMap (den47 (D.gj 2) (D.gj 1) G e)≠0:=by
   rw[fd]
   exact mul_ne_zero (pow_ne_zero _ (plane_ne pn))
    (mul_ne_zero (pow_ne_zero _ (plane_ne dn)) (pow_ne_zero _ jn))
  have nt:den47 (D.gj 2) (D.gj 1) G e≠0:=by intro n;exact an (by rw[n,map_zero])
  exact mul_ne_zero (pow_ne_zero 2 nt) (pow_ne_zero 4 tn)
 ·rw[uBEx,←map_pow,←map_mul]
  apply congrArg ext
  rw[map_mul,map_mul] at pm
  have u:=g_weigh (planeMap B.den) _ _ _ _ _ _ _ _ _ _ _ _ _ _ jn data.direction_ne h pm
   (uCRj data) fd
  rw[qnum47,qden47,←input.q2]
  simp only[map_mul,map_add,map_pow]
  rw[←map_mul planeMap B.den P,←e0,←map_mul planeMap (A.secondG B) P,←g] at u
  exact u
end
section
theorem uCHq {k u w i v:ℤ} (ui:0 ≤ i) (ku : -i≤k) (un:0≤u)
  (wu:w≤u+i) (neg:w<0 → -w≤k)
  (vn:0≤v) (vu:v≤1) (sh:v=1→2≤u∧w≤0∧(w<0→1-w≤k))
  (so:w+4*v-3*i≤2*k) :
  4*|k-u+w|+v≤4*k+4*u-w+10*i-4*v:=by
 by_cases z:0≤k-u+w
 ·rw[abs_of_nonneg z];omega
 rw[abs_of_nonpos (le_of_not_ge z)]
 omega
theorem uCHp {k u w i g h v:ℤ}
  (ui:0 ≤ i) (ku : -i≤k) (un:0≤u)
  (wu:w≤2*u+i) (so:w+4*v-3*i≤2*k)
  (vn:0≤v) (iv:i+v≤1) (gp:0<g)
  (mn:min (4*(2*g-w-u)) (4*g-2*(u+i))  ≤  4*h)
  (eq:0< h → k=u-w) :
  max v (2*u-w+2*i-4*v)≤4*k+4*u-w-4*g+10*i-4*v+4*max 0 h:=by
 apply max_le <;> omega
theorem g_local_w {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (gp:0< n.secondNumerator)
  (rn:0≤2*n.terminalDenominator+n.finalSource) :
  n.secondNumerator-n.firstDirection≤2*(2*n.terminalDenominator+n.finalSource)+kind.lowAllowance:=by
 have ip:0≤ kind.lowAllowance:=by cases kind<;>decide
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
  (h1:rho data+1≠0) :
  let n:=data.pointNumbers x m
  min (4*(2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-
   (2*n.terminalDenominator+n.finalSource)))
   (4*n.secondNumerator-2*(2*n.terminalDenominator+n.finalSource+kind.lowAllowance))
   ≤4*ord x (rho data+1):=by
 let n:=data.pointNumbers x m
 have ea:ext (rhoErrorA data)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (plane_ne B.den_ne)
   (mul_ne_zero (pow_ne_zero _ (plane_ne (C_ne_zero.mpr A.gamma_ne))) (plane_ne D.ucc)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.ulL B)))
 have eb:ext (rhoErrorB A B)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (plane_ne data.secondG_ne) (plane_ne A.layer.den_ne)) data.terminalCross_ne)
 have es:ext (rhoErrorA data)+ext (rhoErrorB A B)≠0:=by
  rw[← uwA data]
  exact h1
 have hm:=ulG x ea eb es
 rw[← uwA data] at hm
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
noncomputable def fee47 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) (x:L):ℤ :=
   4*ord x (ext A.terminalK)+4*(2*ord x (ext (A.terminalD B))+
    ord x (ext (A.terminalY B)))+ord x (ext R)-
    5*ord x (ext (planeMap (A.secondG B)))+
    4*ord x (ext (planeMap B.den))+10*ucY D x-4*udQ D x
theorem uCHl (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (zero:ord x (ext (planeMap (A.secondG B)))=0) :
  |ord x ((rho data)^4)|+udQ D x≤fee47 A B x:=by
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
 rw[ord_pow x (rho_ne data),o,fee47,ai,av]
 change |((4:ℕ):ℤ)*(n.secondDenominator+n.determinantRoot-
  (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))|+kind.threeCredit ≤
  4*n.determinantRoot+4*(2*n.terminalDenominator+n.finalSource)+n.firstDirection-
   5*n.secondNumerator+4*n.secondDenominator+10*kind.lowAllowance-4*kind.threeCredit
 clear * - bound zd zero
 have pos71:=le_abs_self (n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection))
 have neg71:=neg_le_abs (n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection))
 rw [← le_sub_iff_add_le,abs_le]
 dsimp only [n] at bound zd zero pos71 neg71 ⊢
 constructor <;> omega
theorem uCHm (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (nz:ord x (ext (planeMap (A.secondG B)))≠0)
  (sn:(rho data)^4+1≠0) :
  max (udQ D x) (upo A B x)≤fee47 A B x+max 0 (ord x ((rho data)^4+1)):=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨_,ai,av⟩:=atSite.site_values
 let n:=data.pointNumbers x m
 change TerminalPointRows kind n at pr
 change n.secondNumerator≠0 at nz
 have si:=u6G data input atSite pr
 have gp:=lt_of_le_of_ne pr.second_numerator_nonneg (Ne.symm nz)
 have sw:=g_local_w pr gp si.rn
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
 specialize bound (by intro h;have:=hunit h;unfold n at *;omega)
 unfold upo uhd
 rw[fee47,ai,av,pw,ord_pow x h1]
 change max kind.threeCredit (if n.secondNumerator=0 then 0 else max 0
   (2*(2*n.terminalDenominator+n.finalSource)-(n.secondNumerator-n.firstDirection)+
   2*kind.lowAllowance-4*kind.threeCredit))≤4*n.determinantRoot+4*(2*n.terminalDenominator+n.finalSource)+n.firstDirection-
   5*n.secondNumerator+4*n.secondDenominator+10*kind.lowAllowance-4*kind.threeCredit+
    max 0 (((4:ℕ):ℤ)*ord x (rho data+1))
 unfold n at *
 omega
end
section
noncomputable def u5S (G:K[X]) (P:EL) (x:L):ℤ :=
  if ord x (ext (planeMap G))=0 then -|ord x P| else max 0 (ord x (P+1))
def u3h (G:K[X]) (P:EL):Prop :=
 P≠0∧(P+1≠0 → ∃ A:Finset L,∀ S:Finset L,A⊆S → 0 < ∑ x∈S,u5S G P x)
theorem uCHr (data:A.TerminalData B r) (input:NativeInputs A r)
  (var:uAg7 A B<4*(D.n3:ℤ)+max (D.n3:ℤ) (uqW A B)) :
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
 have point (x:L) (_:x∈S) :
   max (udQ D x) (upo A B x)≤fee47 A B x+u5S (A.secondG B) ((rho data)^4) x:=by
  unfold u5S
  split
  ·rename_i h
   rw[upo,uhd,if_pos h]
   have a:=uCHl data input x h
   have b:0≤udQ D x:=by unfold udQ;split <;> decide
   omega
  ·rename_i h
   exact uCHm data input x h sn
 have sm₀:=Finset.sum_le_sum point
 have av:=umP D S
 have cv:=uo9 D input.cap S (Finset.subset_union_right.trans hs)
 have ed:spatialDegree e=(B.den.natDegree:ℤ):=by
  rw[show e=ext (planeMap B.den) from rfl,uec _ _ (plane_ne B.den_ne),
   spatialDegree_algebraMap]
 have sm:=le_trans (max_le
    (Finset.sum_le_sum (s:=S) (fun x _ => le_max_left (udQ D x) (upo A B x)))
    (Finset.sum_le_sum (s:=S) (fun x _ => le_max_right (udQ D x) (upo A B x)))) sm₀
 rw[uACI A B S sg,cv] at sm
 change max (D.n3:ℤ) (uqW A B) ≤ ∑ x∈S,(4*ord x k+4*(2*ord x d+ord x y)+ord x rv-
   5*ord x g+4*ord x e+10*ucY D x-4*udQ D x+
   u5S (A.secondG B) ((rho data)^4) x) at sm
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,
   Finset.sum_add_distrib,← Finset.mul_sum,
   ucW g S sg,ucW rv S sr,ucW k S sk,
   ucW d S sd,ucW y S sy,ucW e S se] at sm
 change 4*spatialDegree k+4*(2*spatialDegree d+spatialDegree y)+spatialDegree rv-
    5*spatialDegree g+4*(B.den.natDegree:ℤ)+10*((D.n0:ℤ)+(D.n1:ℤ))<4*(D.n3:ℤ)+max (D.n3:ℤ) (uqW A B) at var
 push_cast at av
 linarith only[sm,ed,var,av,cv]
end
section
private theorem g_compare (G:K[X]) (P Q:EL) (pn:P≠0) (qn:Q≠0)
  (ps:P+1≠0) (qs:Q+1≠0) (n:P+Q≠0) (x:L)
  (same:ord x (ext (planeMap G))≠0 →
    ord x P=ord x Q∧ord x (P+1)=ord x (Q+1)) :
  u5S G P x+u5S G Q x≤2*ord x (P+Q)-ord x P-ord x Q:=by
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
  (same:∀x:L,ord x (ext (planeMap G))≠0 →
    ord x P=ord x Q∧ord x (P+1)=ord x (Q+1)) :
  P=Q:=by
 by_cases ps:P+1=0
 ·exact add_right_cancel (ps.trans (m.mp ps).symm)
 have qs:Q+1≠0:=mt m.mpr ps
 by_contra neq
 have n:P+Q≠0:=fun h => neq ((eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _))
 obtain ⟨A,pa⟩:=p.2 ps
 obtain ⟨B,pb⟩:=q.2 qs
 let S:=A ∪ B ∪ (terminalSupport P ∪ terminalSupport Q ∪ terminalSupport (P+Q))
 have p1:=pa S (by intro x hx;simp[S,hx])
 have p2:=pb S (by intro x hx;simp[S,hx])
 have sp:terminalSupport P ⊆ S:=by intro x hx;simp[S,hx]
 have sq:terminalSupport Q ⊆ S:=by intro x hx;simp[S,hx]
 have sr:terminalSupport (P+Q) ⊆ S:=by intro x hx;simp[S,hx]
 have bound:=Finset.sum_le_sum (s:=S) (fun x _ => g_compare G P Q p.1 q.1 ps qs n x (same x))
 rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
   ←Finset.mul_sum,ucW P S sp,ucW Q S sq,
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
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
-- The low-site factor in the second branch is squarefree. A square
-- relation can pay for one copy of this factor using E.
def uAC9 (a b l A:K[X]):Prop:=
 (¬ A^3∣a*b*l^3) ∨
 a.natDegree+b.natDegree+2*l.natDegree<3*A.natDegree ∨
 ∃E:K[X],E≠0∧l∣b*E∧(a.natDegree+b.natDegree+l.natDegree+E.natDegree<3*A.natDegree ∨
   a.natDegree+b.natDegree+3*E.natDegree<3*A.natDegree+l.natDegree)
structure Mass60:Prop where
 dd:s.D.natDegree+4*(2097152-f.H.natDegree)≤1347384
 ud:∀i,(s.U i).natDegree+4*(2097152-f.H.natDegree)≤3444532
 vd:∀i,(s.V i).natDegree+4*(2097152-f.H.natDegree)≤5541684
 wide:∀z∈S,∀r:f.Rich,uAC9 (f.a z) (f.b z) r.l (denominator (f.a z))
structure Square where
 mass:s.Mass60
 t:K[X]
 dn:s.D=t^2
 h:Fin 2 → K[X]
 flat:∀ i,s.u i=(h i)^2
 κ:K[X]
 kd:κ.natDegree≤0
 mh:hasseDeriv 2 Ndom=κ*Ndom.derivative
theorem uux (h60:s.Mass60) (t:K[X]) (de:s.D=t^2) (flat:∀i,s.T i=0) :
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
theorem td:g.t.natDegree≤728352:=by
 have b:=g.mass.dd
 rw[g.dn,natDegree_pow] at b
 omega
theorem uz_sq (z:K):s.uz z=(g.hz z)^2:=by
 rw[uz,hz,part,part,g.flat,g.flat,zc47,add_pow_char _ _ 2,mul_pow]
theorem nz_sq (z:K):part s.U (C (z^q)^2)=(g.nz z)^2:=by
 rw[s.u_part,g.dn,show part s.u (C (z^q)^2)=(g.hz z)^2 from g.uz_sq z,
  nz,add_pow_char (g.t*f.msg z) (f.H*g.hz z) 2,mul_pow,mul_pow,msg]
theorem tt60:g.t.natDegree+2*(2097152-f.H.natDegree)≤684200:=by
 have b:=g.mass.dd
 rw[g.dn,natDegree_pow] at b
 omega
theorem tt74:g.t.natDegree+2*(2097152-f.H.natDegree)≤673692:=by
 have b:=g.mass.dd
 rw[g.dn,natDegree_pow] at b
 omega
theorem nd (z:K):(g.nz z).natDegree+2*(2097152-f.H.natDegree)≤1722266:=by
 have u:=g.mass.ud
 have b:=part_deg (n:=3444532-4*(2097152-f.H.natDegree)) (A:=s.U)
  (fun i=>by have:=u i;omega) (z^q) 2
 rw[g.nz_sq,natDegree_pow] at b
 have:=f.hd
 omega
theorem rl60 (r:f.Rich):r.l.natDegree=2097152-f.H.natDegree:=by
 have ln:r.l≠0:=by intro e;exact ndomN (by rw[←r.hl,e,mul_zero])
 have hd:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn ln,udu] at hd
 omega
include g in
theorem W60 (r:f.Rich) (i:Fin 2):
  (s.W i).natDegree+5*r.l.natDegree≤721516:=by
 have lo:=r.ld
 rw[rl60 r] at lo ⊢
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
theorem wz_formula (z:K) :
  s.wz z=f.H*(g.hz z)^4+g.t^2*s.vz z:=by
 rw[s.wz_eq,g.uz_sq,g.dn,←pow_mul]
theorem wz_main (z:K) :
  f.H^3*s.wz z=(g.nz z)^4+g.t^2*part s.V (C (z^q)^4):=by
 rw[show (g.nz z)^4=((g.nz z)^2)^2 by ring,←g.nz_sq,←g.dn]
 rw[wz,part,part,part,zc47,add_pow_char _ _ 2,mul_pow,←pow_mul]
 linear_combination s.W_eq 0+C (z^q)^4*s.W_eq 1
end Square
end
section
theorem uBj0 (κ P t V e n:K[X]) (kd:κ.natDegree≤0)
  (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (h:Ndom^3*P=n^4+t^2*e^4*V) (vd:V.natDegree+3*e.natDegree≤5541684)
  (pn:L κ P≠0):(L κ P).natDegree+749772≤2*t.natDegree+e.natDegree:=by
 have E:=congrArg natDegree (cubic_flat κ Ndom P t V e n mh h)
 rw[natDegree_mul (pow_ne_zero _ ndomN) pn,natDegree_pow,udu] at E
 let R:=t^2*e^4*V
 have rd:R.natDegree≤2*t.natDegree+5541684+e.natDegree:=by
  have d:=natDegree_mul_le (p:=t^2*e^4) (q:=V)
  have d':=natDegree_mul_le (p:=t^2) (q:=e^4)
  rw[natDegree_pow,natDegree_pow] at d'
  unfold R
  omega
 have ld:(L κ R).natDegree≤ R.natDegree:=by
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
theorem msg_bound (t B H N y h zz:K[X])
  (m1:H^2∣zz+(H*B*y).derivative) (e:N=t*y+H*h)
  (td:t.natDegree+2*(2097152-H.natDegree)≤673692) (bd:B.natDegree≤366488)
  (hd:1998493≤ H.natDegree) (hu:H.natDegree≤2097152)
  (nd:N.natDegree+2*(2097152-H.natDegree)≤1722266) (zd:zz.natDegree+(2097152-H.natDegree)≤3512212)
  (zflat:zz.derivative=0) :
  ∃R:K[X],R.derivative=0∧H^2*R=t^2*zz+(H*B*t*N).derivative∧t∣R+t.derivative*B*h ∧
   (R≠0 → R.natDegree+(2097152-H.natDegree)+147≤ t.natDegree):=by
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
theorem md (z:K) (mn:g.Mz r z≠0):(g.Mz r z).natDegree+749772≤2*g.t.natDegree+r.l.natDegree:=by
 refine uBj0 g.κ _ g.t (part s.V (C (z^q)^4)) r.l (r.l*g.nz z)
  g.kd g.mh ?_ ?_ mn
 swap
 ·rw[rl60 r]
  have v:=part_deg (n:=5541684-4*(2097152-f.H.natDegree)) (A:=s.V)
   (fun i=>by have:=g.mass.vd i;omega) (z^q) 4
  have:=f.hd
  omega
 rw[←r.hl]
 linear_combination r.l^4*g.wz_main z
theorem coeff_dvd (z:K) (hz:z∈S) :
  g.t^2∣f.a z*g.Mz r z+r.l*f.b z*g.t.derivative^2*(g.hz z)^2:=by
 obtain ⟨k,e⟩:=s.vz_dvd z hz
 rw[g.dn,g.uz_sq] at e
 have eq:r.l*s.wz z=Ndom*(g.hz z)^4+g.t^2*(r.l*s.vz z):=by
  rw[g.wz_formula,←r.hl]
  ring
 refine ⟨f.a z*L g.κ (r.l*s.vz z)+g.t.derivative^2*r.l*k,?_⟩
 rw[Mz,eq,delta_row _ _ _ _ _ _ g.mh]
 linear_combination g.t.derivative^2*r.l*e
theorem uArz (z:K) (hz:z∈S) :
  ∃R:K[X],R.derivative=0∧f.H^2*R=g.t^2*r.M1 z+(f.H*f.b z*g.t*g.nz z).derivative ∧
    f.a z*f.b z*g.Mz r z=r.l*R^2:=by
 obtain ⟨R,rf,main,⟨j,je⟩,rd⟩:=msg_bound g.t (f.b z) f.H (g.nz z) (f.msg z) (g.hz z)
  (r.M1 z) (r.m1 z hz) rfl g.tt74 (f.bd z hz) f.hd f.hu (g.nd z) (r.tight54 z hz).2.1 (r.flat1 z hz)
 refine ⟨R,rf,main,?_⟩
 have dvd:g.t^2∣f.a z*f.b z*g.Mz r z+r.l*R^2:=by
  obtain ⟨k,ke⟩:=g.coeff_dvd r z hz
  refine ⟨f.b z*k+r.l*j^2,?_⟩
  have js:=congrArg (fun x:K[X] => x^2) je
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
    have eu:=rl60 r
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
    have:=rl60 r
    omega
  have e:f.a z*f.b z*g.Mz r z+r.l*R^2=0 :=
   Classical.byContradiction fun n => (not_lt.mpr (natDegree_le_of_dvd dvd n)) low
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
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
theorem LL_zero (κ P:K[X]) (kd:κ.natDegree≤0) :
  L κ (L κ P)=0:=by
 have hd:κ.derivative=0:=derivative_of_natDegree_zero (by omega)
 have h₂:hasseDeriv 2 κ=0:=by
  obtain ⟨k,ke⟩:=natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero kd)
  rw[←ke]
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
theorem u4F (κ S P:K[X]) :
  L κ (S*P)=S*L κ P+S.derivative*P.derivative+L κ S*P:=by
 unfold L
 rw[unR,derivative_mul]
 ring
theorem uA0K (κ S M x:K[X]) (mn:M≠0) (flat:L κ M=0)
  (id:S*M=x^4) :
  S*L κ S+S.derivative^2=0:=by
 have a:=congrArg (L κ) id
 have b:=congrArg derivative id
 have d:L κ (x^4)=0:=by rw[L,uku,ufG,mul_zero,zero_add]
 rw[u4F,flat,mul_zero,zero_add,d] at a
 rw[derivative_mul,ufG] at b
 apply mul_right_cancel₀ mn
 linear_combination S*a+S.derivative*b-S*S.derivative*M.derivative*CharTwo.two_eq_zero (R:=K[X])
theorem uAt1 (κ A P:K[X]) (an:A≠0)
  (cop:IsCoprime A A.derivative)
  (id:A*P*L κ (A*P)+(A*P).derivative^2=0) :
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
private theorem uAur {F:Type*} [Field F] [CharP F 2] (a:F[X]) (an:a≠0) :
  ∃ c:F[X],c≠0∧c*denominator a=a:=by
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
   A*(y*l^2)=x*l^3:=by rw[←mul_assoc,←eq];ring
   _=A*(A*z):=by rw[hz];ring
 have twice:A∣y*l:=by
  apply (sf.dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[mul_pow]
  exact sub.trans (mul_dvd_mul (dvd_pow_self y (by decide:2≠0)) (dvd_refl _))
 obtain ⟨z,hz⟩:=twice
 exact ⟨z,by rw[show x*l^2=x*l*l by ring,eq,mul_assoc,hz];ring⟩
private theorem wide_deg (a b l c A:K[X]) (cn:c≠0) (dn:A≠0) (bn:b≠0) (ln:l≠0)
  (wide:uAC9 a b l A)
  (f:c*A=a) (cop:IsCoprime A A.derivative) (d:A^2∣c*b*l^3)
  (alt:∀ E q:K[X], E≠0 → b*E=l*q → A^2∣c*q*E^3) :
  False:=by
 have d₂:=uBPd A l (c*b) dn cop d
 have deg:=natDegree_le_of_dvd d₂ (mul_ne_zero (mul_ne_zero cn bn) (pow_ne_zero _ ln))
 rw[natDegree_pow,natDegree_mul (mul_ne_zero cn bn) (pow_ne_zero _ ln),
   natDegree_mul cn bn,natDegree_pow] at deg
 have dc:=congrArg natDegree f
 rw[natDegree_mul cn dn] at dc
 rcases wide with no|gap|⟨E,en,⟨q,hq⟩,gap|gap2⟩
 ·apply no
  rw[←f,show c*A*b*l^3=A*(c*b*l^3) by ring,show A^3=A*A^2 by ring]
  exact mul_dvd_mul_left _ d
 ·omega
 ·-- After one trimming we can multiply by E, remove the low-site
  -- factor from b E and trim again, keeping just two powers of l.
  have qn:q≠0:=right_ne_zero_of_mul (show l*q≠0 by rw[←hq];exact mul_ne_zero bn en)
  have step:A^2∣c*q*l^3:=by
   rw[show c*q*l^3=c*b*l^2*E by linear_combination -(c*l^2)*hq]
   exact dvd_mul_of_dvd_left d₂ _
  have pay:=uBPd A l (c*q) dn cop step
  have cost:=natDegree_le_of_dvd pay (mul_ne_zero (mul_ne_zero cn qn) (pow_ne_zero _ ln))
  rw[natDegree_pow,natDegree_mul (mul_ne_zero cn qn) (pow_ne_zero _ ln),natDegree_mul cn qn,natDegree_pow] at cost
  have e:=congrArg natDegree hq
  rw[natDegree_mul bn en,natDegree_mul ln qn] at e
  omega
 ·have qn:q≠0:=right_ne_zero_of_mul (show l*q≠0 by rw[←hq];exact mul_ne_zero bn en)
  have pay:=uBPd A E (c*q) dn cop (alt E q en hq)
  have cost:=natDegree_le_of_dvd pay (mul_ne_zero (mul_ne_zero cn qn) (pow_ne_zero _ en))
  rw[natDegree_pow,natDegree_mul (mul_ne_zero cn qn) (pow_ne_zero _ en),natDegree_mul cn qn,natDegree_pow] at cost
  have e:=congrArg natDegree hq
  rw[natDegree_mul bn en,natDegree_mul ln qn] at e
  omega
private theorem uDAD (a d c b l r M:K[X])
  (f:c*d=a) (e:a*b*M=l*(r^2)^2) :
  d*(c*b*l^3)*M=(l*r)^4:=by
 linear_combination l^3*e+b*l^3*M*f
theorem uD1n (κ a b l Q R:K[X]) (kd:κ.natDegree≤0)
  (an:a≠0) (bn:b≠0) (ln:l≠0) (flat:R.derivative=0)
  (eq:a*b*L κ Q=l*R^2)
  (wide:uAC9 a b l (denominator a)) :
  L κ Q=0:=by
 by_contra mn
 obtain ⟨r,re⟩:=(uiP _).mp flat
 obtain ⟨c,cn,f⟩:=uAur a an
 have dn:=(uta _ an).1
 rw[re] at eq
 have prod:=uDAD a (denominator a) c b l r (L κ Q) f eq
 have e:=uA0K κ (denominator a*(c*b*l^3)) (L κ Q) (l*r) mn (LL_zero κ Q kd) prod
 have d:=uAt1 κ (denominator a) (c*b*l^3) dn (ueT a an) e
 exact wide_deg a b l c _ cn dn bn ln wide f (ueT a an) d (fun E q _ hq => by
  have prodE:denominator a*(c*q*E^3)*(L κ Q)=(E*r)^4:=by
   apply mul_left_cancel₀ ln
   calc
    l*(denominator a*(c*q*E^3)*(L κ Q))=(c*denominator a)*(l*q)*E^3*(L κ Q):=by ring
    _=a*(b*E)*E^3*(L κ Q):=by rw[f,←hq]
    _=(a*b*L κ Q)*E^4:=by ring
    _=(l*(r^2)^2)*E^4:=by rw[eq]
    _=l*(E*r)^4:=by ring
  exact uAt1 κ (denominator a) (c*q*E^3) dn (ueT a an)
   (uA0K κ _ (L κ Q) (E*r) mn (LL_zero κ Q kd) prodE))
theorem uD1m (κ a b l:K[X])
  (an:a≠0) (bn:b≠0) (ln:l≠0)
  (wide:uAC9 a b l (denominator a)) :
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
 have e:=uA0K κ _ _ _ mn flat prod
 exact wide_deg a b l c _ cn dn bn ln wide f (ueT a an)
  (uAt1 κ (denominator a) (c*b*l^3) dn (ueT a an) e) (fun E q _ hq => by
  have prodE:denominator a*(c*q*E^3)*(a^3*(l*b^3))=(a*b*E)^4:=by
   calc
    _=(c*denominator a)*a^3*(l*q)*b^3*E^3:=by ring
    _=a*a^3*(b*E)*b^3*E^3:=by rw[f,←hq]
    _=(a*b*E)^4:=by ring
  exact uAt1 κ (denominator a) (c*q*E^3) dn (ueT a an)
   (uA0K κ _ _ (a*b*E) mn flat prodE))
namespace Square
variable {s} (g:s.Square) (r:f.Rich)
theorem zero_label (w:f.Wide) (z:K) (hz:z∈S) (bn:f.b z≠0) :
  g.Mz r z=0:=by
 have ln:r.l≠0:=by intro e; exact ndomN (by rw[←r.hl,e,mul_zero])
 obtain ⟨R,rf,_,eq⟩:=g.uArz r z hz
 exact uD1n _ _ _ _ _ _ g.kd (f.an z hz) bn ln rf eq (g.mass.wide z hz r)
def M (i:Fin 2):=L g.κ (r.l*s.W i)
theorem m_part (z:K) :
  g.Mz r z=g.M r 0+zc47 q z^2*g.M r 1:=by
 rw[Mz,wz,part,show r.l*(s.W 0+zc47 q z^2*s.W 1)=r.l*s.W 0+(zc47 q z)^2*(r.l*s.W 1) by ring]
 unfold M L
 simp only[map_add,unR,uAnd,ulk,derivative_mul,
  uc9,derivative_C,zero_mul,zero_add,zero_pow (by decide:2≠0)]
 ring
theorem zero_both (w:f.Wide) (hq:q=1∨q=2)
  {x y:K} (hx:x∈S) (hy:y∈S) (bx:f.b x≠0) (byy:f.b y≠0) (ne:x≠y) :
  ∀i,g.M r i=0:=by
 have X₀:=g.zero_label r w x hx bx
 have Y₀:=g.zero_label r w y hy byy
 rw[g.m_part] at X₀ Y₀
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
 A:Fin 2 → K[X]
 B:Fin 2 → K[X]
 eq:∀ i,r.l*s.W i=A i^4+Ndom*B i^4
theorem parts (zero:∀i,L g.κ (r.l*s.W i)=0):Nonempty (Parts (s:=s) r):=by
 obtain ⟨md,mn,_⟩:=ue4
 choose A B eq using fun i => uAkO _ _ g.κ _ mn md
  (derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero g.kd)) g.mh (zero i)
 exact ⟨⟨A,B,eq⟩⟩
theorem wp (i:Fin 2) :
  Ndom^3*(r.l*s.W i)=(r.l*(g.t*f.recv i+f.H*g.h i))^4+g.t^2*r.l^4*s.V i:=by
 have e:=s.W_eq i
 rw[s.ui,g.dn,g.flat] at e
 have e2:g.t^2*f.recv i^2+f.H^2*(g.h i)^2=(g.t*f.recv i+f.H*g.h i)^2:=by
  rw[add_pow_char _ _ 2,mul_pow,mul_pow]
 rw[e2,←pow_mul] at e
 rw[←r.hl]
 linear_combination r.l^4*e
theorem ab_small (A B W:K[X]) (e:W=A^4+Ndom*B^4)
  (wd:W.natDegree≤721516) (bn:B≠0) :
  A≠0∧4*A.natDegree=2097152+4*B.natDegree:=by
 have d2:Ndom*B^4=W+A^4:=by
  rw[e,add_comm (A^4),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have low:=natDegree_add_le W (A^4)
 rw[←d2,natDegree_mul ndomN (pow_ne_zero _ bn),udu,natDegree_pow,natDegree_pow] at low
 have d1:A^4=W+Ndom*B^4:=by
  rw[e,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have hi:=natDegree_add_le W (Ndom*B^4)
 rw[←d1,natDegree_pow,natDegree_mul ndomN (pow_ne_zero _ bn),udu,natDegree_pow] at hi
 refine ⟨?_,by omega⟩
 intro z
 rw[z,natDegree_zero] at low
 omega
namespace Parts
variable {r} (p:Parts (s:=s) r)
theorem adiv (i:Fin 2):g.t∣(p.A i)^2:=by
 have wz:r.l*s.W i=Ndom*(g.h i)^4+g.t^2*(r.l*s.v i):=by
  rw[W,g.flat,g.dn,←r.hl]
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
 have d4:g.t^2∣(p.A i)^4 :=
  dn.dvd_mul_left.mp ⟨_,v⟩
 rw[show (p.A i)^4=((p.A i)^2)^2 by ring] at d4
 exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp d4
end Parts
end
namespace Parts
variable {r} (p:Parts (s:=s) r)
include g
theorem degree_A (i:Fin 2) (an:p.A i≠0) :
  2*2097152+4*(p.A i).natDegree≤2*g.t.natDegree+5566300:=by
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
 have c:=rl60 r
 have v:=g.mass.vd i
 omega
theorem degree_B (i:Fin 2) (bn:p.B i≠0) :
  4*(p.B i).natDegree+725156≤2*g.t.natDegree:=by
 have wd:(r.l*s.W i).natDegree≤721516:=by
  have:=g.W60 r i
  exact natDegree_mul_le.trans (by omega)
 have h:=ab_small _ _ _ (p.eq i) wd bn
 have e:=p.degree_A g i h.1
 omega
theorem uD1Y (i:Fin 2):(r.l*s.W i).natDegree≤687200:=by
 have m:=g.W60 r i
 have c:=rl60 r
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
theorem pair_AB (i j:Fin 2):p.A i*p.B j=p.A j*p.B i:=by
 have E:(p.A i*p.B j+p.A j*p.B i)^4 =
   r.l*s.W i*p.B j^4+r.l*s.W j*p.B i^4:=by
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2]
  linear_combination -(p.B j)^4*p.eq i-(p.B i)^4*p.eq j-
   Ndom*(p.B i)^4*(p.B j)^4*CharTwo.two_eq_zero (R:=K[X])
 let D:=p.A i*p.B j+p.A j*p.B i
 have low (x y:Fin 2) :
   (r.l*s.W x*p.B y^4).natDegree<2*g.t.natDegree∨r.l*s.W x*p.B y^4=0:=by
  by_cases h:p.B y=0
  ·exact Or.inr (by simp[h])
  have b:=p.degree_B g y h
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
theorem op_quad (a κ Q:K[X]) (flat:L κ Q=0):op a κ (a*Q)=0:=by
 apply op_aM
 exact (eq_neg_of_add_eq_zero_left flat).trans (CharTwo.neg_eq _)
theorem shift_op (κ a b c H l t n W R δ:K[X])
  (flat:δ.derivative=0)
  (mh:hasseDeriv 2 (H*l)=κ*(H*l).derivative)
  (wf:L κ (l*W)=0)
  (eq:a*n^4+H*b*t^2*n^2+c*t^4=H^3*a*W)
  (jf:(H*b*t*(R*t+δ*n)).derivative=0) :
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
   op_aM _ _ _ mh,op_quad _ _ _ wf,mul_zero,mul_zero,zero_add,mul_zero,add_zero] at u
 exact u
namespace Square
variable {s} (g:s.Square) (r:f.Rich)
theorem uCWY (w:f.Wide) (z:K) (hz:z∈S) (bn:f.b z≠0) :
  (f.H*f.b z*g.t*g.nz z).derivative=g.t^2*r.M1 z:=by
 obtain ⟨R,_,main,eq⟩:=g.uArz r z hz
 have ln:r.l≠0:=by intro e; exact ndomN (by rw[←r.hl,e,mul_zero])
 rw[g.zero_label r w z hz bn,mul_zero] at eq
 have n:=sq_eq_zero_iff.mp ((mul_eq_zero.mp eq.symm).resolve_left ln)
 rw[n,mul_zero] at main
 exact (eq_neg_of_add_eq_zero_right main.symm).trans (CharTwo.neg_eq _)
theorem row_actual (z:K) (hz:z∈S) :
  f.a z*(g.nz z)^4+f.H*f.b z*g.t^2*(g.nz z)^2+f.c z*g.t^4=
   f.H^3*f.a z*s.wz z:=by
 have e:=(s.eq_row z hz).1
 rw[g.dn,g.nz_sq] at e
 linear_combination g.t^2*e-f.a z*g.wz_main z +
  (g.t^4*f.c z-f.a z*g.t^2*part s.V (C (z^q)^4))*CharTwo.two_eq_zero (R:=K[X])
def twist (z:K) (σ:ubh D):=f.H*f.b z*g.t*(σ.R*g.t+delta σ*g.nz z)
theorem twist_flat (w:f.Wide) (z:K) (hz:z∈S) (bn:f.b z≠0)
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
theorem op_eq (w:f.Wide) (z:K) (hz:z∈S) (bn:f.b z≠0)
  (σ:ubh D) (a:f.a z=D.gj 2) (b:f.H*f.b z=D.gj 1)
  (c:f.c z=D.gj 0) (m1:r.M1 z=Mi D 1) :
  (f.b z*g.t)^4*OpSite σ g.κ=(g.twist z σ)^2*op (f.a z) g.κ (r.l*f.b z^3):=by
 have h:=shift_op g.κ (f.a z) (f.b z) (f.c z) f.H r.l g.t (g.nz z) (s.wz z) σ.R
  (delta σ) (uif _) (by rw[r.hl];exact g.mh)
  (g.zero_label r w z hz bn) (g.row_actual z hz) (g.twist_flat r w z hz bn σ b m1)
 unfold OpSite
 rw[←a,←b,←c,←r.hl]
 exact h
end Square
end
namespace Square
variable {s} (g:s.Square) (r:f.Rich)
theorem plane_eq (w:f.Wide) (z:K) (hz:z∈S) (bn:f.b z≠0)
  (σ:ubh D) (a:f.a z=D.gj 2) (b:f.H*f.b z=D.gj 1)
  (c:f.c z=D.gj 0) (m1:r.M1 z=Mi D 1) (op:OpSite σ g.κ=0) :
  σ.R*g.t=delta σ*g.nz z:=by
 have ln:r.l≠0:=by intro e; exact ndomN (by rw[←r.hl,e,mul_zero])
 have no:=uD1m g.κ _ _ _ (f.an z hz) bn ln (g.mass.wide z hz r)
 have e:=g.op_eq r w z hz bn σ a b c m1
 rw[op,mul_zero] at e
 have j:=sq_eq_zero_iff.mp ((mul_eq_zero.mp e.symm).resolve_right no)
 have d:=(mul_eq_zero.mp j).resolve_left (mul_ne_zero (mul_ne_zero f.hn bn) g.tn)
 exact (eq_neg_of_add_eq_zero_left d).trans (CharTwo.neg_eq _)
theorem uBFM (z:K) (hz:z∈S) :
  f.a z*part s.V (C (z^q)^4)+f.H*f.b z*(g.nz z)^2=g.t^2*f.c z:=by
 have e:=(s.eq_row z hz).1
 rw[g.dn,g.nz_sq] at e
 exact e
end Square
section
open ucl
section
local notation "E" => FractionRing K[X]
theorem uArt (S:ubh D)
  (κ:K[X]) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (R T:E) (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) :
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
 have nz (f:K[X]) (fn:f≠0):planeMap f≠0 :=
  fun h => fn ((IsFractionRing.injective K[X] E) (by simpa using h))
 have dnδ:δ≠0:=fun h => S.hp ((uhb _).mp h)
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
  rw[← hr]
  simp only[d,r,map_mul]
  field_simp
 have hT:T=planeMap t/planeMap d:=by
  rw[← ht]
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
  (e:a^4+planeMap Ndom*b^4=c^4+planeMap Ndom*d^4) :
  a=c∧b=d:=by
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
theorem split_w (z:K) :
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
  (c:f.c z=D.gj 0) (m1:r.M1 z=Mi D 1) (v:GRecord47 σ) :
  planeMap (r.l*s.wz z) =
    (planeMap (g.t*r.l)*v.R)^4+planeMap Ndom*(planeMap (g.t*r.l)*v.T)^4:=by
 have normal:=v.input.norm
 have pn:=uArt σ g.κ g.mh _ _ normal
 have e:=g.plane_eq r w z hz bn σ a b c m1 pn
 have dn:delta σ≠0:=fun h => σ.hp ((uhb _).mp h)
 have vn:planeValue σ=planeMap (g.nz z)/planeMap g.t:=by
  change planeMap σ.R/planeMap (delta σ)=_
  apply (div_eq_div_iff (plane_ne dn) (plane_ne g.tn)).mpr
  rw[←map_mul,e,mul_comm,map_mul]
 rw[(unF σ).1,vn] at normal
 simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C] at normal
 rw[←a,←b,←c] at normal
 have an:=plane_ne (f.an z hz)
 have tn:=plane_ne g.tn
 have hn:=plane_ne f.hn
 have row:=congrArg planeMap (g.row_actual z hz)
 simp only[map_add,map_mul,map_pow] at row
 rw[←r.hl] at normal
 simp only[map_mul] at normal
 rw[←r.hl,map_mul,map_mul,map_mul]
 field_simp[tn,an] at normal
 apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hn) an)
 linear_combination -planeMap r.l*row+planeMap r.l*normal
end Square
end
namespace Square
section
variable {s} (g:s.Square) (r:f.Rich)
structure Prepared where
 p:Parts (s:=s) r
 κ:ℕ
 rows:∀z∈S,∃D:ubN,∃σ:ubh D,∃v:GRecord47 σ,
   cost D=κ∧f.a z=D.gj 2∧f.H*f.b z=D.gj 1∧f.c z=D.gj 0∧r.l.natDegree=D.n0+D.n1∧f.roots52.natDegree=D.n3 ∧
   planeMap (p.aa z)=planeMap (g.t*r.l)*v.R ∧
   planeMap (p.bb z)=planeMap (g.t*r.l)*v.T
theorem prepared (wide:f.Wide) (h:f.urN) (hq:q=1∨q=2) (hs:2≤ S.card) :
  ∃r:f.Rich,Nonempty (g.Prepared r):=by
 obtain ⟨_,_,r,κ,w⟩:=h
 have bn (z:K) (hz:z∈S):f.b z≠0:=by
  obtain ⟨D,σ,inp,_,_,b,_⟩:=w z hz
  intro x
  exact inp.nonzero (by rw[←b,x,mul_zero])
 obtain ⟨x,hx,y,hy,ne⟩:=Finset.one_lt_card.mp hs
 obtain ⟨p⟩:=g.parts r (g.zero_both r wide hq hx hy (bn x hx) (bn y hy) ne)
 refine ⟨r,⟨⟨p,κ,?_⟩⟩⟩
 intro z hz
 obtain ⟨D,σ,inp,ke,a,b,c,m,ld,n3,_⟩:=w z hz
 obtain ⟨v⟩:=uAzd inp
 have n:=g.normalized r wide z hz (bn z hz) σ a b c m v
 rw[p.split_w,map_add,map_pow,map_mul,map_pow] at n
 exact ⟨D,σ,v,ke,a,b,c,ld,n3,uC8G _ _ _ _ n⟩
namespace Prepared
variable {g r} (l:g.Prepared r)
theorem ln:r.l≠0:=by intro z; exact ndomN (by rw[←r.hl,z,mul_zero])
include l
def cap:=l.κ+r.l.natDegree
theorem limits (z:K) (hz:z∈S) :
  (f.a z).natDegree≤ l.cap∧(f.b z).natDegree≤ l.cap:=by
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
 exact n (by rw[←b,h,map_zero])
theorem bd (i:Fin 2):(l.p.B i).natDegree≤172800:=by
 by_cases n:l.p.B i=0
 ·simp[n]
 have a:=l.p.degree_B g i n
 have b:=g.tt60
 omega
theorem ratio (z:K) {D:ubN} {σ:ubh D} (v:GRecord47 σ)
  (a:planeMap (l.p.aa z)=planeMap (g.t*r.l)*v.R)
  (b:planeMap (l.p.bb z)=planeMap (g.t*r.l)*v.T) :
  l.p.aa z*v.B.den=l.p.bb z*v.A.secondG v.B:=by
 apply IsFractionRing.injective K[X] RatK
 rw[map_mul,map_mul,a,b]
 have er:=v.data.R_eq
 have et:=v.data.T_eq
 change planeMap (g.t*r.l)*v.R*planeMap v.B.den =
   planeMap (g.t*r.l)*v.T*planeMap (v.A.secondG v.B)
 linear_combination planeMap (g.t*r.l)*planeMap v.B.den*er-
  planeMap (g.t*r.l)*planeMap (v.A.secondG v.B)*et
theorem basis (z:K) (hz:z∈S) {D:ubN} {σ:ubh D} (v:GRecord47 σ)
  (a:planeMap (l.p.aa z)=planeMap (g.t*r.l)*v.R)
  (b:planeMap (l.p.bb z)=planeMap (g.t*r.l)*v.T) :
  ∃m:Fin 2→ K[X],(∀i,l.p.A i=v.A.secondG v.B*m i) ∧
   (∀i,l.p.B i=v.B.den*m i)∧(∀i,(m i).natDegree≤172800):=by
 let G:=v.A.secondG v.B
 let e:=v.B.den
 have eq:=l.ratio z v a b
 have eqi (i:Fin 2):l.p.A i*e=l.p.B i*G:=by
  have H:l.p.A i*l.p.bb z=l.p.B i*l.p.aa z:=by
   unfold Parts.aa Parts.bb part
   linear_combination l.p.pair_AB g i 0+C (z^q)*l.p.pair_AB g i 1
  apply mul_right_cancel₀ (l.bbn z hz)
  change l.p.aa z*e=l.p.bb z*G at eq
  linear_combination e*H+l.p.B i*eq
 have dv (i:Fin 2):e∣l.p.B i:=by
  apply (v.A.u8l v.B).symm.dvd_of_dvd_mul_right
  exact ⟨l.p.A i,by rw[←eqi,mul_comm]⟩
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
end Prepared
end
section
variable {s} {g:s.Square} {r:f.Rich} (l:g.Prepared r)
section
def peak49 (f:ubr S q):ℕ:=S.sup fun z => (f.a z).natDegree-(denominator (f.a z)).natDegree
structure Frame where
 G:K[X]
 e:K[X]
 m:Fin 2 → K[X]
 mdeg:∀ i,(m i).natDegree≤172800
 ac:∀ i,l.p.A i=G*m i
 bc:∀ i,l.p.B i=e*m i
 gn:G≠0
 en:e≠0
 gd:G.natDegree=524288+e.natDegree
 yn:G^4+Ndom*e^4≠0
 volume:∃ z∈S,3*(G^4+Ndom*e^4).natDegree+1048576+
  2*(part m (C (z^q))).natDegree≤169077+2*g.t.natDegree ∧
  (12*l.cap+4*peak49 f+6*(G^4+Ndom*e^4).natDegree+4194304+
  8*(part m (C (z^q))).natDegree≤4194303+8*g.t.natDegree+8*f.roots52.natDegree ∨
    8*l.cap+6*peak49 f+6*(part m (C (z^q))).natDegree+8*(G^4+Ndom*e^4).natDegree+1≤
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
theorem mz_ne (z:K) (hz:z∈S):j.mz z≠0:=by
 intro n
 exact l.bbn z hz (by rw[j.bz,n,mul_zero])
theorem mz_deg (z:K):(j.mz z).natDegree≤172800:=by
 simpa only [mz,pow_one] using part_deg j.mdeg (z^q) 1
theorem mw (z:K) :
  r.l*s.wz z=j.ys*(j.mz z)^4:=by
 rw[l.p.split_w,j.az,j.bz,ys,mul_pow,mul_pow];ring
theorem ed (hs:S.Nonempty):j.e.natDegree≤172800:=by
 obtain ⟨z,hz⟩:=hs
 have b:(l.p.bb z).natDegree≤172800:=by
  simpa only [Parts.bb,pow_one] using part_deg l.bd (z^q) 1
 rw[j.bz,natDegree_mul j.en (j.mz_ne z hz)] at b
 omega
theorem ybound:j.ys.natDegree≤162967:=by
 obtain ⟨_,_,cap,_⟩:=j.volume
 have td:=g.tt60
 unfold ys
 omega
theorem rescale (z:K) (hz:z∈S) {D:ubN} {σ:ubh D} (v:GRecord47 σ)
  (a:planeMap (l.p.aa z)=planeMap (g.t*r.l)*v.R)
  (b:planeMap (l.p.bb z)=planeMap (g.t*r.l)*v.T) :
  ∃P:K[X],P≠0∧j.G=v.A.secondG v.B*P∧j.e=v.B.den*P ∧
    planeMap (P*j.mz z)=planeMap (g.t*r.l)*v.data.direction:=by
 have rel:=l.ratio z v a b
 rw[j.az,j.bz,mul_right_comm,mul_right_comm j.e] at rel
 have n:=j.mz_ne z hz
 have eq:=mul_right_cancel₀ n rel
 have dv:v.B.den∣j.e:=by
  apply (v.A.u8l v.B).symm.dvd_of_dvd_mul_right
  exact ⟨j.G,by rw[←eq,mul_comm]⟩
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
private theorem uBk3 {F:Type*} [Field F] [CharP F 2] (a:F[X]) (an:a≠0) :
  (denominator a).natDegree≤ a.natDegree:=by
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
 have gd:G.natDegree=524288+e.natDegree :=
  (v.A.uln v.B v.input.bn v.input.width).2
 have aa:l.p.aa z=G*t:=by unfold Parts.aa t part; rw[ma,ma]; unfold G;ring
 have bb:l.p.bb z=e*t:=by unfold Parts.bb t part; rw[mb,mb]; unfold e;ring
 have tn:t≠0:=by intro h; exact l.bbn z hz (by rw[bb,h,mul_zero])
 have ye:G^4+Ndom*e^4=(C v.A.gamma)^4*alphaY (C v.A.eta) v.B.num e:=by
  have d:Ndom*e^4=(C v.A.gamma)^4*alphaY (C v.A.eta) v.B.num e+G^4:=v.B.locator
  rw[d,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 have cy:=pow_ne_zero 4 (C_ne_zero.mpr v.A.gamma_ne)
 have yn:=(uic (c:=C v.A.eta) v.B.coprime).ne_zero
 have nt:G^4+Ndom*e^4≠0:=by rw[ye];exact mul_ne_zero cy yn
 refine ⟨⟨G,e,m,md,ma,mb,gn,en,gd,nt,z,hz,?_⟩⟩
 have deg:=congrArg spatialDegree a
 have ln:=Prepared.ln (r:=r)
 rw[uc8 (plane_ne (mul_ne_zero g.tn ln)) v.data.R_ne,
   spatialDegree_algebraMap,spatialDegree_algebraMap,aa,natDegree_mul gn tn,
   natDegree_mul g.tn ln,gd,ld] at deg
 rw[ye,natDegree_mul cy yn,natDegree_pow,natDegree_C]
 have v0:=v.volume
 have v1:=v.joint
 have dd:=uBk3 (D.gj 2) D.ucc
 have top:peak49 f=(D.gj 2).natDegree-(denominator (D.gj 2)).natDegree:= by
  exact sup.trans (congrArg (fun a:K[X]=>a.natDegree-(denominator a).natDegree) ae)
 rw[top]
 unfold t at deg
 unfold e at deg
 have eq:l.cap=cost D+(D.n0+D.n1):=by unfold Prepared.cap; rw[ld,ke]
 have hw:=D.hWF_lo
 unfold cost wY at eq
 unfold wY at hw
 clear * - v0 v1 deg dd eq hw n3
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
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
noncomputable def lift47:K[X] →+* EL:=(extend (algebraMap K L)).comp planeMap
theorem uA2z:Function.Injective lift47 :=
 (ext).injective.comp (IsFractionRing.injective K[X] E)
theorem uqI {p:K[X]} (pn:p≠0):lift47 p≠0:=by
 intro t
 exact pn (uA2z (t.trans (map_zero lift47).symm))
theorem uAUe (p:K[X]) (pn:p≠0) :
  spatialDegree (lift47 p)=(p.natDegree:ℤ):=by
 change spatialDegree (ext (planeMap p))=_
 rw[uec _ _ (plane_ne pn),spatialDegree_algebraMap]
theorem uAF5 (x:L) (p:K[X]) :
  ord x (lift47 p)=(rootMultiplicity x (p.map (algebraMap K L)):ℤ):=by
 change ord x (ext (planeMap p))=_
 rw[extend_algebraMap,ord_algebraMap]
theorem u3h.mult {P:EL} {F G:K[X]} (p:u3h F P)
  (fn:F≠0) (gn:G≠0):u3h (F*G) P:=by
 refine ⟨p.1,?_⟩
 intro n
 obtain ⟨A,h⟩:=p.2 n
 refine ⟨A,fun S hs => (h S hs).trans_le (Finset.sum_le_sum ?_)⟩
 intro x _
 unfold u5S
 have a:ord x (lift47 (F*G))=0 → ord x (lift47 F)=0:=by
  rw[map_mul,ord_mul x (uqI fn) (uqI gn),uAF5,uAF5]
  omega
 change (if ord x (lift47 F)=0 then _ else _)≤(if ord x (lift47 (F*G))=0 then _ else _)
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
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
def u5Q (p:K[X]):Finset L₀:=(p.map ι₀).roots.toFinset
theorem uAlS (p:K[X]):(u5Q p).card≤ p.natDegree:=by
 apply (Multiset.toFinset_card_le _).trans
 exact (card_roots' _).trans (natDegree_map ι₀).le
namespace ueG
variable {u:K→ K[X]} {i:ℕ} {T:Finset K}
theorem uDKr (hu:ueG S i u) (sub:T⊆S) (n:∃z∈S,u z≠0) :
  ∃ U⊆T,T.card≤ U.card+i∧∀z∈U,u z≠0:=by
 let V:=T.filter (fun z => u z=0)
 have bd:V.card≤ i:=by
  by_contra! h
  obtain ⟨z,hz,nz⟩:=n
  have vs:V⊆S:=(Finset.filter_subset _ _).trans sub
  apply nz
  rw[hu.interpolate vs h z hz]
  exact Finset.sum_eq_zero fun w hw => by rw[(Finset.mem_filter.mp hw).2,mul_zero]
 refine ⟨T\V,Finset.sdiff_subset,Finset.card_le_card_sdiff_add_card.trans
    (Nat.add_le_add_left bd _),?_⟩
 intro z hz n0
 exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1,n0⟩)
theorem uAlf (hu:ueG S i u) (sub:T⊆S) (ne:T.Nonempty) :
  ∃ U⊆T,T.card≤ U.card+i∧∀z∈U,∀w∈U,(u z).natDegree=(u w).natDegree:=by
 obtain ⟨z,hz,mx⟩:=Finset.exists_max_image T (fun z => (u z).natDegree) ne
 let V:=T.filter (fun w => (u w).natDegree<(u z).natDegree)
 have bd:V.card≤ i:=by
  by_contra! h
  have vs:V⊆S:=(Finset.filter_subset _ _).trans sub
  have k:(u z).natDegree≤(u z).natDegree-1:=by
   conv_lhs => rw[hu.interpolate vs h z (sub hz)]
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
   (Nat.add_le_add_left bd _),fun w hw t ht => (eq w hw).trans (eq t ht).symm⟩
theorem uAWz (hu:ueG S i u) (sub:T⊆S) (ne:T.Nonempty)
  (n:∀z∈T,u z≠0) (p:K[X]) :
  ∃ U⊆T,T.card≤ U.card+p.natDegree*i∧∀z∈U,∀w∈U,∀x∈u5Q p,
   rootMultiplicity x ((u z).map ι₀)=rootMultiplicity x ((u w).map ι₀):=by
 let d (x:L₀) (z:K):=rootMultiplicity x ((u z).map ι₀)
 choose h hmem hmin using fun x:L₀ => Finset.exists_min_image T (d x) ne
 let V (x:L₀):=T.filter fun z => d x (h x)<d x z
 have bd (x:L₀):(V x).card≤ i:=by
  by_contra! m
  have vs:V x⊆S:=(Finset.filter_subset _ _).trans sub
  have k:d x (h x)+1≤ d x (h x):=by
   apply (le_rootMultiplicity_iff (map_ne_zero (n _ (hmem x)))).mpr
   conv_rhs => rw[hu.interpolate vs m _ (sub (hmem x)),Polynomial.map_sum]
   apply Finset.dvd_sum
   intro z hz
   rw[Polynomial.map_mul]
   exact dvd_mul_of_dvd_right ((le_rootMultiplicity_iff
    (map_ne_zero (n _ (Finset.mem_filter.mp hz).1))).mp (Finset.mem_filter.mp hz).2) _
  omega
 let A:=(u5Q p).biUnion V
 have cap:A.card≤ p.natDegree*i:=by
  apply Finset.card_biUnion_le.trans
  have b:=Finset.sum_le_card_nsmul (u5Q p) (fun x=>(V x).card) i (fun x _ => bd x)
  exact b.trans (Nat.mul_le_mul_right _ (uAlS p))
 have eq (w:K) (hw:w∈T\A) (x:L₀) (hx:x∈u5Q p):d x w=d x (h x):=by
  obtain ⟨hw,hn⟩:=Finset.mem_sdiff.mp hw
  exact le_antisymm (le_of_not_gt (fun t => hn (Finset.mem_biUnion.mpr
   ⟨x,hx,Finset.mem_filter.mpr ⟨hw,t⟩⟩))) (hmin x w hw)
 exact ⟨T\A,Finset.sdiff_subset,Finset.card_le_card_sdiff_add_card.trans
  (Nat.add_le_add_left cap _),fun z hz w hw x hx => (eq z hz x hx).trans (eq w hw x hx).symm⟩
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
local notation "L₀" => AlgebraicClosure K
local notation "EL" => FractionRing L₀[X]
variable {s} {g:s.Square} {r:f.Rich} {l:g.Prepared r} (j:Frame l)
def num (z:K):=qnum47 (f.a z) (f.H*f.b z) j.G j.e f.H g.t (j.mz z)
def den (z:K):=qden47 (f.a z) (f.H*f.b z) j.G j.e g.t
def pi (z:K):EL:=ucl.lift47 (j.num z)/ucl.lift47 (j.den z)
theorem weight (z:K) (hz:z∈S) :
  j.den z≠0∧u3h j.G (j.pi z)∧∃v:RatK,planeMap (j.num z)=v^4*planeMap (j.den z):=by
 obtain ⟨D,σ,v,_,ha,hb,_,_,_,a,b⟩:=l.rows z hz
 obtain ⟨P,pn,g0,e0,pm⟩:=j.rescale z hz v a b
 have wh:=uDA0 v.data v.input pn g0 e0 r.hl g.tn pm
 rw[←ha,←hb] at wh
 have dn:j.den z≠0:=wh.1
 have pe:j.pi z=(rho v.data)^4 :=
  (div_eq_iff (uqI dn)).mpr wh.2
 refine ⟨dn,?_,?_⟩
 ·rw[pe,g0]
  exact (uCHr v.data v.input v.variation).mult v.data.secondG_ne pn
 ·have eq:=wh.2
  rw[uBEx,←map_pow,←map_mul] at eq
  exact ⟨_,(extend (algebraMap K L₀)).injective eq⟩
theorem num_ne (z:K) (hz:z∈S):j.num z≠0:=by
 intro t
 exact (j.weight z hz).2.1.1 (by rw[pi,t,map_zero,zero_div])
theorem den_ne (z:K) (hz:z∈S):j.den z≠0:=(j.weight z hz).1
theorem param (h:f.urN) (hq:q=1∨q=2) :
  ueG S 344 j.num∧ueG S 344 j.den:=by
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
end
