import ProximityPrize.SubmissionBinaryLower.FourthAb47
import ProximityPrize.SubmissionBinaryLower.RootBudget67
set_option Elab.async false

set_option linter.all false
section UnitGroupOfFourthGHard47
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
namespace Param47
variable {u v:K→ K[X]} {i j:ℕ}
theorem mono (hu:Param47 S i u) (k:i≤ j):Param47 S j u:=by
 intro n
 obtain ⟨p,h,e⟩:=hu n
 exact ⟨p,h.trans k,e⟩
theorem congr (hu:Param47 S i u) (k: ∀z∈S,u z=v z):Param47 S i v:=by
 intro n
 obtain ⟨p,h,e⟩:=hu n
 exact ⟨p,h,fun z hz=> by rw[←k z hz,e z hz]⟩
theorem const (a:K[X]):Param47 S 0 (fun _=> a):=by
 intro n
 exact ⟨C (a.coeff n),by simp,fun _ _=> (eval_C).symm⟩
theorem scalar (m:ℕ):Param47 S m (fun z=> C (z^m)):=by
 intro n
 by_cases e:n=0
 ·exact ⟨X^m,by simp,fun z _=> by rw[coeff_C];simp[e]⟩
 exact ⟨0,by simp,fun z _=> by rw[coeff_C];simp[e]⟩
theorem add (hu:Param47 S i u) (hv:Param47 S j v):
  Param47 S (max i j) (fun z=> u z+v z):=by
 intro n
 obtain ⟨p,h,e⟩:=hu n
 obtain ⟨r,h',e'⟩:=hv n
 refine ⟨p+r,(natDegree_add_le _ _).trans (max_le_max h h'),?_⟩
 intro z hz
 simp only[coeff_add,eval_add,e z hz,e' z hz]
theorem mul (hu:Param47 S i u) (hv:Param47 S j v):
  Param47 S (i+j) (fun z=> u z*v z):=by
 intro n
 choose p h e using hu
 choose r h' e' using hv
 refine ⟨∑ a∈_root_.Finset.HasAntidiagonal.antidiagonal n,p a.1*r a.2,?_,?_⟩
 ·apply natDegree_sum_le_of_forall_le
  exact fun a _=> natDegree_mul_le.trans (Nat.add_le_add (h _) (h' _))
 ·intro z hz
  simp only[coeff_mul,eval_finsetSum,eval_mul,e _ z hz,e' _ z hz]
theorem deriv (hu:Param47 S i u):Param47 S i (fun z=> (u z).derivative):=by
 intro n
 obtain ⟨p,h,e⟩:=hu (n+1)
 refine ⟨p*C ((n+1:ℕ):K),natDegree_mul_le.trans (by simpa using h),?_⟩
 intro z hz
 simp[coeff_derivative,e z hz,mul_comm]
theorem pow (hu:Param47 S i u) (m:ℕ):Param47 S (m*i) (fun z=> (u z)^m):=by
 induction m with
 | zero=> simpa only [zero_mul,pow_zero] using (const (S:=S) 1)
 | succ m ih=> simpa only [Nat.succ_mul,pow_succ] using ih.mul hu
theorem interpolate (hu:Param47 S i u) {T:Finset K} (sub:T⊆S) (many:i< T.card)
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
end Param47
end Span47
end
end Family47
end
section
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
section
open Span47
-- Keep the support size on both sides of the root degree comparison.
private theorem root_degree {a b c H n t p:K[X]}
  (an:a≠0) (ad:a.natDegree+2*t.natDegree+1732976≤H.natDegree)
  (bd:b.natDegree≤364176) (cd:c.natDegree≤2461324+H.natDegree) (hd:H.natDegree≤2097152)
  (pd:p.natDegree≤1048575) (e:a*n^4+H*b*n^2+c*t^2=0):
  (a*(t*p+n)).natDegree+620092<H.natDegree:=by
 have cap:a.natDegree+n.natDegree+620092<H.natDegree:=by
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
theorem no_root47 {a b c H J p:K[X]} (an:a≠0)
  (ad:a.natDegree+1732976≤H.natDegree) (bd:b.natDegree≤364176) (cd:c.natDegree≤2461324+H.natDegree)
  (hd:H.natDegree≤2097152) (hs:Squarefree H) (pd:p.natDegree≤1048575)
  (jd:H.natDegree≤J.natDegree+620092) (jh:J∣H)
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
 have dA:A.natDegree+2*t.natDegree+1732976≤H.natDegree:=by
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
 have cap:=root_degree A0 dA bd cd hd pd eA
 omega
end
section
-- The residual row has contact five at every site of multiplicity
-- at least three. Restoring the received value costs one order in Y,
-- hence four in its fourth power and two in its square.
theorem contactFive67 (D:KerD45Data) (i:I) (hi:3≤D.k i) (Yp:K[X])
 (ey:Yp.eval (BinaryIRSProfile.domain i)=D.y i):
 (X-C (BinaryIRSProfile.domain i))^5∣D.gj 0+D.gj 2*Yp^4+D.gj 1*Yp^2:=by
 let π:=X-C (BinaryIRSProfile.domain i)
 let y:=D.y i
 have ep:π∣Yp+C y:=dvd_iff_isRoot.mpr (by rw[IsRoot,eval_add,eval_C,ey];exact CharTwo.add_self_eq_zero _)
 have a:π^1∣D.gj 2:=(pow_dvd_pow _ (by omega:1≤2*D.k i-5)).trans (D.pow_dvd_g2_of_k i)
 have b:π^3∣D.gj 1:=(pow_dvd_pow _ (by omega:3≤2*D.k i-3)).trans
   (B6407HighThreeProfile.native_middle_contact (D:=D) i)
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

theorem contactJoin67 (A B:Finset I) (h:loc B∣loc A) {P:K[X]}
 (a:loc A^3∣P) (b:loc B^5∣P):loc A^3*loc B^2∣P:=by
 obtain ⟨Q,e⟩:=h
 have rel:IsRelPrime (loc B) Q:=IsRelPrime.of_squarefree_mul (by rw[←e];exact loc_squarefree47 _)
 have q:Q^3∣P:=(pow_dvd_pow_of_dvd (show Q∣loc A from ⟨loc B,by rw[e,mul_comm]⟩) 3).trans a
 rw[e,show (loc B*Q)^3*loc B^2=loc B^5*Q^3 by ring]
 exact rel.pow.mul_dvd b q

theorem jet_pack47 (D:KerD45Data) (A:Finset I) (Yp:K[X])
  (high:A=nativeHighSites D) (fit: ∀i∈A,Yp.eval (BinaryIRSProfile.domain i)=D.y i):
  loc A∣D.gj 1 ∧
  loc A^3∣D.gj 0+D.gj 2*Yp^4+D.gj 1*Yp^2 ∧
  loc A^2∣Mi D 1+(D.gj 1*Yp).derivative ∧
  loc A^4∣Mi D 0+Mi D 1*Yp^2+Mi D 2*Yp^4+
    ((D.gj 2*Yp^4+D.gj 1*Yp^2+D.gj 0)*Yp).derivative:=by
 have h (i:I) (hi:i∈A):2≤ D.k i:=(Finset.mem_filter.mp (high ▸ hi:i∈nativeHighSites D)).2
 have jet (i:I) (hi:i∈A):=jet_at47 D i (h i hi) Yp (fit i hi)
 refine ⟨?_,loc_dvd_pow _ _ (fun i hi=> (jet i hi).1),
  loc_dvd_pow _ _ (fun i hi=> (jet i hi).2.1),loc_dvd_pow _ _ (fun i hi=> (jet i hi).2.2)⟩
 rw[←pow_one (loc A)]
 apply loc_dvd_pow
 intro i hi
 rw[pow_one]
 exact dvd_iff_isRoot.mpr (native_middle_root_of_high_site i (h i hi))
theorem jet_agree47 (D:KerD45Data) (A:Finset I) (Yp:K[X])
  (high:A=nativeHighSites D) (fit: ∀i∈A,Yp.eval (BinaryIRSProfile.domain i)=D.y i):
  let J:=loc (A∩D.Az)
  (loc A).natDegree≤J.natDegree+620092∧J∣loc A∧J∣D.P+Yp∧J^3∣D.f1.eval D.P:=by
 intro J
 have sites (i:I) (hi:i∈A∩D.Az):i∈nativeHighSites D:=
  high ▸ (Finset.mem_inter.mp hi).1
 refine ⟨?_,?_,?_,?_⟩
 ·have u:=Finset.card_union_add_card_inter A D.Az
  have m:(A∪D.Az).card≤2097152:=
   (Finset.card_le_univ _).trans (by rw[BinaryLargeGap.index_card];decide)
  have k:1477060≤ D.Az.card:=le_trans (by decide) D.hAz_card
  unfold J;rw[loc_deg,loc_deg];omega
 ·rw[←pow_one J]
  apply loc_dvd_pow
  intro i hi
  rw[pow_one]
  exact loc_factor i A (Finset.mem_inter.mp hi).1
 ·rw[←pow_one J]
  apply loc_dvd_pow
  intro i hi
  obtain ⟨ha,hb⟩:=Finset.mem_inter.mp hi
  rw[pow_one,dvd_iff_isRoot,IsRoot,eval_add,fit i ha,D.hagree i hb,CharTwo.add_self_eq_zero]
 ·apply loc_dvd_pow
  intro i hi
  have h:2≤ D.k i:=(Finset.mem_filter.mp (sites i hi)).2
  exact (pow_dvd_pow _ (by omega:3≤2*D.k i-1)).trans
    (D.pow_dvd_f1_eval_P i (Finset.mem_inter.mp hi).2)
theorem jet_degrees47 (D:KerD45Data) (A:Finset I) (b:K[X]) (hb:D.gj 1=loc A*b)
  (high:A=nativeHighSites D) (cap:cost D+(D.n0+D.n1)≤364176):
  (D.gj 2).natDegree≤364176∧b.natDegree≤364176∧(D.gj 0).natDegree≤4558476 ∧
  (Mi D 0).natDegree≤5607050∧(Mi D 1).natDegree≤3509900∧(Mi D 2).natDegree≤1412750:=by
 obtain ⟨a,d,c⟩:=degABC D
 have h:b.natDegree≤364176:=by
  by_cases bn:b=0
  ·simp[bn]
  have s:=D.n_sum_eq_N
  rw[hb,natDegree_mul (loc_nonzero _) bn,loc_deg,high,nativeHighSites_card] at d
  norm_num[wY,N] at s d
  omega
 have d0:=D.two_mul_natDegree_Pj_le 0
 have d1:=D.two_mul_natDegree_Pj_le 1
 have d2:=D.two_mul_natDegree_Pj_le 2
 unfold cost at *
 norm_num[Mi,natDegree_comp_X_sq,wY] at a c cap d0 d1 d2 ⊢
 omega
end
section
private theorem root_guard52 (D:KerD45Data) (A B:Finset I) (b:K[X])
  (hb:D.gj 1=loc A*b) (high:A=nativeHighSites D)
  (bt:B=Finset.univ.filter (fun j:I=>3≤D.k j))
  (cap:cost D+(D.n0+D.n1)≤(min 323079 (315050+21*D.n3/100))+D.n3):
  loc B∣D.gj 2∧loc B^2∣b ∧
  (D.gj 2).natDegree≤(min 323079 (315050+21*(loc B).natDegree/100))+(loc B).natDegree∧b.natDegree≤(min 323079 (315050+21*(loc B).natDegree/100))+(loc B).natDegree:=by
 have cnt:(loc B).natDegree=D.n3:=by
  rw[bt]
  unfold KerD45Data.n3
  exact loc_deg (Finset.univ.filter (fun j:I=>3≤D.k j))
 have c (i:I) (h:i∈B):3≤D.k i:=by rw[bt] at h;exact (Finset.mem_filter.mp h).2
 refine ⟨?_,?_,?_,?_⟩
 ·rw[←pow_one (loc B)]
  apply loc_dvd_pow
  intro j hj
  have:=c j hj
  exact (pow_dvd_pow _ (by omega:1≤2*D.k j-5)).trans (D.pow_dvd_g2_of_k j)
 ·have e:loc B^3∣loc A*b:=by
   rw[←hb]
   apply loc_dvd_pow
   intro j hj
   have:=c j hj
   exact (pow_dvd_pow _ (by omega:3≤2*D.k j-3)).trans
    (B6407HighThreeProfile.native_middle_contact (D:=D) j)
  obtain ⟨p,hp⟩:=e
  have d:loc A∣loc B*p:=by
   apply ((loc_squarefree47 A).dvd_pow_iff_dvd (by decide:3≠0)).mp
   rw[mul_pow]
   exact ⟨b*p^2,by rw[←mul_assoc,hp];ring⟩
  obtain ⟨r,hr⟩:=d
  exact ⟨r,mul_left_cancel₀ (loc_nonzero A) (by rw[hp,show loc B^3*p=loc B^2*(loc B*p) by ring,hr];ring)⟩
 ·have:= (degABC D).1
  omega
 ·by_cases bn:b=0
  ·simp[bn]
  have d:=(degABC D).2.1
  have s:=D.n_sum_eq_N
  rw[hb,natDegree_mul (loc_nonzero _) bn,loc_deg,high,nativeHighSites_card] at d
  norm_num[wY,N] at s d
  omega
theorem makeG47 (S:Finset K) (q:ℕ) (D:K→ KerD45Data) (A:Finset I)
  (Y0 Y1:K[X]) (hd:2001666≤ A.card)
  (high: ∀z∈S,A=nativeHighSites (D z))
  (fit: ∀z∈S,∀i∈A,(Y0+C (z^q)*Y1).eval (BinaryIRSProfile.domain i)=(D z).y i)
  (cap: ∀z∈S,cost (D z)+((D z).n0+(D z).n1)≤364176)
  (B:Finset I) (bt:∀z∈S,B=Finset.univ.filter (fun j:I=>3≤(D z).k j))
  (sh:∀z∈S,cost (D z)+((D z).n0+(D z).n1)≤(min 323079 (315050+21*(D z).n3/100))+(D z).n3)
  (cut:∀z∈S,0≤(D z).n0+(D z).n1→cost (D z)+((D z).n0+(D z).n1)≤((3230790-3*((D z).n0+(D z).n1))/10)+(D z).n3)
  (rel72:∀x∈S,99500+(denominator ((D x).gj 2)).natDegree <
    cost (D x)+((D x).n0+(D x).n1) → ∀z∈S,cost (D z)+((D z).n0+(D z).n1)≤339629):
  ∃ f:Family47 S q,∃ r:f.Rich,f.H=loc A∧f.roots52=loc B ∧
   (∀z∈S,r.M0 z=Mi (D z) 0∧r.M1 z=Mi (D z) 1∧r.M2 z=Mi (D z) 2∧r.P z=(D z).P) ∧
   ∀z∈S,f.a z=(D z).gj 2∧f.H*f.b z=(D z).gj 1∧f.c z=(D z).gj 0:=by
 classical
 let b:=fun z=> (D z).gj 1/loc A
 let Yz:=fun z=> Y0+C (z^q)*Y1
 let J:=fun z=> loc (A∩(D z).Az)
 have pack (z:K) (hz:z∈S):=jet_pack47 (D z) A (Yz z) (high z hz) (fit z hz)
 have agree (z:K) (hz:z∈S):=jet_agree47 (D z) A (Yz z) (high z hz) (fit z hz)
 have hb (z:K) (hz:z∈S):(D z).gj 1=loc A*b z:=
  (EuclideanDomain.mul_div_cancel' (loc_nonzero _) (pack z hz).1).symm
 have deg (z:K) (hz:z∈S):=jet_degrees47 (D z) A (b z) (hb z hz) (high z hz) (cap z hz)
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
  exact (D z).f1_eval_P_ne_zero
 have joint (z:K) (hz:z∈S):((D z).gj 0).natDegree≤2461324+(loc A).natDegree:=by
  have:=cap z hz
  have c:=(degABC (D z)).2.2
  have g:=(D z).n_sum_eq_N
  unfold wY at c
  unfold N at g
  rw[loc_deg,high _ hz,nativeHighSites_card]
  omega
 have support (z:K) (hz:z∈S):((D z).gj 2).natDegree+1732976≤(loc A).natDegree:=by
  have bound:=cap z hz
  have a:=(degABC (D z)).1
  have g:=(D z).n_sum_eq_N
  unfold N at g
  rw[loc_deg,high _ hz,nativeHighSites_card]
  omega
 have support53 (z:K) (hz:z∈S):
   ((D z).gj 2).natDegree+2097152≤(min 323079 (315050+21*(loc B).natDegree/100))+(loc B).natDegree+(loc A).natDegree:=by
  have h:=(degABC (D z)).1
  have m:=sh z hz
  have g:=(D z).n_sum_eq_N
  unfold N at g
  have cnt:(loc B).natDegree=(D z).n3:=by
   rw[bt _ hz]
   unfold KerD45Data.n3
   exact loc_deg (Finset.univ.filter (fun j:I=>3≤(D z).k j))
  rw[cnt,loc_deg,high _ hz,nativeHighSites_card]
  omega
 have cf60 (z:K) (hz:z∈S):
   ((D z).gj 0).natDegree≤2097148+(min 323079 (315050+21*(loc B).natDegree/100))+(loc B).natDegree+(loc A).natDegree:=by
  have h:=(degABC (D z)).2.2
  unfold wY at h
  have m:=sh z hz
  have g:=(D z).n_sum_eq_N
  unfold N at g
  have cnt:(loc B).natDegree=(D z).n3:=by
   rw[bt _ hz]
   unfold KerD45Data.n3
   exact loc_deg (Finset.univ.filter (fun j:I=>3≤(D z).k j))
  rw[cnt,loc_deg,high _ hz,nativeHighSites_card]
  omega
 have tight70 (z:K) (hz:z∈S) (hi:0≤2097152-(loc A).natDegree):
   ((D z).gj 2).natDegree+2097152≤((3230790-3*(2097152-(loc A).natDegree))/10)+(loc B).natDegree+(loc A).natDegree ∧
   ((D z).gj 0).natDegree≤2097148+((3230790-3*(2097152-(loc A).natDegree))/10)+(loc B).natDegree+(loc A).natDegree:=by
  have cnt:(loc B).natDegree=(D z).n3:=by
   rw[bt _ hz]
   unfold KerD45Data.n3
   exact loc_deg (Finset.univ.filter (fun j:I=>3≤(D z).k j))
  have hd:=(D z).n_sum_eq_N
  unfold N at hd
  rw[cnt,loc_deg,high _ hz,nativeHighSites_card]
  rw[loc_deg,high _ hz,nativeHighSites_card] at hi
  have b:=cut z hz (by omega)
  have d:=degABC (D z)
  unfold wY at d
  omega
 have rootHigh (z:K) (hz:z∈S):loc B∣loc A:=by
  rw[←pow_one (loc B)]
  apply loc_dvd_pow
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
  apply contactJoin67 A B (rootHigh z hz) (pack z hz).2.1
  apply loc_dvd_pow
  intro j hj
  rw[bt z hz] at hj
  have k:3≤(D z).k j:=(Finset.mem_filter.mp hj).2
  apply contactFive67 _ _ k
  apply fit z hz
  rw[high z hz]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
 let f:Family47 S q:=
  ⟨fun z=> (D z).gj 2,b,fun z=> (D z).gj 0,loc A,Y0,Y1,loc_nonzero _,
   by rw[loc_deg];exact hd,ub,loc_squarefree47 _,fun z _=> (D z).g2_ne_zero,
   fun z hz=> (deg z hz).1,fun z hz=> (deg z hz).2.1,fun z hz=> (deg z hz).2.2.1,
   joint,fun z hz=> by rw[←hb z hz];exact (pack z hz).2.1,
   support,fun z hz=> no_root47 (D z).g2_ne_zero (support z hz) (deg z hz).2.1 (joint z hz)
    ub (loc_squarefree47 _) (D z).hPdeg (agree z hz).1 (agree z hz).2.1
    (fp z hz) (fn z hz),loc B,
   fun z hz=>root_guard52 (D z) A B (b z) (hb z hz) (high z hz) (bt z hz) (sh z hz),support53,cf60,rootHigh,full67,tight70⟩
 have strong (z:K) (hz:z∈S):f.H.natDegree≤(J z).natDegree+620092:=(agree z hz).1
 have md54 (z:K) (hz:z∈S):
   (Mi (D z) 0).natDegree+(2097152-f.H.natDegree)≤5607050 ∧
   (Mi (D z) 1).natDegree+(2097152-f.H.natDegree)≤3509900 ∧
   (Mi (D z) 2).natDegree+(2097152-f.H.natDegree)≤1412750:=by
  have hh:f.H.natDegree+(D z).n0+(D z).n1=2097152:=by
   change (loc A).natDegree+_+_=_
   rw[loc_deg,high z hz,nativeHighSites_card]
   have :=(D z).n_sum_eq_N
   unfold N at *
   omega
  have cc:=cap z hz
  have d0:=(D z).two_mul_natDegree_Pj_le 0
  have d1:=(D z).two_mul_natDegree_Pj_le 1
  have d2:=(D z).two_mul_natDegree_Pj_le 2
  unfold cost at cc
  norm_num[Mi,natDegree_comp_X_sq,wY] at d0 d1 d2 cc ⊢
  omega
 have strongCore72 (x:K) (hx:x∈S) (big:99500+(denominator (f.a x)).natDegree <
   (f.a x).natDegree+(2097152-f.H.natDegree)) (z:K) (hz:z∈S):
   (Mi (D z) 0).natDegree+(2097152-f.H.natDegree)≤5583311 ∧
   (Mi (D z) 1).natDegree+(2097152-f.H.natDegree)≤3486161 ∧
   (Mi (D z) 2).natDegree+(2097152-f.H.natDegree)≤1389011:=by
  have hh:f.H.natDegree+(D z).n0+(D z).n1=2097152:=by
   change (loc A).natDegree+_+_=_
   rw[loc_deg,high z hz,nativeHighSites_card]
   have :=(D z).n_sum_eq_N
   unfold N at *
   omega
  have hhx:f.H.natDegree+(D x).n0+(D x).n1=2097152:=by
   change (loc A).natDegree+_+_=_
   rw[loc_deg,high x hx,nativeHighSites_card]
   have :=(D x).n_sum_eq_N
   unfold N at *
   omega
  have cc:=rel72 x hx (by
   change 99500+(denominator ((D x).gj 2)).natDegree < ((D x).gj 2).natDegree+(2097152-f.H.natDegree) at big
   have da:=(degABC (D x)).1
   clear * - big hhx da
   omega) z hz
  have d0:=(D z).two_mul_natDegree_Pj_le 0
  have d1:=(D z).two_mul_natDegree_Pj_le 1
  have d2:=(D z).two_mul_natDegree_Pj_le 2
  unfold cost at cc
  norm_num[Mi,natDegree_comp_X_sq,wY] at d0 d1 d2 cc ⊢
  omega
 let r:f.Rich:=
  ⟨loc (Finset.univ \ A),?_,?_,fun z=> (D z).P,J,
  fun z _=> (D z).hPdeg,strong,
  fun z hz=> (agree z hz).2.1,fun z hz=> (agree z hz).2.2.1,fp,fn,
  fun z=> Mi (D z) 0,fun z=> Mi (D z) 1,fun z=> Mi (D z) 2,
  fun z hz=> (deg z hz).2.2.2.1,fun z hz=> (deg z hz).2.2.2.2.1,
  fun z hz=> (deg z hz).2.2.2.2.2,
  fun z _=> derivative_comp_square _,fun z _=> derivative_comp_square _,
  fun z _=> derivative_comp_square _,?_,?_,md54,strongCore72⟩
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
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6401ListAndMCA (evalZBiPoly)
def GHard47:Prop:=
 Span47.Param47 S 84 f.a∧Span47.Param47 S 84 (fun z=> f.H*f.b z) ∧
 ∃ r:f.Rich,∃κ:ℕ,∀z∈S,∃D:KerD45Data,∃s:KerD45Syzygy D,
  GInput47 s∧cost D=κ∧f.a z=D.gj 2∧f.H*f.b z=D.gj 1∧f.c z=D.gj 0 ∧
   r.M1 z=Mi D 1∧r.l.natDegree=D.n0+D.n1∧f.roots52.natDegree=D.n3 ∧
   r.M0 z=Mi D 0∧r.M2 z=Mi D 2∧r.P z=D.P
theorem GHard47.restrict {f:Family47 S q} (h:f.GHard47) {U:Finset K} (sub:U⊆S):
  (f.restrict sub).GHard47:=by
 obtain ⟨pa,pb,r,κ,h⟩:=h
 refine ⟨?_,?_,r.restrict sub,κ,fun z hz=> h z (sub hz)⟩
 ·intro n
  obtain ⟨p,d,e⟩:=pa n
  exact ⟨p,d,fun z hz=> e z (sub hz)⟩
 ·intro n
  obtain ⟨p,d,e⟩:=pb n
  exact ⟨p,d,fun z hz=> e z (sub hz)⟩
private theorem leadingG47 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (n:NativeAt f z P Az):
  n.D.gj 2=((f.F.coeff 1).coeff 4).map (evalRingHom z):=by
 have even:n.D.f1.coeff 4=n.D.gj 2:=by simpa only [Fin.val_two] using n.D.f1_coeff_even 2
 have eq:n.D.f1=(evalZContact f.F z).coeff 1:=by
  rw[←n.contact]
  unfold B6407Table4Common.KerD45Data.f1
  rfl
 rw[←even,eq]
 simp only[evalZContact,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
private theorem middleG47 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (n:NativeAt f z P Az):
  n.D.gj 1=((f.F.coeff 1).coeff 2).map (evalRingHom z):=by
 have even:n.D.f1.coeff 2=n.D.gj 1:=by simpa only [Fin.val_one] using n.D.f1_coeff_even 1
 have eq:n.D.f1=(evalZContact f.F z).coeff 1:=by
  rw[←n.contact]
  unfold B6407Table4Common.KerD45Data.f1
  rfl
 rw[←even,eq]
 simp only[evalZContact,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
theorem nativeHardG47 {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
  (hq:q=1∨q=2) (height:mixed q g.F≤42*q) (hs:S.Nonempty)
  (route:KerD45Data→Prop)
  (native: ∀z∈S,∃ d:NativeAt g z (P z) (Az z),∃ s:KerD45Syzygy d.D,
   GInput47 s∧route d.D):
  ∃ f:Family47 S q,f.Hard∧f.Wider∧f.GHard47∧∃ r:f.Rich,∀z∈S,∃d:NativeAt g z (P z) (Az z),
   route d.D∧f.a z=d.D.gj 2∧f.H*f.b z=d.D.gj 1∧f.c z=d.D.gj 0 ∧
   r.M0 z=Mi d.D 0∧r.M1 z=Mi d.D 1∧r.M2 z=Mi d.D 2∧r.P z=d.D.P ∧
   f.H=loc (nativeHighSites d.D):=by
 classical
 obtain ⟨z,hz⟩:=hs
 choose w s giv keep using native
 have cap (x:K) (h:x∈S):
   cost (w x h).D+((w x h).D.n0+(w x h).D.n1)≤364176:=by
  have e:=(giv x h).bound
  have d:=e.1
  have n:=e.2.1
  unfold cost wY
  omega
 have stronger (x:K) (h:x∈S):
   100*cost (w x h).D+200*((w x h).D.n0+(w x h).D.n1)≤38162200 ∧
    (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)≤1094522+(denominator ((w x h).D.gj 2)).natDegree ∧
     (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)≤1048577+(denominator ((w x h).D.gj 2)).natDegree ∨
       16*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)≤3361799+7*(denominator ((w x h).D.gj 2)).natDegree)) ∧
    1000*cost (w x h).D+1278*(2*(w x h).D.n0+(w x h).D.n1)≤315050000+1210*(w x h).D.n3∧
    cost (w x h).D+((w x h).D.n0+(w x h).D.n1)≤106850+(denominator ((w x h).D.gj 2)).natDegree ∧
    8*cost (w x h).D+10*((w x h).D.n0+(w x h).D.n1)≤2097154+2*(denominator ((w x h).D.gj 2)).natDegree+4*(w x h).D.n3:=by
  have bound:=(giv x h).weighted52
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,sg,_⟩:=giv x h
  have sh:=sg.short41b
  simp only[AlphaTerminalLog6430.terminalCoordinates] at sh
  have short:1000*(((w x h).D.W_F:ℤ)-5242874)+1278*(2*((w x h).D.n0:ℤ)+(w x h).D.n1)≤315050000+1210*((w x h).D.n3:ℤ):=by
   exact_mod_cast sh
  have lo:=(w x h).D.hWF_lo
  have d:=Twin.deggcd47 _ (w x h).D.g2_ne_zero
  have a:=(degABC (w x h).D).1
  unfold cost at a ⊢
  norm_num[wY] at lo a ⊢
  omega
 have small (x:K) (h:x∈S):(w x h).D.n0+(w x h).D.n1≤95486:=by have:=(giv x h).bound.2.1;omega
 have big:=fun x h=> (giv x h).bound.2.2.2
 have mid:=fun x h=> (giv x h).nonzero
 let d:=w z hz
 let D:=fun x=> if h:x∈S then (w x h).D else d.D
 have ed (x:K) (h:x∈S):D x=(w x h).D:=dite_eq_left h
 have same (x:K) (h:x∈S):(D x).k=d.D.k:=by rw[ed _ h,(w x h).orders,d.orders]
 let A:=nativeHighSites d.D
 have hd:2001666≤ A.card:=by
  have m:d.D.n0+d.D.n1≤95486:=small z hz
  have:=d.D.n_sum_eq_N
  unfold A
  rw[nativeHighSites_card]
  unfold N at *
  omega
 have high (x:K) (h:x∈S):A=nativeHighSites (D x):=by
  unfold A nativeHighSites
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
 have bd (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)≤364176:=by
  rw[ed _ h];exact cap x h
 let B:=Finset.univ.filter (fun j:I=>3≤d.D.k j)
 have bt (x:K) (h:x∈S):B=Finset.univ.filter (fun j:I=>3≤(D x).k j):=by rw[same x h]
 have sh (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)≤(min 323079 (315050+21*(D x).n3/100))+(D x).n3:=by
  rw[ed x h]
  have bnd:=(giv x h).bound
  have v:=bnd.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,short,_,_,_,guard,_⟩:=giv x h
  have le:=guard.short41b
  simp only[AlphaTerminalLog6430.terminalCoordinates] at le
  have pr:1000*(((w x h).D.W_F:ℤ)-5242874)+1278*(2*((w x h).D.n0:ℤ)+(w x h).D.n1)≤315050000+1210*((w x h).D.n3:ℤ):=by exact_mod_cast le
  unfold cost wY
  clear * - pr v bnd short
  omega
 have cut (x:K) (h:x∈S):0≤(D x).n0+(D x).n1→cost (D x)+((D x).n0+(D x).n1)≤((3230790-3*((D x).n0+(D x).n1))/10)+(D x).n3:=by
  rw[ed x h]
  have bnd:=(giv x h).bound
  have v:=bnd.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,short,_⟩:=giv x h
  unfold cost wY
  intro _
  clear * - short v bnd
  omega
 have rel72:∀x∈S,99500+(denominator ((D x).gj 2)).natDegree <
    cost (D x)+((D x).n0+(D x).n1) → ∀z∈S,cost (D z)+((D z).n0+(D z).n1)≤339629:=by
  intro x hx big72 y hy
  rw[ed y hy]
  have b72:=(giv y hy).bound
  unfold cost wY
  clear * - b72
  omega
 obtain ⟨f,r,hA,hB,Mc,rp⟩:=makeG47 S q D A Y0 Y1 hd high fit bd B bt sh cut rel72
 have wide:f.Wider:=by
  intro x h
  rw[(rp x h).1,ed _ h]
  have:=big x h
  omega
 have pa:Span47.Param47 S 84 f.a:=by
  intro k
  refine ⟨((g.F.coeff 1).coeff 4).coeff k,?_,?_⟩
  ·by_cases zero:((g.F.coeff 1).coeff 4).coeff k=0
   ·rw[zero,natDegree_zero];omega
   have u:=(mixed_le_iff q (42*q) g.F).mp height 1 4 k zero
   omega
  ·intro x h
   rw[(rp x h).1,ed _ h,leadingG47 (w x h),Polynomial.coeff_map]
   rfl
 have pb:Span47.Param47 S 84 (fun z=> f.H*f.b z):=by
  intro k
  refine ⟨((g.F.coeff 1).coeff 2).coeff k,?_,?_⟩
  ·by_cases zero:((g.F.coeff 1).coeff 2).coeff k=0
   ·rw[zero,natDegree_zero];omega
   have u:=(mixed_le_iff q (42*q) g.F).mp height 1 2 k zero
   omega
  ·intro x h
   dsimp only
   rw[(rp x h).2.1,ed _ h,middleG47 (w x h),Polynomial.coeff_map]
   rfl
 refine ⟨f,⟨fun x h=> le_trans (by decide:190469≤190469) (wide x h),?_,r,?_⟩,wide,⟨pa,pb,r,cost d.D,?_⟩,r,?_⟩
 ·intro T sub many B all x h
  rw[pa.interpolate sub (by omega) x h]
  exact Finset.dvd_sum fun y hy=> dvd_mul_of_dvd_right (all y hy) _
 ·intro x h
  have a:=rp x h
  have b:=Mc x h
  have l:=high x h
  rw[ed _ h] at a b l
  refine ⟨?_,(w x h).D,s x h,a.1,a.2.1,a.2.2,by rw[hA,l],⟨cap x h,stronger x h⟩,small x h,b.1,b.2.1,b.2.2.1,
   B6407GateOrdinary.forced_a3 (w x h) (fun i=>BinaryOrderCap.order_le_three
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
   rw[natDegree_mul f.hn ln,locator_degree,hA,loc_deg,l,nativeHighSites_card] at e
   have s:=(w x h).D.n_sum_eq_N
   unfold N at s
   omega
  rw[hB,bt x h,ed x h]
  unfold KerD45Data.n3
  exact loc_deg (Finset.univ.filter (fun j:I=>3≤(w x h).D.k j))
 ·intro x h
  have a:=rp x h
  have b:=Mc x h
  have l:=high x h
  rw[ed _ h] at a b l
  exact ⟨w x h,keep x h,a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2.1,b.2.2.2,by rw[hA,l]⟩
end
section
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6401ListAndMCA (evalZBiPoly)
def AbHard47:Prop:=
 Span47.Param47 S 84 f.a∧Span47.Param47 S 84 (fun z=> f.H*f.b z) ∧
 ∃ r:f.Rich,∃ wt:ℕ,∃ orders:I→ℕ,∀z∈S,∃D:KerD45Data,∃s:KerD45Syzygy D,
  AbInput47 s∧D.W_F=wt∧D.k=orders∧f.a z=D.gj 2∧f.H*f.b z=D.gj 1∧f.c z=D.gj 0 ∧
   r.M1 z=Mi D 1∧r.l.natDegree=D.n0+D.n1 ∧
   r.M0 z=Mi D 0∧r.M2 z=Mi D 2∧r.P z=D.P∧f.H=loc (nativeHighSites D)
theorem AbHard47.restrict {f:Family47 S q} (h:f.AbHard47) {U:Finset K} (sub:U⊆S):
  (f.restrict sub).AbHard47:=by
 obtain ⟨pa,pb,r,wt,orders,h⟩:=h
 refine ⟨?_,?_,r.restrict sub,wt,orders,fun z hz=> h z (sub hz)⟩
 ·intro n
  obtain ⟨p,d,e⟩:=pa n
  exact ⟨p,d,fun z hz=> e z (sub hz)⟩
 ·intro n
  obtain ⟨p,d,e⟩:=pb n
  exact ⟨p,d,fun z hz=> e z (sub hz)⟩
private theorem leadingAb47 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (n:NativeAt f z P Az):
  n.D.gj 2=((f.F.coeff 1).coeff 4).map (evalRingHom z):=by
 have even:n.D.f1.coeff 4=n.D.gj 2:=by simpa only [Fin.val_two] using n.D.f1_coeff_even 2
 have eq:n.D.f1=(evalZContact f.F z).coeff 1:=by
  rw[←n.contact]
  unfold B6407Table4Common.KerD45Data.f1
  rfl
 rw[←even,eq]
 simp only[evalZContact,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
private theorem middleAb47 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (n:NativeAt f z P Az):
  n.D.gj 1=((f.F.coeff 1).coeff 2).map (evalRingHom z):=by
 have even:n.D.f1.coeff 2=n.D.gj 1:=by simpa only [Fin.val_one] using n.D.f1_coeff_even 1
 have eq:n.D.f1=(evalZContact f.F z).coeff 1:=by
  rw[←n.contact]
  unfold B6407Table4Common.KerD45Data.f1
  rfl
 rw[←even,eq]
 simp only[evalZContact,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
theorem nativeHardAb47 {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
  (hq:q=1∨q=2) (height:mixed q g.F≤42*q) (hs:S.Nonempty)
  (route:KerD45Data→Prop)
  (native: ∀z∈S,∃ d:NativeAt g z (P z) (Az z),∃ s:KerD45Syzygy d.D,
   AbInput47 s∧route d.D):
  ∃ f:Family47 S q,f.Hard∧f.Wider∧f.AbHard47∧∃ r:f.Rich,∀z∈S,∃d:NativeAt g z (P z) (Az z),
   route d.D∧f.a z=d.D.gj 2∧f.H*f.b z=d.D.gj 1∧f.c z=d.D.gj 0 ∧
   r.M0 z=Mi d.D 0∧r.M1 z=Mi d.D 1∧r.M2 z=Mi d.D 2∧r.P z=d.D.P ∧
   f.H=loc (nativeHighSites d.D):=by
 classical
 obtain ⟨z,hz⟩:=hs
 choose w s giv keep using native
 have cap (x:K) (h:x∈S):
   cost (w x h).D+((w x h).D.n0+(w x h).D.n1)≤364176:=by
  have e:=(giv x h).bound
  have d:=e.1
  have n:=e.2.1
  unfold cost wY
  omega
 have stronger (x:K) (h:x∈S):
   100*cost (w x h).D+200*((w x h).D.n0+(w x h).D.n1)≤38162200 ∧
    (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)≤1094522+(denominator ((w x h).D.gj 2)).natDegree ∧
     (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)≤1048577+(denominator ((w x h).D.gj 2)).natDegree ∨
       16*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)≤3361799+7*(denominator ((w x h).D.gj 2)).natDegree)) ∧
    1000*cost (w x h).D+1278*(2*(w x h).D.n0+(w x h).D.n1)≤315050000+1210*(w x h).D.n3∧
    cost (w x h).D+((w x h).D.n0+(w x h).D.n1)≤106850+(denominator ((w x h).D.gj 2)).natDegree ∧
    8*cost (w x h).D+10*((w x h).D.n0+(w x h).D.n1)≤2097154+2*(denominator ((w x h).D.gj 2)).natDegree+4*(w x h).D.n3:=by
  have v:=(giv x h).narrow.2.2.1
  have n:=(giv x h).narrow.2.1
  have two:=(giv x h).all60
  have b:=(giv x h).weighted52
  have den:=(giv x h).bound.2.2.2
  obtain ⟨frame63,_,_,lower,_,_,tail⟩:=giv x h
  have short:=tail.1
  have e63:=frame63.even60
  omega
 have small:=fun x h=> (giv x h).bound.2.1
 have big:=fun x h=> (giv x h).bound.2.2.2
 have mid:=fun x h=> (giv x h).nonzero
 let d:=w z hz
 let D:=fun x=> if h:x∈S then (w x h).D else d.D
 have ed (x:K) (h:x∈S):D x=(w x h).D:=dite_eq_left h
 have same (x:K) (h:x∈S):(D x).k=d.D.k:=by rw[ed _ h,(w x h).orders,d.orders]
 let A:=nativeHighSites d.D
 have hd:2001666≤ A.card:=by
  have m:d.D.n0+d.D.n1≤95486:=small z hz
  have:=d.D.n_sum_eq_N
  unfold A
  rw[nativeHighSites_card]
  unfold N at *
  omega
 have high (x:K) (h:x∈S):A=nativeHighSites (D x):=by
  unfold A nativeHighSites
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
 have bd (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)≤364176:=by
  rw[ed _ h];exact cap x h
 let B:=Finset.univ.filter (fun j:I=>3≤d.D.k j)
 have bt (x:K) (h:x∈S):B=Finset.univ.filter (fun j:I=>3≤(D x).k j):=by rw[same x h]
 have sh (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)≤(min 323079 (315050+21*(D x).n3/100))+(D x).n3:=by
  rw[ed x h]
  have broad:=(giv x h).all60
  have lim:=broad.2.2.2.2.1
  have v:=broad.2.2.1
  obtain ⟨fr72,_,_,_,short,_,cheap,_⟩:=giv x h
  have wr:=cheap
  clear * - v lim wr
  omega
 have cut (x:K) (h:x∈S):0≤(D x).n0+(D x).n1→cost (D x)+((D x).n0+(D x).n1)≤((3230790-3*((D x).n0+(D x).n1))/10)+(D x).n3:=by
  rw[ed x h]
  have broad:=(giv x h).all60
  have lim:=broad.2.2.2.2.1
  have v:=broad.2.2.1
  obtain ⟨_,_,_,_,short,_⟩:=giv x h
  intro _
  clear * - v short broad
  omega
 have rel72:∀x∈S,99500+(denominator ((D x).gj 2)).natDegree <
    cost (D x)+((D x).n0+(D x).n1) → ∀z∈S,cost (D z)+((D z).n0+(D z).n1)≤339629:=by
  intro x hx big72 y hy
  rw[ed x hx] at big72
  have b72:=(giv x hx).all60
  have common73:cost (D y)+((D y).n0+(D y).n1)=
      cost (w x hx).D+((w x hx).D.n0+(w x hx).D.n1):=by
   rw[ed y hy]
   unfold cost KerD45Data.n0 KerD45Data.n1
   rw[(w y hy).weight,(w x hx).weight,(w y hy).orders,(w x hx).orders]
  rw[common73]
  clear * - b72 big72
  omega
 obtain ⟨f,r,hA,hB,Mc,rp⟩:=makeG47 S q D A Y0 Y1 hd high fit bd B bt sh cut rel72
 have wide:f.Wider:=by
  intro x h
  rw[(rp x h).1,ed _ h]
  exact le_trans (by decide) (big x h)
 have pa:Span47.Param47 S 84 f.a:=by
  intro k
  refine ⟨((g.F.coeff 1).coeff 4).coeff k,?_,?_⟩
  ·by_cases zero:((g.F.coeff 1).coeff 4).coeff k=0
   ·rw[zero,natDegree_zero];omega
   have u:=(mixed_le_iff q (42*q) g.F).mp height 1 4 k zero
   omega
  ·intro x h
   rw[(rp x h).1,ed _ h,leadingAb47 (w x h),Polynomial.coeff_map]
   rfl
 have pb:Span47.Param47 S 84 (fun z=> f.H*f.b z):=by
  intro k
  refine ⟨((g.F.coeff 1).coeff 2).coeff k,?_,?_⟩
  ·by_cases zero:((g.F.coeff 1).coeff 2).coeff k=0
   ·rw[zero,natDegree_zero];omega
   have u:=(mixed_le_iff q (42*q) g.F).mp height 1 2 k zero
   omega
  ·intro x h
   dsimp only
   rw[(rp x h).2.1,ed _ h,middleAb47 (w x h),Polynomial.coeff_map]
   rfl
 refine ⟨f,⟨fun x h=> le_trans (by decide:190469≤190469) (wide x h),?_,r,?_⟩,wide,⟨pa,pb,r,g.WF,g.k,?_⟩,r,?_⟩
 ·intro T sub many B all x h
  rw[pa.interpolate sub (by omega) x h]
  exact Finset.dvd_sum fun y hy=> dvd_mul_of_dvd_right (all y hy) _
 ·intro x h
  have a:=rp x h
  have b:=Mc x h
  have l:=high x h
  rw[ed _ h] at a b l
  refine ⟨?_,(w x h).D,s x h,a.1,a.2.1,a.2.2,by rw[hA,l],⟨cap x h,stronger x h⟩,small x h,b.1,b.2.1,b.2.2.1,
   B6407GateOrdinary.forced_a3 (w x h) (fun i=>BinaryOrderCap.order_le_three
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
  rw[natDegree_mul f.hn ln,locator_degree,hA,loc_deg,l,nativeHighSites_card] at e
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
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitGroupOfFourthGHard47
