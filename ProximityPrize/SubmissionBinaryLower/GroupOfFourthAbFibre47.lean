import ProximityPrize.SubmissionBinaryLower.FourthAb47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthShiftRatio47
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
def Param47 (S:Finset K) (m:ℕ) (u:K→ K[X]):Prop:=
 ∀ n:ℕ,∃ p:K[X],p.natDegree≤ m∧∀z∈S,(u z).coeff n=p.eval z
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
  (an:a≠0) (ad:a.natDegree+2*t.natDegree+1739923≤H.natDegree)
  (bd:b.natDegree≤357229) (cd:c.natDegree≤2454377+H.natDegree) (hd:H.natDegree≤2097152)
  (pd:p.natDegree≤1048575) (e:a*n^4+H*b*n^2+c*t^2=0):
  (a*(t*p+n)).natDegree+619852<H.natDegree:=by
 have cap:a.natDegree+n.natDegree+619852<H.natDegree:=by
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
  (ad:a.natDegree+1739923≤H.natDegree) (bd:b.natDegree≤357229) (cd:c.natDegree≤2454377+H.natDegree)
  (hd:H.natDegree≤2097152) (hs:Squarefree H) (pd:p.natDegree≤1048575)
  (jd:H.natDegree≤J.natDegree+619852) (jh:J∣H)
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
 have dA:A.natDegree+2*t.natDegree+1739923≤H.natDegree:=by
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
  (loc A).natDegree≤J.natDegree+619852∧J∣loc A∧J∣D.P+Yp∧J^3∣D.f1.eval D.P:=by
 intro J
 have sites (i:I) (hi:i∈A∩D.Az):i∈nativeHighSites D:=
  high ▸ (Finset.mem_inter.mp hi).1
 refine ⟨?_,?_,?_,?_⟩
 ·have u:=Finset.card_union_add_card_inter A D.Az
  have m:(A∪D.Az).card≤2097152:=
   (Finset.card_le_univ _).trans (by rw[BinaryLargeGap.index_card];decide)
  have k:1477300≤ D.Az.card:=le_trans (by decide) D.hAz_card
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
  (high:A=nativeHighSites D) (cap:cost D+(D.n0+D.n1)≤357229):
  (D.gj 2).natDegree≤357229∧b.natDegree≤357229∧(D.gj 0).natDegree≤4551529 ∧
  (Mi D 0).natDegree≤5600103∧(Mi D 1).natDegree≤3502953∧(Mi D 2).natDegree≤1405803:=by
 obtain ⟨a,d,c⟩:=degABC D
 have h:b.natDegree≤357229:=by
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
  (cap:cost D+(D.n0+D.n1)≤(min 320553 (314500+D.n3/5))+D.n3):
  loc B∣D.gj 2∧loc B^2∣b ∧
  (D.gj 2).natDegree≤(min 320553 (314500+(loc B).natDegree/5))+(loc B).natDegree∧b.natDegree≤(min 320553 (314500+(loc B).natDegree/5))+(loc B).natDegree:=by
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
  (Y0 Y1:K[X]) (hd:2011918≤ A.card)
  (high: ∀z∈S,A=nativeHighSites (D z))
  (fit: ∀z∈S,∀i∈A,(Y0+C (z^q)*Y1).eval (BinaryIRSProfile.domain i)=(D z).y i)
  (cap: ∀z∈S,cost (D z)+((D z).n0+(D z).n1)≤357229)
  (B:Finset I) (bt:∀z∈S,B=Finset.univ.filter (fun j:I=>3≤(D z).k j))
  (sh:∀z∈S,cost (D z)+((D z).n0+(D z).n1)≤(min 320553 (314500+(D z).n3/5))+(D z).n3)
  (cut:∀z∈S,12000≤(D z).n0+(D z).n1→cost (D z)+((D z).n0+(D z).n1)≤318000+(D z).n3):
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
 have joint (z:K) (hz:z∈S):((D z).gj 0).natDegree≤2454377+(loc A).natDegree:=by
  have:=cap z hz
  have c:=(degABC (D z)).2.2
  have g:=(D z).n_sum_eq_N
  unfold wY at c
  unfold N at g
  rw[loc_deg,high _ hz,nativeHighSites_card]
  omega
 have support (z:K) (hz:z∈S):((D z).gj 2).natDegree+1739923≤(loc A).natDegree:=by
  have bound:=cap z hz
  have a:=(degABC (D z)).1
  have g:=(D z).n_sum_eq_N
  unfold N at g
  rw[loc_deg,high _ hz,nativeHighSites_card]
  omega
 have support53 (z:K) (hz:z∈S):
   ((D z).gj 2).natDegree+2097152≤(min 320553 (314500+(loc B).natDegree/5))+(loc B).natDegree+(loc A).natDegree:=by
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
   ((D z).gj 0).natDegree≤2097148+(min 320553 (314500+(loc B).natDegree/5))+(loc B).natDegree+(loc A).natDegree:=by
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
 have tight70 (z:K) (hz:z∈S) (hi:12000≤2097152-(loc A).natDegree):
   ((D z).gj 2).natDegree+2097152≤318000+(loc B).natDegree+(loc A).natDegree ∧
   ((D z).gj 0).natDegree≤2097148+318000+(loc B).natDegree+(loc A).natDegree:=by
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
 have strong (z:K) (hz:z∈S):f.H.natDegree≤(J z).natDegree+619852:=(agree z hz).1
 have md54 (z:K) (hz:z∈S):
   (Mi (D z) 0).natDegree+(2097152-f.H.natDegree)≤5600103 ∧
   (Mi (D z) 1).natDegree+(2097152-f.H.natDegree)≤3502953 ∧
   (Mi (D z) 2).natDegree+(2097152-f.H.natDegree)≤1405803:=by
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
 let r:f.Rich:=
  ⟨loc (Finset.univ \ A),?_,?_,fun z=> (D z).P,J,
  fun z _=> (D z).hPdeg,strong,
  fun z hz=> (agree z hz).2.1,fun z hz=> (agree z hz).2.2.1,fp,fn,
  fun z=> Mi (D z) 0,fun z=> Mi (D z) 1,fun z=> Mi (D z) 2,
  fun z hz=> (deg z hz).2.2.2.1,fun z hz=> (deg z hz).2.2.2.2.1,
  fun z hz=> (deg z hz).2.2.2.2.2,
  fun z _=> derivative_comp_square _,fun z _=> derivative_comp_square _,
  fun z _=> derivative_comp_square _,?_,?_,md54⟩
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
   cost (w x h).D+((w x h).D.n0+(w x h).D.n1)≤357229:=by
  have e:=(giv x h).bound
  have d:=e.1
  have n:=e.2.1
  unfold cost wY
  omega
 have stronger (x:K) (h:x∈S):
   100*cost (w x h).D+200*((w x h).D.n0+(w x h).D.n1)≤37265300 ∧
    (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)≤1072109+(denominator ((w x h).D.gj 2)).natDegree ∧
     (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)≤1048577+(denominator ((w x h).D.gj 2)).natDegree ∨
       7*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))≤1438200+3*(denominator ((w x h).D.gj 2)).natDegree)) ∧
    1000*cost (w x h).D+1282*(2*(w x h).D.n0+(w x h).D.n1)≤313368000+1210*(w x h).D.n3∧
    cost (w x h).D+((w x h).D.n0+(w x h).D.n1)≤96800+(denominator ((w x h).D.gj 2)).natDegree:=by
  have bound:=(giv x h).weighted52
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,sg,_⟩:=giv x h
  have sh:=sg.short41b
  simp only[AlphaTerminalLog6430.terminalCoordinates] at sh
  have short:1000*(((w x h).D.W_F:ℤ)-5242874)+1282*(2*((w x h).D.n0:ℤ)+(w x h).D.n1)≤313368000+1210*((w x h).D.n3:ℤ):=by
   exact_mod_cast sh
  have lo:=(w x h).D.hWF_lo
  have d:=Twin.deggcd47 _ (w x h).D.g2_ne_zero
  have a:=(degABC (w x h).D).1
  unfold cost at a ⊢
  norm_num[wY] at lo a ⊢
  omega
 have small (x:K) (h:x∈S):(w x h).D.n0+(w x h).D.n1≤85234:=by have:=(giv x h).bound.2.1;omega
 have big:=fun x h=> (giv x h).bound.2.2.2
 have mid:=fun x h=> (giv x h).nonzero
 let d:=w z hz
 let D:=fun x=> if h:x∈S then (w x h).D else d.D
 have ed (x:K) (h:x∈S):D x=(w x h).D:=dite_eq_left h
 have same (x:K) (h:x∈S):(D x).k=d.D.k:=by rw[ed _ h,(w x h).orders,d.orders]
 let A:=nativeHighSites d.D
 have hd:2011918≤ A.card:=by
  have m:d.D.n0+d.D.n1≤85234:=small z hz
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
 have bd (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)≤357229:=by
  rw[ed _ h];exact cap x h
 let B:=Finset.univ.filter (fun j:I=>3≤d.D.k j)
 have bt (x:K) (h:x∈S):B=Finset.univ.filter (fun j:I=>3≤(D x).k j):=by rw[same x h]
 have sh (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)≤(min 320553 (314500+(D x).n3/5))+(D x).n3:=by
  rw[ed x h]
  have bnd:=(giv x h).bound
  have v:=bnd.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,short,_⟩:=giv x h
  unfold cost wY
  omega
 have cut (x:K) (h:x∈S):12000≤(D x).n0+(D x).n1→cost (D x)+((D x).n0+(D x).n1)≤318000+(D x).n3:=by
  rw[ed x h]
  have bnd:=(giv x h).bound
  have v:=bnd.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,short,_⟩:=giv x h
  unfold cost wY
  omega
 obtain ⟨f,r,hA,hB,Mc,rp⟩:=makeG47 S q D A Y0 Y1 hd high fit bd B bt sh cut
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
 refine ⟨f,⟨fun x h=> le_trans (by decide:202185≤202185) (wide x h),?_,r,?_⟩,wide,⟨pa,pb,r,cost d.D,?_⟩,r,?_⟩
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
    (by decide) _ _ g.fc g.F g.eq g.irreducible g.slope g.degree (g.ord i))⟩
  intro n
  exact mid x h (by rw[←a.2.1,n,mul_zero])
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
   cost (w x h).D+((w x h).D.n0+(w x h).D.n1)≤357229:=by
  have e:=(giv x h).bound
  have d:=e.1
  have n:=e.2.1
  unfold cost wY
  omega
 have stronger (x:K) (h:x∈S):
   100*cost (w x h).D+200*((w x h).D.n0+(w x h).D.n1)≤37265300 ∧
    (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)≤1072109+(denominator ((w x h).D.gj 2)).natDegree ∧
     (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)≤1048577+(denominator ((w x h).D.gj 2)).natDegree ∨
       7*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))≤1438200+3*(denominator ((w x h).D.gj 2)).natDegree)) ∧
    1000*cost (w x h).D+1282*(2*(w x h).D.n0+(w x h).D.n1)≤313368000+1210*(w x h).D.n3∧
    cost (w x h).D+((w x h).D.n0+(w x h).D.n1)≤96800+(denominator ((w x h).D.gj 2)).natDegree:=by
  have v:=(giv x h).narrow.2.2.1
  have n:=(giv x h).narrow.2.1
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
 have hd:2011918≤ A.card:=by
  have m:d.D.n0+d.D.n1≤85234:=small z hz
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
 have bd (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)≤357229:=by
  rw[ed _ h];exact cap x h
 let B:=Finset.univ.filter (fun j:I=>3≤d.D.k j)
 have bt (x:K) (h:x∈S):B=Finset.univ.filter (fun j:I=>3≤(D x).k j):=by rw[same x h]
 have sh (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)≤(min 320553 (314500+(D x).n3/5))+(D x).n3:=by
  rw[ed x h]
  have broad:=(giv x h).all60
  have lim:=broad.2.2.2.2.1
  have v:=broad.2.2.1
  obtain ⟨_,_,_,_,short,_⟩:=giv x h
  omega
 have cut (x:K) (h:x∈S):12000≤(D x).n0+(D x).n1→cost (D x)+((D x).n0+(D x).n1)≤318000+(D x).n3:=by
  rw[ed x h]
  have broad:=(giv x h).all60
  have lim:=broad.2.2.2.2.1
  have v:=broad.2.2.1
  obtain ⟨_,_,_,_,short,_⟩:=giv x h
  omega
 obtain ⟨f,r,hA,hB,Mc,rp⟩:=makeG47 S q D A Y0 Y1 hd high fit bd B bt sh cut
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
 refine ⟨f,⟨fun x h=> le_trans (by decide:202185≤202185) (wide x h),?_,r,?_⟩,wide,⟨pa,pb,r,g.WF,g.k,?_⟩,r,?_⟩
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
    (by decide) _ _ g.fc g.F g.eq g.irreducible g.slope g.degree (g.ord i))⟩
  intro n
  exact mid x h (by rw[←a.2.1,n,mul_zero])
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

section UnitGroupOfFourthSquareR47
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
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace Family47
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
theorem Hard.bands52 (hard:f.Hard) (wide:f.Wider) (hs:S.Nonempty)
  (stable:∃den:ℕ,∀z∈S,(denominator (f.a z)).natDegree=den) :
  (∃k den:ℕ,∃p:f.Bands k den 0,
   k≤357229∧202185≤den∧(4*k+p.r.l.natDegree≤1048577+den∨7*k≤1438200+3*den)∧
    4*k+p.r.l.natDegree≤1072109+den∧k+p.r.l.natDegree≤372653)∧∀ z∈S,f.b z≠0:=by
 obtain ⟨den,st⟩:=stable
 obtain ⟨_,_,r,w⟩:=hard
 let k:=min (min 357229 ((1072109+den-r.l.natDegree)/4))
    (min (max ((1048577+den-r.l.natDegree)/4) ((1438200+3*den)/7)) (372653-r.l.natDegree))
 have ln:r.l≠0:=right_ne_zero_of_mul (show f.H*r.l≠0 by rw[r.hl];exact ndomN)
 have hn:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn ln,locator_degree] at hn
 have wd:202185≤den:=by
  obtain ⟨z,hz⟩:=hs
  rw[←st z hz]
  exact wide z hz
 have costs (z:K) (hz:z∈S): (f.a z).natDegree+r.l.natDegree≤k ∧
   (f.b z).natDegree≤k∧(f.c z).natDegree+r.l.natDegree≤4194300+k:=by
  obtain ⟨D,s,ha,hb,hc,hh,cap,_⟩:=(w z hz).2
  have v:=st z hz
  rw[ha] at v
  have hl:=congrArg natDegree hh
  rw[loc_deg,nativeHighSites_card] at hl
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
 change _∧_∧(4*k+r.l.natDegree≤1048577+den∨7*k≤1438200+3*den)∧
    4*k+r.l.natDegree≤1072109+den∧k+r.l.natDegree≤372653
 have:=r.ld
 unfold k
 omega
end Family47
end
section
set_option maxHeartbeats 960000
namespace Family47
open V47
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
theorem lower47 (hq:q=1∨q=2) (hs:100000001≤ S.card) (dep:f.Dependent)
  (hard:f.Hard) (wide:f.Wider) (choice:f.GHard47∨f.AbHard47)
  (stable49:∃den:ℕ,∀z∈S,(denominator (f.a z)).natDegree=den) :
  ∃ U:Finset K,∃sub:U⊆S,100000000≤ U.card∧(f.restrict sub).Hard ∧
    (f.restrict sub).Wider∧((f.restrict sub).GHard47∨(f.restrict sub).AbHard47) ∧
    (f.restrict sub).Linear:=by
 rcases f.to_linear hq hs dep with aa|⟨U,sub,big,lin⟩
 ·obtain ⟨a⟩:=aa
  exfalso
  obtain ⟨⟨k,den,p,pick⟩,bn⟩:=hard.bands52 wide (Finset.card_pos.mp (by omega)) stable49
  exact a.impossible p hq (by omega) wide bn hard pick.2.2
 ·refine ⟨U,sub,big,hard.restrict sub,wide.restrict sub,?_,lin⟩
  exact choice.imp (fun g => g.restrict sub) (fun ab => ab.restrict sub)
end Family47
end
section
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace Family47
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
theorem Linear.dependent47 (h:f.Linear) (hb:∀z∈S,f.b z≠0) (hn:S.Nonempty) :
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
theorem spanReduce47 (hard:f.Hard) (hq:q=1∨q=2) (hs:10000000000≤ S.card)
  (flat:∀s:f.Span47,(∀i,s.T i=0) →
   ∃U:Finset K,∃sub:U⊆S,100000000≤ U.card∧(f.restrict sub).Dependent) :
  ∃U:Finset K,∃sub:U⊆S,100000000≤ U.card∧(f.restrict sub).Dependent:=by
 by_cases dep:f.Dependent
 ·exact ⟨S,Finset.Subset.rfl,by omega,dep⟩
 obtain ⟨s,root⟩:=f.span47 dep
 by_cases h:∀i,s.T i=0
 ·exact flat s h
 push Not at h
 obtain ⟨i,n⟩:=h
 obtain ⟨U,sub,sz,lin⟩:=s.linear_restrict root hq (by omega) i n
 obtain ⟨_,_,_,rows⟩:=hard
 exact ⟨U,sub,by omega,lin.dependent47 (fun z hz=>(rows z (sub hz)).1)
  (Finset.card_pos.mp (by omega))⟩
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R BetaKernel.Table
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
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
open B6407ScaledShearPullback (denominator)
noncomputable def gterm47 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):ℤ :=
   4*spatialDegree (ext A.terminalK)+4*(2*spatialDegree (ext (A.terminalD B))+
    spatialDegree (ext (A.terminalY B)))+spatialDegree (ext R)-
    5*spatialDegree (ext (planeMap (A.secondG B)))+
    4*(B.den.natDegree:ℤ)+10*((D.n0:ℤ)+(D.n1:ℤ))
structure GRecord47 {D:KerD45Data} (s:KerD45Syzygy D) where
 p:K[X]
 q:K[X]
 r:K[X]
 R:E
 T:E
 A:NativeAlphaData s p q R T
 B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q
 input:NativeInputs A r
 data:A.TerminalData B r
 variation:gterm47 A B<4*(D.n3:ℤ)
 volume:2*spatialDegree R+3*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+
  2*(D.n0:ℤ)+2*(D.n1:ℤ)≤154000
 joint:4*(((D.gj 2).natDegree:ℤ)-(denominator (D.gj 2)).natDegree)+
   6*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+8*spatialDegree R+
   8*((D.n0:ℤ)+(D.n1:ℤ))+
   12*((D.W_F:ℤ)-5242874+D.n0+D.n1)≤4194303+8*(D.n3:ℤ) ∨
   8*((D.W_F:ℤ)-5242874+D.n0+D.n1)+
   6*(((D.gj 2).natDegree:ℤ)-(denominator (D.gj 2)).natDegree)+
   6*((D.n0:ℤ)+(D.n1:ℤ))+6*spatialDegree R+
   8*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)≤3145727+6*(D.n3:ℤ)
theorem grecord47 (unpaid:GInput47 s):Nonempty (GRecord47 s):=by
 obtain ⟨p,q,r,R,T,A,B,input,On,gate,short39,tight42,bad,zero,_,fit,_⟩:=unpaid
 obtain ⟨data⟩:=A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have var:=fit.variation
 have vol:=fit.volume
 have peak:=fit.close67
 have cu:=u_coordinate (A:=A) (B:=B) (r:=r)
 have cy:=source_coordinate (A:=A) (B:=B) (r:=r)
 unfold uDegree yDegree at cu
 unfold yDegree at cy
 rw[← cu,← denominator_coordinate (A:=A) (B:=B) (r:=r),← cy] at var
 rw[← cy] at vol peak
 obtain ⟨hg,hk,hy,hr,hd⟩:=wall1_global_degrees data input.bn input.qn input.q2 input.width
 refine ⟨⟨p,q,r,R,T,A,B,input,data,?_,?_,?_⟩⟩
 ·have t:2*spatialDegree (nativeDeterminantValue p q r)+
    4*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ))+
    spatialDegree R-5*(524288+(B.den.natDegree:ℤ))+4*(B.den.natDegree:ℤ)+
    10*((D.n0:ℤ)+(D.n1:ℤ))<4*(D.n3:ℤ):=by
   apply (Int.cast_lt (R:=ℚ)).mp
   simp only[terminalCoordinates] at var
   push_cast at var ⊢
   exact var
  unfold gterm47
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
theorem j_square47 (data:A.TerminalData B r) :
  (j47 A B)^2=(planeMap B.den)^4*(planeMap q)^2+
   (planeMap (A.secondG B))^4*(rationalOdd (nativeBetaCoefficient D))^2:=by
 have qeq:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 conv_rhs =>
  lhs
  rhs
  arg 1
  rw[qeq]
 have oe:rationalOdd (nativeBetaCoefficient D)=A.layer.next*(planeMap A.layer.den)^2:=A.layer.odd_eq
 rw[j47,data.cross_eq,oe,add_pow_char _ _ 2]
 rw[mul_pow A.layer.next,add_pow_char _ _ 2]
 ring
theorem j_product47 (data:A.TerminalData B r) (input:NativeInputs A r) :
  planeMap (den47 (D.gj 2) (D.gj 1) (A.secondG B) B.den)=
   (planeMap Ndom)^2*(j47 A B)^2:=by
 have n:planeMap Ndom≠0:=plane_ne (by intro h;have d:=B6407ExteriorNative.locator_degree;rw[h,natDegree_zero] at d;omega)
 have h:(rationalOdd (nativeBetaCoefficient D))^2 =
   planeMap ((D.gj 2*D.gj 1)*Ndom).derivative/(planeMap Ndom)^2:=by
  change rationalDerivative (planeMap (D.gj 2*D.gj 1)/planeMap Ndom)=_
  rw[rationalDerivative_div _ _ n,rationalDerivative_algebraMap,
   rationalDerivative_algebraMap,derivative_mul (g:=Ndom)]
  simp only[map_add,map_mul (planeMap)]
 rw[j_square47 data,h,den47,←input.q2]
 simp only[map_add,map_mul,map_pow]
 field_simp
 <;> ring
theorem k_square47 (data:A.TerminalData B r) :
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
theorem rho_native47 (data:A.TerminalData B r) :
  rho data=ext (planeMap B.den*A.terminalK/(j47 A B*data.direction)):=by
 have fact:A.terminalD B ^2*A.terminalY B=j47 A B:=by
  rw[j47,NativeAlphaData.terminalD,NativeAlphaData.terminalY,mul_pow,
    mul_right_comm,←B.factor]
 have e:planeMap B.den*(A.terminalD B*A.terminalV B)^4/
    (A.terminalV B*data.S*A.terminalY B)=planeMap B.den*A.terminalK/(j47 A B*data.direction):=by
  rw[←fact,NativeAlphaData.terminalV,NativeAlphaData.TerminalData.S,data.det]
  field_simp[data.den_ne,data.root_ne,data.direction_ne,A.terminalY_ne B]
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
theorem den47_scale (a b G e P:K[X]) :
  den47 a b (G*P) (e*P)=P^4*den47 a b G e:=by
 unfold den47
 ring
theorem qnum47_weight (data:A.TerminalData B r) (input:NativeInputs A r)
  {G e H l t m P:K[X]} (pn:P≠0)
  (g:G=A.secondG B*P) (e0:e=B.den*P)
  (hl:H*l=Ndom) (tn:t≠0)
  (pm:planeMap (P*m)=planeMap (t*l)*data.direction) :
  qden47 (D.gj 2) (D.gj 1) G e t≠0 ∧
   ext (planeMap (qnum47 (D.gj 2) (D.gj 1) G e H t m))=
    (rho data)^4*ext (planeMap (qden47 (D.gj 2) (D.gj 1) G e t)):=by
 have dn:Ndom≠0:=by
  intro h
  have d:=B6407ExteriorNative.locator_degree
  rw[h,natDegree_zero] at d
  omega
 have jn:=j_ne47 data
 have h:planeMap H*planeMap l=planeMap Ndom:=by rw[←map_mul,hl]
 have fd:planeMap (den47 (D.gj 2) (D.gj 1) G e)=
   planeMap P^4*(planeMap Ndom^2*j47 A B^2):=by
  rw[g,e0,den47_scale,map_mul,map_pow,j_product47 data input]
 constructor
 ·have an:planeMap (den47 (D.gj 2) (D.gj 1) G e)≠0:=by
   rw[fd]
   exact mul_ne_zero (pow_ne_zero _ (plane_ne pn))
    (mul_ne_zero (pow_ne_zero _ (plane_ne dn)) (pow_ne_zero _ jn))
  have nt:den47 (D.gj 2) (D.gj 1) G e≠0:=by intro n;exact an (by rw[n,map_zero])
  exact mul_ne_zero (pow_ne_zero 2 nt) (pow_ne_zero 4 tn)
 ·rw[rho_native47,←map_pow,←map_mul]
  apply congrArg ext
  rw[map_mul,map_mul] at pm
  have u:=g_weigh (planeMap B.den) _ _ _ _ _ _ _ _ _ _ _ _ _ _ jn data.direction_ne h pm
   (k_square47 data) fd
  rw[qnum47,qden47,←input.q2]
  simp only[map_mul,map_add,map_pow]
  rw[←map_mul planeMap B.den P,←e0,←map_mul planeMap (A.secondG B) P,←g] at u
  exact u
end
section
theorem g_local_zero {k u w i v:ℤ} (ui:0 ≤ i) (ku : -i≤k) (un:0≤u)
  (wu:w≤u+i) (neg:w<0 → -w≤k)
  (vn:0≤v) (vu:v≤1) (sh:v=1→2≤u∧w≤0∧(w<0→1-w≤k))
  (so:w+4*v-3*i≤2*k) :
  4*|k-u+w|≤4*k+4*u-w+10*i-4*v:=by
 by_cases z:0≤k-u+w
 ·rw[abs_of_nonneg z];omega
 rw[abs_of_nonpos (le_of_not_ge z)]
 omega
theorem g_local_pos {k u w i g h v:ℤ}
  (ui:0 ≤ i) (ku : -i≤k) (un:0≤u)
  (wu:w≤2*u+i) (so:w+4*v-3*i≤2*k)
  (vn:0≤v)
  (mn:min (4*(2*g-w-u)) (4*g-2*(u+i))  ≤  4*h)
  (eq:0< h → k=u-w) :
  0≤4*k+4*u-w-4*g+10*i-4*v+4*max 0 h:=by
 omega
theorem g_local_w {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (gp:0< n.secondNumerator)
  (rn:0≤2*n.terminalDenominator+n.finalSource) :
  n.secondNumerator-n.firstDirection≤2*(2*n.terminalDenominator+n.finalSource)+kind.lowAllowance:=by
 have ip:0≤ kind.lowAllowance:=by cases kind<;>decide
 by_cases hc:n.crossPolynomial< n.secondNumerator
 ·have eq:=(wall1_caseB_lt pr gp hc).2.1
  have cap:=pr.effective_pole_cap
  have sh:=pr.shift_cap
  have loss:=pr.loss
  have phi:=pr.phi_eq
  have co:=pr.second_factor
  have d:=pr.D_eq
  omega
 ·have e:=(wall1_caseB_ge pr gp (le_of_not_gt hc)).2.2
  omega
theorem g_local_error (data:A.TerminalData B r) (x:L)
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
   (mul_ne_zero (pow_ne_zero _ (plane_ne (C_ne_zero.mpr A.gamma_ne))) (plane_ne D.g2_ne_zero)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.terminalY_ne B)))
 have eb:ext (rhoErrorB A B)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (plane_ne data.secondG_ne) (plane_ne A.layer.den_ne)) data.terminalCross_ne)
 have es:ext (rhoErrorA data)+ext (rhoErrorB A B)≠0:=by
  rw[← rho_add_one data]
  exact h1
 have hm:=min_le_ord_add x ea eb es
 rw[← rho_add_one data] at hm
 have ⟨oa,ob⟩:=rho_error_orders data x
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
 have c:=pr.source_lower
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
    4*ord x (ext (planeMap B.den))+10*squarePolarAllowance D x-4*alphaThreeCredit D x
theorem g_cost_away (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (zero:ord x (ext (planeMap (A.secondG B)))=0) :
  |ord x ((rho data)^4)|≤fee47 A B x:=by
 obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨_,ai,av⟩:=atSite.site_values
 let n:=data.pointNumbers x m
 change TerminalPointRows kind n at pr
 change n.secondNumerator=0 at zero
 have si:=arithmetic_site data input atSite pr
 obtain ⟨_,_,_,wu,neg,sh⟩:=wall1_caseA_bounds pr zero
 have bound:=g_local_zero si.ii si.k si.rn wu neg si.vn (by linarith only[si.iv,si.ii]) sh
   (by linarith only[si.so,si.bn])
 have zd:=pr.second_denominator_nonneg
 have o:=rho_order data x m pr
 dsimp only at o
 rw[ord_pow x (rho_ne data),o,fee47,ai,av]
 change |((4:ℕ):ℤ)*(n.secondDenominator+n.determinantRoot-
  (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))| ≤
  4*n.determinantRoot+4*(2*n.terminalDenominator+n.finalSource)+n.firstDirection-
   5*n.secondNumerator+4*n.secondDenominator+10*kind.lowAllowance-4*kind.threeCredit
 rw[abs_le]
 have ba:=abs_le.mp (show |n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection)| ≤
    (4*n.determinantRoot+4*(2*n.terminalDenominator+n.finalSource)-
    (n.secondNumerator-n.firstDirection)+10*kind.lowAllowance-4*kind.threeCredit)/4 from
    by apply (Int.le_ediv_iff_mul_le (by decide:(0:ℤ)<4)).mpr;rw[mul_comm];exact bound)
 omega
theorem g_cost_inside (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (nz:ord x (ext (planeMap (A.secondG B)))≠0)
  (sn:(rho data)^4+1≠0) :
  0≤fee47 A B x+max 0 (ord x ((rho data)^4+1)):=by
 obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨_,ai,av⟩:=atSite.site_values
 let n:=data.pointNumbers x m
 change TerminalPointRows kind n at pr
 change n.secondNumerator≠0 at nz
 have si:=arithmetic_site data input atSite pr
 have gp:=lt_of_le_of_ne pr.second_numerator_nonneg (Ne.symm nz)
 have sw:=g_local_w pr gp si.rn
 have pw:(rho data)^4+1=(rho data+1)^4:=by
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,one_pow]
 have h1:rho data+1≠0:=by
  intro e
  exact sn (by rw[pw,e,zero_pow (by decide:4≠0)])
 have hz:n.secondDenominator=0:=pr.coprime_second.resolve_left nz
 have mn:=g_local_error data x pr hz h1
 have so:=si.so
 have vn:=si.vn
 have bn:=si.bn
 have bound:=g_local_pos (v:=kind.threeCredit) si.ii si.k si.rn sw
  (by linarith only[so,vn,bn]) vn mn
 have hunit (h:0< ord x (rho data+1)):ord x (rho data)=0:=by
  have e:(1:EL)+(rho data+1)=rho data:=by
   rw[add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have eq:=ord_add_of_lt x (one_ne_zero:(1:EL)≠0) h1 (by simpa only [ord_one] using h)
  rw[e,ord_one] at eq
  exact eq.2
 have o:=rho_order data x m pr
 change ord x (rho data)=n.secondDenominator+n.determinantRoot-
  (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection) at o
 specialize bound (by intro h;have:=hunit h;unfold n at *;omega)
 rw[fee47,ai,av,pw,ord_pow x h1]
 change 0≤4*n.determinantRoot+4*(2*n.terminalDenominator+n.finalSource)+n.firstDirection-
   5*n.secondNumerator+4*n.secondDenominator+10*kind.lowAllowance-4*kind.threeCredit+
    max 0 (((4:ℕ):ℤ)*ord x (rho data+1))
 unfold n at *
 omega
end
section
noncomputable def score47 (G:K[X]) (P:EL) (x:L):ℤ :=
  if ord x (ext (planeMap G))=0 then -|ord x P| else max 0 (ord x (P+1))
def Profit47 (G:K[X]) (P:EL):Prop :=
 P≠0∧(P+1≠0 → ∃ A:Finset L,∀ S:Finset L,A⊆S → 0 < ∑ x∈S,score47 G P x)
theorem g_score47 (data:A.TerminalData B r) (input:NativeInputs A r)
  (var:gterm47 A B<4*(D.n3:ℤ)) :
  Profit47 (A.secondG B) ((rho data)^4):=by
 refine ⟨pow_ne_zero _ (rho_ne data),?_⟩
 intro sn
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let e:=ext (planeMap B.den)
 let U:=(terminalSupport g ∪ terminalSupport rv) ∪
  (terminalSupport k ∪ terminalSupport d) ∪ (terminalSupport y ∪ terminalSupport e) ∪ alphaThreeSites D
 refine ⟨U,?_⟩
 intro S hs
 have sg:terminalSupport g ⊆ S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have sr:terminalSupport rv ⊆ S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have sk:terminalSupport k ⊆ S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have sd:terminalSupport d ⊆ S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have sy:terminalSupport y ⊆ S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have se:terminalSupport e ⊆ S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have point (x:L) (_:x∈S) :
   0≤fee47 A B x+score47 (A.secondG B) ((rho data)^4) x:=by
  unfold score47
  split
  ·rename_i h
   exact sub_nonneg.mpr (g_cost_away data input x h)
  ·rename_i h
   exact g_cost_inside data input x h sn
 have sm:=Finset.sum_le_sum point
 have av:=sum_allowance_le D S
 have cv:=sum_three_credit D input.cap S (Finset.subset_union_right.trans hs)
 have ed:spatialDegree e=(B.den.natDegree:ℤ):=by
  rw[show e=ext (planeMap B.den) from rfl,spatialDegree_extend _ _ (plane_ne B.den_ne),
   spatialDegree_algebraMap]
 change ∑ _x∈S,(0:ℤ) ≤ ∑ x∈S,(4*ord x k+4*(2*ord x d+ord x y)+ord x rv-
   5*ord x g+4*ord x e+10*squarePolarAllowance D x-4*alphaThreeCredit D x+
   score47 (A.secondG B) ((rho data)^4) x) at sm
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,
   Finset.sum_add_distrib,← Finset.mul_sum,
   terminal_sum_degree g S sg,terminal_sum_degree rv S sr,terminal_sum_degree k S sk,
   terminal_sum_degree d S sd,terminal_sum_degree y S sy,terminal_sum_degree e S se] at sm
 change 4*spatialDegree k+4*(2*spatialDegree d+spatialDegree y)+spatialDegree rv-
    5*spatialDegree g+4*(B.den.natDegree:ℤ)+10*((D.n0:ℤ)+(D.n1:ℤ))<4*(D.n3:ℤ) at var
 push_cast at av
 linarith only[sm,ed,var,av,cv]
end
section
private theorem g_compare (G:K[X]) (P Q:EL) (pn:P≠0) (qn:Q≠0)
  (ps:P+1≠0) (qs:Q+1≠0) (n:P+Q≠0) (x:L)
  (same:ord x (ext (planeMap G))≠0 →
    ord x P=ord x Q∧ord x (P+1)=ord x (Q+1)) :
  score47 G P x+score47 G Q x≤2*ord x (P+Q)-ord x P-ord x Q:=by
 have t:=min_le_ord_add x pn qn n
 unfold score47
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
 have s:=min_le_ord_add x ps qs (show P+1+(Q+1)≠0 by rw[eq];exact n)
 rw[eq] at s
 by_cases v:0< ord x (P+1)
 ·have e:(1:EL)+(P+1)=P:=by
   rw[add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have g:=ord_add_of_lt x (one_ne_zero:(1:EL)≠0) ps (by simpa only [ord_one] using v)
  rw[e,ord_one] at g
  omega
 omega
theorem g_equal47 {G:K[X]} {P Q:EL} (p:Profit47 G P) (q:Profit47 G Q)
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
   ←Finset.mul_sum,terminal_sum_degree P S sp,terminal_sum_degree Q S sq,
   terminal_sum_degree (P+Q) S sr] at bound
 have low:=spatialDegree_add_le n
 omega
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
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
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
section
-- The low-site factor in the second branch is squarefree. A square
-- relation can pay for one copy of this factor using E.
def DegreeGap67 (a b l A:K[X]):Prop:=
 a.natDegree+b.natDegree+2*l.natDegree<3*A.natDegree ∨
 ∃E:K[X],E≠0∧l∣b*E∧a.natDegree+b.natDegree+l.natDegree+E.natDegree<3*A.natDegree
structure Mass60:Prop where
 dd:s.D.natDegree+4*(2097152-f.H.natDegree)≤1381306
 ud:∀i,(s.U i).natDegree+4*(2097152-f.H.natDegree)≤3478454
 vd:∀i,(s.V i).natDegree+4*(2097152-f.H.natDegree)≤5575606
 wide:∀z∈S,∀r:f.Rich,DegreeGap67 (f.a z) (f.b z) r.l (denominator (f.a z))
structure Square where
 mass:s.Mass60
 t:K[X]
 dn:s.D=t^2
 h:Fin 2 → K[X]
 flat:∀ i,s.u i=(h i)^2
 κ:K[X]
 kd:κ.natDegree≤0
 mh:hasseDeriv 2 Ndom=κ*Ndom.derivative
theorem square_of_flat (h60:s.Mass60) (t:K[X]) (de:s.D=t^2) (flat:∀i,s.T i=0) :
  Nonempty s.Square:=by
 obtain ⟨κ,kd,mh⟩:=locator_operator_coefficient
 have sq (i:Fin 2):∃h:K[X],s.u i=h^2:=by
  apply (derivative_eq_zero_iff_sq _).mp
  have e:=flat i
  rw[T,de,derivative_mul,derivative_square,zero_mul,zero_add] at e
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
theorem td:g.t.natDegree≤714458:=by
 have b:=s.dd
 rw[g.dn,natDegree_pow] at b
 omega
theorem uz_sq (z:K):s.uz z=(g.hz z)^2:=by
 rw[uz,hz,part,part,g.flat,g.flat,zc47,add_pow_char _ _ 2,mul_pow]
theorem nz_sq (z:K):part s.U (C (z^q)^2)=(g.nz z)^2:=by
 rw[s.u_part,g.dn,show part s.u (C (z^q)^2)=(g.hz z)^2 from g.uz_sq z,
  nz,add_pow_char (g.t*f.msg z) (f.H*g.hz z) 2,mul_pow,mul_pow,msg]
theorem tt60:g.t.natDegree+2*(2097152-f.H.natDegree)≤690653:=by
 have b:=g.mass.dd
 rw[g.dn,natDegree_pow] at b
 omega
theorem nd (z:K):(g.nz z).natDegree+2*(2097152-f.H.natDegree)≤1739227:=by
 have u:=g.mass.ud
 have b:=part_deg (n:=3478454-4*(2097152-f.H.natDegree)) (A:=s.U)
  (fun i=>by have:=u i;omega) (z^q) 2
 rw[g.nz_sq,natDegree_pow] at b
 have:=f.hd
 omega
theorem rl60 (r:f.Rich):r.l.natDegree=2097152-f.H.natDegree:=by
 have ln:r.l≠0:=by intro e;exact ndomN (by rw[←r.hl,e,mul_zero])
 have hd:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn ln,locator_degree] at hd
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
theorem cubic_deg60 (κ P t V e n:K[X]) (kd:κ.natDegree≤0)
  (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (h:Ndom^3*P=n^4+t^2*e^4*V) (vd:V.natDegree+3*e.natDegree≤5575606)
  (pn:L κ P≠0):(L κ P).natDegree+715850≤2*t.natDegree+e.natDegree:=by
 have E:=congrArg natDegree (cubic_flat κ Ndom P t V e n mh h)
 rw[natDegree_mul (pow_ne_zero _ ndomN) pn,natDegree_pow,locator_degree] at E
 let R:=t^2*e^4*V
 have rd:R.natDegree≤2*t.natDegree+5575606+e.natDegree:=by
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
 rw[locator_degree] at dn a
 change 4*2097152+(L κ P).natDegree=(Ndom*L κ R+Ndom.derivative*R.derivative).natDegree at E
 omega
theorem msg_bound (t B H N y h zz:K[X])
  (m1:H^2∣zz+(H*B*y).derivative) (e:N=t*y+H*h)
  (td:t.natDegree+2*(2097152-H.natDegree)≤690653) (bd:B.natDegree≤357229)
  (hd:2011918≤ H.natDegree) (hu:H.natDegree≤2097152)
  (nd:N.natDegree+2*(2097152-H.natDegree)≤1739227) (zd:zz.natDegree+(2097152-H.natDegree)≤3502953)
  (zflat:zz.derivative=0) :
  ∃R:K[X],R.derivative=0∧H^2*R=t^2*zz+(H*B*t*N).derivative∧t∣R+t.derivative*B*h ∧
   (R≠0 → R.natDegree+(2097152-H.natDegree)+147≤ t.natDegree):=by
 obtain ⟨P,ep⟩:=m1
 have hn:H≠0:=by intro k;rw[k,natDegree_zero] at hd;omega
 have eq:H^2*((t*(B*h)).derivative+t^2*P)=t^2*zz+(H*B*t*N).derivative:=by
  rw[e,show H*B*t*(t*y+H*h)=t^2*(H*B*y)+H^2*(t*(B*h)) by ring,derivative_add,
   derivative_mul (f:=t^2),derivative_square,zero_mul,zero_add,derivative_mul (f:=H^2),
   derivative_square,zero_mul,zero_add]
  linear_combination -t^2*ep
 let R:=(t*(B*h)).derivative+t^2*P
 refine ⟨R,?_,eq,?_,?_⟩
 ·have flat:P.derivative=0:=by
   have de:=congrArg derivative ep
   rw[derivative_add,zflat,derivative_twice_zero,derivative_mul,
    derivative_square,zero_mul,zero_add,zero_add] at de
   exact (mul_eq_zero.mp de.symm).resolve_left (pow_ne_zero _ hn)
  unfold R
  rw[derivative_add,derivative_twice_zero,derivative_mul,derivative_square,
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
theorem md (z:K) (mn:g.Mz r z≠0):(g.Mz r z).natDegree+715850≤2*g.t.natDegree+r.l.natDegree:=by
 refine cubic_deg60 g.κ _ g.t (part s.V (C (z^q)^4)) r.l (r.l*g.nz z)
  g.kd g.mh ?_ ?_ mn
 swap
 ·rw[rl60 r]
  have v:=part_deg (n:=5575606-4*(2097152-f.H.natDegree)) (A:=s.V)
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
theorem coeff_square (z:K) (hz:z∈S) :
  ∃R:K[X],R.derivative=0∧f.H^2*R=g.t^2*r.M1 z+(f.H*f.b z*g.t*g.nz z).derivative ∧
    f.a z*f.b z*g.Mz r z=r.l*R^2:=by
 obtain ⟨R,rf,main,⟨j,je⟩,rd⟩:=msg_bound g.t (f.b z) f.H (g.nz z) (f.msg z) (g.hz z)
  (r.M1 z) (r.m1 z hz) rfl g.tt60 (f.bd z hz) f.hd f.hu (g.nd z) (r.tight54 z hz).2.1 (r.flat1 z hz)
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
end Span47
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitGroupOfFourthSquareR47

section UnitGroupOfFourthGQuot47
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
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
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
 simp only[map_add,hasse2_mul,hd,h₂,e,f,derivative_hasse2,derivative_mul,
  derivative_twice_zero,mul_zero,zero_mul,zero_add,add_zero]
 exact CharTwo.add_self_eq_zero _
theorem delta_product (κ S P:K[X]) :
  L κ (S*P)=S*L κ P+S.derivative*P.derivative+L κ S*P:=by
 unfold L
 rw[hasse2_mul,derivative_mul]
 ring
theorem inverse_delta (κ S M x:K[X]) (mn:M≠0) (flat:L κ M=0)
  (id:S*M=x^4) :
  S*L κ S+S.derivative^2=0:=by
 have a:=congrArg (L κ) id
 have b:=congrArg derivative id
 have d:L κ (x^4)=0:=by rw[L,hasse2_fourth,derivative_fourth,mul_zero,zero_add]
 rw[delta_product,flat,mul_zero,zero_add,d] at a
 rw[derivative_mul,derivative_fourth] at b
 apply mul_right_cancel₀ mn
 linear_combination S*a+S.derivative*b-S*S.derivative*M.derivative*CharTwo.two_eq_zero (R:=K[X])
theorem double_support (κ A P:K[X]) (an:A≠0)
  (cop:IsCoprime A A.derivative)
  (id:A*P*L κ (A*P)+(A*P).derivative^2=0) :
  A^2∣P:=by
 have sf:Squarefree A:=by
  intro x h
  obtain ⟨y,e⟩:=h
  apply cop.isUnit_of_dvd'
  ·exact ⟨x*y,by rw[e];ring⟩
  ·refine ⟨x*y.derivative,?_⟩
   rw[show A=x^2*y by rw[e];ring,derivative_mul,derivative_square]
   ring
 have d:A∣(A*P).derivative^2:=by
  refine ⟨P*L κ (A*P),?_⟩
  linear_combination id-A*P*L κ (A*P)*CharTwo.two_eq_zero (R:=K[X])
 have d1:=(sf.dvd_pow_iff_dvd (by decide:2≠0)).mp d
 rw[derivative_mul] at d1
 have ap:A∣P:=cop.dvd_of_dvd_mul_left ((dvd_add_left (dvd_mul_right A _)).mp d1)
 obtain ⟨Q,e⟩:=ap
 rw[e,show A*(A*Q)=A^2*Q by ring,delta_product,derivative_square,
  zero_mul,add_zero,derivative_mul,derivative_square,zero_mul,zero_add,
  show L κ (A^2)=A.derivative^2 by rw[L,hasse2_square,derivative_square,mul_zero,add_zero]] at id
 have h:(A.derivative*Q)^2=A*(A*(Q*L κ Q+Q.derivative^2)):=by
  apply mul_left_cancel₀ (pow_ne_zero 2 an)
  linear_combination id-A^4*(Q*L κ Q+Q.derivative^2)*CharTwo.two_eq_zero (R:=K[X])
 have aq:=(sf.dvd_pow_iff_dvd (by decide:2≠0)).mp (show A∣(A.derivative*Q)^2 from ⟨_,h⟩)
 obtain ⟨v,vh⟩:=cop.dvd_of_dvd_mul_left aq
 exact ⟨v,by rw[e,vh];ring⟩
end
section
private theorem factorDen47 {F:Type*} [Field F] [CharP F 2] (a:F[X]) (an:a≠0) :
  ∃ c:F[X],c≠0∧c*denominator a=a:=by
 let c:=EuclideanDomain.gcd a a.derivative
 have ca:c∣a:=EuclideanDomain.gcd_dvd_left _ _
 have cn:c≠0:=by intro n;rw[n] at ca;exact an (zero_dvd_iff.mp ca)
 exact ⟨c,cn,EuclideanDomain.mul_div_cancel' cn ca⟩
private theorem trim_square63 (A l x:K[X]) (dn:A≠0)
  (cop:IsCoprime A A.derivative) (d:A^2∣x*l^3):A^2∣x*l^2:=by
 have sf:Squarefree A:=by
  intro x h
  obtain ⟨y,e⟩:=h
  apply cop.isUnit_of_dvd'
  ·exact ⟨x*y,by rw[e];ring⟩
  ·refine ⟨x*y.derivative,?_⟩
   rw[show A=x^2*y by rw[e];ring,derivative_mul,derivative_square]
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
  (wide:DegreeGap67 a b l A)
  (f:c*A=a) (cop:IsCoprime A A.derivative) (d:A^2∣c*b*l^3) :
  False:=by
 have d₂:=trim_square63 A l (c*b) dn cop d
 have deg:=natDegree_le_of_dvd d₂ (mul_ne_zero (mul_ne_zero cn bn) (pow_ne_zero _ ln))
 rw[natDegree_pow,natDegree_mul (mul_ne_zero cn bn) (pow_ne_zero _ ln),
   natDegree_mul cn bn,natDegree_pow] at deg
 have dc:=congrArg natDegree f
 rw[natDegree_mul cn dn] at dc
 rcases wide with gap|⟨E,en,⟨q,hq⟩,gap⟩
 ·omega
 -- After one trimming we can multiply by E, remove the low-site
 -- factor from b E and trim again, keeping just two powers of l.
 have qn:q≠0:=right_ne_zero_of_mul (show l*q≠0 by rw[←hq];exact mul_ne_zero bn en)
 have step:A^2∣c*q*l^3:=by
  rw[show c*q*l^3=c*b*l^2*E by linear_combination -(c*l^2)*hq]
  exact dvd_mul_of_dvd_left d₂ _
 have pay:=trim_square63 A l (c*q) dn cop step
 have cost:=natDegree_le_of_dvd pay (mul_ne_zero (mul_ne_zero cn qn) (pow_ne_zero _ ln))
 rw[natDegree_pow,natDegree_mul (mul_ne_zero cn qn) (pow_ne_zero _ ln),natDegree_mul cn qn,natDegree_pow] at cost
 have e:=congrArg natDegree hq
 rw[natDegree_mul bn en,natDegree_mul ln qn] at e
 omega
private theorem prod_aux47 (a d c b l r M:K[X])
  (f:c*d=a) (e:a*b*M=l*(r^2)^2) :
  d*(c*b*l^3)*M=(l*r)^4:=by
 linear_combination l^3*e+b*l^3*M*f
theorem wide_zero47 (κ a b l Q R:K[X]) (kd:κ.natDegree≤0)
  (an:a≠0) (bn:b≠0) (ln:l≠0) (flat:R.derivative=0)
  (eq:a*b*L κ Q=l*R^2)
  (wide:DegreeGap67 a b l (denominator a)) :
  L κ Q=0:=by
 by_contra mn
 obtain ⟨r,re⟩:=(derivative_eq_zero_iff_sq _).mp flat
 obtain ⟨c,cn,f⟩:=factorDen47 a an
 have dn:=(denominator_nonzero_and_relation _ an).1
 rw[re] at eq
 have prod:=prod_aux47 a (denominator a) c b l r (L κ Q) f eq
 have e:=inverse_delta κ (denominator a*(c*b*l^3)) (L κ Q) (l*r) mn (LL_zero κ Q kd) prod
 have d:=double_support κ (denominator a) (c*b*l^3) dn (reduced_coprime a an) e
 exact wide_deg a b l c _ cn dn bn ln wide f (reduced_coprime a an) d
theorem wide_op47 (κ a b l:K[X])
  (an:a≠0) (bn:b≠0) (ln:l≠0)
  (wide:DegreeGap67 a b l (denominator a)) :
  op a κ (l*b^3)≠0:=by
 intro hn
 have flat:L κ (a^3*(l*b^3))=0:=by
  have e:L κ (a^3*(l*b^3))=a*op a κ (l*b^3):=by
   unfold L op
   rw[show a^3=a^2*a by ring]
   simp only[hasse2_mul,hasse2_square,derivative_mul,derivative_square,zero_mul,zero_add]
   ring
  rw[e,hn,mul_zero]
 obtain ⟨c,cn,f⟩:=factorDen47 a an
 have dn:=(denominator_nonzero_and_relation _ an).1
 have prod:denominator a*(c*b*l^3)*(a^3*(l*b^3))=(a*b*l)^4:=by
  calc
   _=(c*denominator a)*a^3*b^4*l^4:=by ring
   _=_:=by rw[f];ring
 have mn:=mul_ne_zero (pow_ne_zero 3 an) (mul_ne_zero ln (pow_ne_zero 3 bn))
 have e:=inverse_delta κ _ _ _ mn flat prod
 exact wide_deg a b l c _ cn dn bn ln wide f (reduced_coprime a an)
  (double_support κ (denominator a) (c*b*l^3) dn (reduced_coprime a an) e)
namespace Square
variable {s} (g:s.Square) (r:f.Rich)
theorem zero_label (w:f.Wide) (z:K) (hz:z∈S) (bn:f.b z≠0) :
  g.Mz r z=0:=by
 have ln:r.l≠0:=by intro e; exact ndomN (by rw[←r.hl,e,mul_zero])
 obtain ⟨R,rf,_,eq⟩:=g.coeff_square r z hz
 exact wide_zero47 _ _ _ _ _ _ g.kd (f.an z hz) bn ln rf eq (g.mass.wide z hz r)
def M (i:Fin 2):=L g.κ (r.l*s.W i)
theorem m_part (z:K) :
  g.Mz r z=g.M r 0+zc47 q z^2*g.M r 1:=by
 rw[Mz,wz,part,show r.l*(s.W 0+zc47 q z^2*s.W 1)=r.l*s.W 0+(zc47 q z)^2*(r.l*s.W 1) by ring]
 unfold M L
 simp only[map_add,hasse2_mul,zc47_const,hasse2_square,derivative_mul,
  derivative_square,derivative_C,zero_mul,zero_add,zero_pow (by decide:2≠0)]
 ring
theorem zero_both (w:f.Wide) (hq:q=1∨q=2)
  {x y:K} (hx:x∈S) (hy:y∈S) (bx:f.b x≠0) (byy:f.b y≠0) (ne:x≠y) :
  ∀i,g.M r i=0:=by
 have X₀:=g.zero_label r w x hx bx
 have Y₀:=g.zero_label r w y hy byy
 rw[g.m_part] at X₀ Y₀
 have h:(zc47 q x-zc47 q y)^2*g.M r 1=0:=by
  linear_combination X₀-Y₀+(zc47 q y^2-zc47 q x*zc47 q y)*g.M r 1*CharTwo.two_eq_zero (R:=K[X])
 have e:=(mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 (zc47_unit hq ne).ne_zero)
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
 obtain ⟨md,mn,_⟩:=locator_structure
 choose A B eq using fun i => polynomial_fourth_components _ _ g.κ _ mn md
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
 rw[←d2,natDegree_mul ndomN (pow_ne_zero _ bn),locator_degree,natDegree_pow,natDegree_pow] at low
 have d1:A^4=W+Ndom*B^4:=by
  rw[e,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have hi:=natDegree_add_le W (Ndom*B^4)
 rw[←d1,natDegree_pow,natDegree_mul ndomN (pow_ne_zero _ bn),locator_degree,natDegree_pow] at hi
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
  rw[wz,derivative_add,derivative_mul,derivative_fourth,mul_zero,add_zero,
    derivative_mul,derivative_square,zero_mul,zero_add,
    derivative_add,derivative_fourth,zero_add,derivative_mul (f:=Ndom),
    derivative_fourth,mul_zero,add_zero] at e
  have eq:=p.eq i
  rw[wz] at eq
  linear_combination Ndom*e-Ndom.derivative*eq -
   Ndom*g.t^2*(r.l*s.v i).derivative*CharTwo.two_eq_zero (R:=K[X])
 have dn:IsUnit Ndom.derivative:=by
  rw[locator_structure.1,isUnit_C,isUnit_iff_ne_zero]
  exact locator_structure.2.1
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
  2*2097152+4*(p.A i).natDegree≤2*g.t.natDegree+5575606:=by
 have E:=g.wp r i
 rw[p.eq,show Ndom^3*(p.A i^4+Ndom*p.B i^4)=
   (Ndom^2*Ndom)*p.A i^4+(Ndom*p.B i)^4 by ring] at E
 have e:=congrArg derivative E
 rw[derivative_add,derivative_fourth,add_zero,derivative_mul,derivative_fourth,mul_zero,
  add_zero,derivative_mul,derivative_square,zero_mul,zero_add,derivative_add,
  derivative_fourth,zero_add,locator_structure.1] at e
 have n:=C_ne_zero.mpr locator_structure.2.1
 have d:=congrArg natDegree e
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ ndomN) n) (pow_ne_zero _ an),
  natDegree_mul (pow_ne_zero _ ndomN) n,natDegree_pow,natDegree_pow,
  natDegree_C,locator_degree] at d
 have h:=natDegree_derivative_le (g.t^2*r.l^4*s.V i)
 have a:=natDegree_mul_le (p:=g.t^2*r.l^4) (q:=s.V i)
 have b:=natDegree_mul_le (p:=g.t^2) (q:=r.l^4)
 rw[natDegree_pow,natDegree_pow] at b
 have c:=rl60 r
 have v:=g.mass.vd i
 omega
theorem degree_B (i:Fin 2) (bn:p.B i≠0) :
  4*(p.B i).natDegree+715850≤2*g.t.natDegree:=by
 have wd:(r.l*s.W i).natDegree≤721516:=by
  have:=g.W60 r i
  exact natDegree_mul_le.trans (by omega)
 have h:=ab_small _ _ _ (p.eq i) wd bn
 have e:=p.degree_A g i h.1
 omega
theorem weighted_degree64 (i:Fin 2):(r.l*s.W i).natDegree≤687200:=by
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
  have a:=weighted_degree64 g (r:=r) x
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
  rw[hasse2_square,h,zero_pow (by decide:2≠0)]
 rw[op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
   op_add,op_mul_flat _ _ _ _ (derivative_square _) (sq _ jf),
   op_mul_flat _ _ _ _ (derivative_square _) (sq _ flat),op_add,
   op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
   op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
   op_aM _ _ _ mh,op_quad _ _ _ wf,mul_zero,mul_zero,zero_add,mul_zero,add_zero] at u
 exact u
namespace Square
variable {s} (g:s.Square) (r:f.Rich)
theorem m1_equality (w:f.Wide) (z:K) (hz:z∈S) (bn:f.b z≠0) :
  (f.H*f.b z*g.t*g.nz z).derivative=g.t^2*r.M1 z:=by
 obtain ⟨R,_,main,eq⟩:=g.coeff_square r z hz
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
def twist (z:K) (σ:KerD45Syzygy D):=f.H*f.b z*g.t*(σ.R*g.t+delta σ*g.nz z)
theorem twist_flat (w:f.Wide) (z:K) (hz:z∈S) (bn:f.b z≠0)
  (σ:KerD45Syzygy D) (b:f.H*f.b z=D.gj 1)
  (m1:r.M1 z=Mi D 1):(g.twist z σ).derivative=0:=by
 have e:=g.m1_equality r w z hz bn
 rw[m1] at e
 have e':(f.H*f.b z*σ.R).derivative=delta σ*Mi D 1:=by
  rw[b]
  exact syzygy_derivative σ 1
 rw[twist,show f.H*f.b z*g.t*(σ.R*g.t+delta σ*g.nz z)=
   g.t^2*(f.H*f.b z*σ.R)+delta σ*(f.H*f.b z*g.t*g.nz z) by ring,
   derivative_add,derivative_mul,derivative_square,zero_mul,zero_add,e',
   derivative_mul (f:=delta σ),show (delta σ).derivative=0 from derivative_comp_square _,
   zero_mul,zero_add,e]
 linear_combination g.t^2*delta σ*Mi D 1*CharTwo.two_eq_zero (R:=K[X])
theorem op_eq (w:f.Wide) (z:K) (hz:z∈S) (bn:f.b z≠0)
  (σ:KerD45Syzygy D) (a:f.a z=D.gj 2) (b:f.H*f.b z=D.gj 1)
  (c:f.c z=D.gj 0) (m1:r.M1 z=Mi D 1) :
  (f.b z*g.t)^4*OpSite σ g.κ=(g.twist z σ)^2*op (f.a z) g.κ (r.l*f.b z^3):=by
 have h:=shift_op g.κ (f.a z) (f.b z) (f.c z) f.H r.l g.t (g.nz z) (s.wz z) σ.R
  (delta σ) (derivative_comp_square _) (by rw[r.hl];exact g.mh)
  (g.zero_label r w z hz bn) (g.row_actual z hz) (g.twist_flat r w z hz bn σ b m1)
 unfold OpSite
 rw[←a,←b,←c,←r.hl]
 exact h
end Square
end
namespace Square
variable {s} (g:s.Square) (r:f.Rich)
theorem plane_eq (w:f.Wide) (z:K) (hz:z∈S) (bn:f.b z≠0)
  (σ:KerD45Syzygy D) (a:f.a z=D.gj 2) (b:f.H*f.b z=D.gj 1)
  (c:f.c z=D.gj 0) (m1:r.M1 z=Mi D 1) (op:OpSite σ g.κ=0) :
  σ.R*g.t=delta σ*g.nz z:=by
 have ln:r.l≠0:=by intro e; exact ndomN (by rw[←r.hl,e,mul_zero])
 have no:=wide_op47 g.κ _ _ _ (f.an z hz) bn ln (g.mass.wide z hz r)
 have e:=g.op_eq r w z hz bn σ a b c m1
 rw[op,mul_zero] at e
 have j:=sq_eq_zero_iff.mp ((mul_eq_zero.mp e.symm).resolve_right no)
 have d:=(mul_eq_zero.mp j).resolve_left (mul_ne_zero (mul_ne_zero f.hn bn) g.tn)
 exact (eq_neg_of_add_eq_zero_left d).trans (CharTwo.neg_eq _)
theorem row_actual_v (z:K) (hz:z∈S) :
  f.a z*part s.V (C (z^q)^4)+f.H*f.b z*(g.nz z)^2=g.t^2*f.c z:=by
 have e:=(s.eq_row z hz).1
 rw[g.dn,g.nz_sq] at e
 exact e
end Square
section
open AlphaTerminalLog6430
section
local notation "E" => FractionRing K[X]
theorem clear_normal47 (S:KerD45Syzygy D)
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
 have dnδ:δ≠0:=fun h => S.hp ((comp_X_sq_eq_zero_iff _).mp h)
 have dnDr:=nonZeroDivisors.ne_zero drn
 have dnDt:=nonZeroDivisors.ne_zero dtn
 have dn:d≠0:=mul_ne_zero (mul_ne_zero dnδ dnDr) dnDt
 have dn':=nz d dn
 have δn':=nz δ dnδ
 have Drn':=nz Dr dnDr
 have Dtn':=nz Dt dnDt
 have an':=nz a D.g2_ne_zero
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
  rw[(mapped_native_contact_forms S).1,hv,hR,hT] at normal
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
 have flat:hasseDeriv 2 (δ^2)=0:=by rw[hasse2_square,show δ.derivative=0 from derivative_comp_square _];simp
 have op1:op a κ (a*1)=0:=op_aM _ _ _ (by simpa using hasse2_fourth (1:K[X]))
 have dnQ:=mul_ne_zero dnDr dnDt
 rw[op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
   op_add,op_mul_flat _ _ _ _ (derivative_square _) flat,
   op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),op_aM _ _ _ mh,
   mul_zero,add_zero,op_add,
   op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
   op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
   op_aM _ _ _ mh,op1,mul_zero,mul_zero,zero_add] at kill
 exact (mul_eq_zero.mp ((mul_eq_zero.mp kill).resolve_left (pow_ne_zero _ dnQ))).resolve_left (pow_ne_zero _ dnδ)
end
section
theorem fourth_inj47 {F:Type*} [Field F] [CharP F 2] {a b:F} (h:a^4=b^4):a=b:=by
 have E:(a+b)^4=0:=by
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,show (2:ℕ)^2=4 from rfl,h,CharTwo.add_self_eq_zero]
 have z:a+b=0:=by by_contra n;exact pow_ne_zero 4 n E
 exact (eq_neg_of_add_eq_zero_left z).trans (CharTwo.neg_eq _)
theorem polar_inj47 (a b c d:RatK)
  (e:a^4+planeMap Ndom*b^4=c^4+planeMap Ndom*d^4) :
  a=c∧b=d:=by
 have eq:=congrArg rationalDerivative e
 have flat (t:RatK):rationalDerivative (t^4)=0:=by
  change rationalDerivative (t^(2*2))=0
  rw[pow_mul,rationalDerivative_square]
 rw[rationalDerivative_add,rationalDerivative_add,flat,flat,rationalDerivative_mul,
   rationalDerivative_mul,flat,flat,mul_zero,add_zero,add_zero,
   zero_add,zero_add,rationalDerivative_algebraMap,locator_structure.1] at eq
 have n:planeMap (C (Ndom.coeff 1))≠0:=plane_ne (C_ne_zero.mpr locator_structure.2.1)
 have f:=mul_left_cancel₀ n eq
 exact ⟨fourth_inj47 (add_right_cancel (by rw[f] at e;exact e)),fourth_inj47 f⟩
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
  (σ:KerD45Syzygy D) (a:f.a z=D.gj 2) (b:f.H*f.b z=D.gj 1)
  (c:f.c z=D.gj 0) (m1:r.M1 z=Mi D 1) (v:GRecord47 σ) :
  planeMap (r.l*s.wz z) =
    (planeMap (g.t*r.l)*v.R)^4+planeMap Ndom*(planeMap (g.t*r.l)*v.T)^4:=by
 have normal:=v.input.norm
 have pn:=clear_normal47 σ g.κ g.mh _ _ normal
 have e:=g.plane_eq r w z hz bn σ a b c m1 pn
 have dn:delta σ≠0:=fun h => σ.hp ((comp_X_sq_eq_zero_iff _).mp h)
 have vn:planeValue σ=planeMap (g.nz z)/planeMap g.t:=by
  change planeMap σ.R/planeMap (delta σ)=_
  apply (div_eq_div_iff (plane_ne dn) (plane_ne g.tn)).mpr
  rw[←map_mul,e,mul_comm,map_mul]
 rw[(mapped_native_contact_forms σ).1,vn] at normal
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
 rows:∀z∈S,∃D:KerD45Data,∃σ:KerD45Syzygy D,∃v:GRecord47 σ,
   cost D=κ∧f.a z=D.gj 2∧f.H*f.b z=D.gj 1∧f.c z=D.gj 0∧r.l.natDegree=D.n0+D.n1∧f.roots52.natDegree=D.n3 ∧
   planeMap (p.aa z)=planeMap (g.t*r.l)*v.R ∧
   planeMap (p.bb z)=planeMap (g.t*r.l)*v.T
theorem prepared (wide:f.Wide) (h:f.GHard47) (hq:q=1∨q=2) (hs:2≤ S.card) :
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
 obtain ⟨v⟩:=grecord47 inp
 have n:=g.normalized r wide z hz (bn z hz) σ a b c m v
 rw[p.split_w,map_add,map_pow,map_mul,map_pow] at n
 exact ⟨D,σ,v,ke,a,b,c,ld,n3,polar_inj47 _ _ _ _ n⟩
namespace Prepared
variable {g r} (l:g.Prepared r)
theorem ln:r.l≠0:=by intro z; exact ndomN (by rw[←r.hl,z,mul_zero])
include l
def cap:=l.κ+r.l.natDegree
theorem limits (z:K) (hz:z∈S) :
  (f.a z).natDegree≤ l.cap∧(f.b z).natDegree≤ l.cap:=by
 obtain ⟨D,σ,v,ke,a,b,_,ld,_⟩:=l.rows z hz
 have hn:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn (ln (r:=r)),locator_degree] at hn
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
theorem ratio (z:K) {D:KerD45Data} {σ:KerD45Syzygy D} (v:GRecord47 σ)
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
theorem basis (z:K) (hz:z∈S) {D:KerD45Data} {σ:KerD45Syzygy D} (v:GRecord47 σ)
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
  apply (v.A.second_G_reduced v.B).symm.dvd_of_dvd_mul_right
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
def peak49 (f:Family47 S q):ℕ:=S.sup fun z => (f.a z).natDegree-(denominator (f.a z)).natDegree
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
  2*(part m (C (z^q))).natDegree≤154000+2*g.t.natDegree ∧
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
theorem ybound:j.ys.natDegree≤162244:=by
 obtain ⟨_,_,cap,_⟩:=j.volume
 have td:=g.tt60
 unfold ys
 omega
theorem rescale (z:K) (hz:z∈S) {D:KerD45Data} {σ:KerD45Syzygy D} (v:GRecord47 σ)
  (a:planeMap (l.p.aa z)=planeMap (g.t*r.l)*v.R)
  (b:planeMap (l.p.bb z)=planeMap (g.t*r.l)*v.T) :
  ∃P:K[X],P≠0∧j.G=v.A.secondG v.B*P∧j.e=v.B.den*P ∧
    planeMap (P*j.mz z)=planeMap (g.t*r.l)*v.data.direction:=by
 have rel:=l.ratio z v a b
 rw[j.az,j.bz,mul_right_comm,mul_right_comm j.e] at rel
 have n:=j.mz_ne z hz
 have eq:=mul_right_cancel₀ n rel
 have dv:v.B.den∣j.e:=by
  apply (v.A.second_G_reduced v.B).symm.dvd_of_dvd_mul_right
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
private theorem den49_le {F:Type*} [Field F] [CharP F 2] (a:F[X]) (an:a≠0) :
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
  (v.A.second_G_degree v.B v.input.bn v.input.width).2
 have aa:l.p.aa z=G*t:=by unfold Parts.aa t part; rw[ma,ma]; unfold G;ring
 have bb:l.p.bb z=e*t:=by unfold Parts.bb t part; rw[mb,mb]; unfold e;ring
 have tn:t≠0:=by intro h; exact l.bbn z hz (by rw[bb,h,mul_zero])
 have ye:G^4+Ndom*e^4=(C v.A.gamma)^4*alphaY (C v.A.eta) v.B.num e:=by
  have d:Ndom*e^4=(C v.A.gamma)^4*alphaY (C v.A.eta) v.B.num e+G^4:=v.B.locator
  rw[d,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 have cy:=pow_ne_zero 4 (C_ne_zero.mpr v.A.gamma_ne)
 have yn:=(alphaY_separable (c:=C v.A.eta) v.B.coprime).ne_zero
 have nt:G^4+Ndom*e^4≠0:=by rw[ye];exact mul_ne_zero cy yn
 refine ⟨⟨G,e,m,md,ma,mb,gn,en,gd,nt,z,hz,?_⟩⟩
 have deg:=congrArg spatialDegree a
 have ln:=Prepared.ln (r:=r)
 rw[spatialDegree_mul (plane_ne (mul_ne_zero g.tn ln)) v.data.R_ne,
   spatialDegree_algebraMap,spatialDegree_algebraMap,aa,natDegree_mul gn tn,
   natDegree_mul g.tn ln,gd,ld] at deg
 rw[ye,natDegree_mul cy yn,natDegree_pow,natDegree_C]
 have v0:=v.volume
 have v1:=v.joint
 have dd:=den49_le (D.gj 2) D.g2_ne_zero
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
end Span47
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R BetaKernel.Table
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
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
noncomputable def lift47:K[X] →+* EL:=(extend (algebraMap K L)).comp planeMap
theorem lift47_inj:Function.Injective lift47 :=
 (ext).injective.comp (IsFractionRing.injective K[X] E)
theorem lift47_ne {p:K[X]} (pn:p≠0):lift47 p≠0:=by
 intro t
 exact pn (lift47_inj (t.trans (map_zero lift47).symm))
theorem lift47_degree (p:K[X]) (pn:p≠0) :
  spatialDegree (lift47 p)=(p.natDegree:ℤ):=by
 change spatialDegree (ext (planeMap p))=_
 rw[spatialDegree_extend _ _ (plane_ne pn),spatialDegree_algebraMap]
theorem lift47_ord (x:L) (p:K[X]) :
  ord x (lift47 p)=(rootMultiplicity x (p.map (algebraMap K L)):ℤ):=by
 change ord x (ext (planeMap p))=_
 rw[extend_algebraMap,ord_algebraMap]
theorem Profit47.mult {P:EL} {F G:K[X]} (p:Profit47 F P)
  (fn:F≠0) (gn:G≠0):Profit47 (F*G) P:=by
 refine ⟨p.1,?_⟩
 intro n
 obtain ⟨A,h⟩:=p.2 n
 refine ⟨A,fun S hs => (h S hs).trans_le (Finset.sum_le_sum ?_)⟩
 intro x _
 unfold score47
 have a:ord x (lift47 (F*G))=0 → ord x (lift47 F)=0:=by
  rw[map_mul,ord_mul x (lift47_ne fn) (lift47_ne gn),lift47_ord,lift47_ord]
  omega
 change (if ord x (lift47 F)=0 then _ else _)≤(if ord x (lift47 (F*G))=0 then _ else _)
 split_ifs with h1 h2 h3
 ·exact le_rfl
 ·exact (neg_nonpos.mpr (abs_nonneg _)).trans (le_max_left _ _)
 ·exact (h1 (a h3)).elim
 ·exact le_rfl
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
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
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
def roots47 (p:K[X]):Finset L₀:=(p.map ι₀).roots.toFinset
theorem roots47_count (p:K[X]):(roots47 p).card≤ p.natDegree:=by
 apply (Multiset.toFinset_card_le _).trans
 exact (card_roots' _).trans (natDegree_map ι₀).le
namespace Param47
variable {u:K→ K[X]} {i:ℕ} {T:Finset K}
theorem select_nonzero (hu:Param47 S i u) (sub:T⊆S) (n:∃z∈S,u z≠0) :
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
theorem select_degree (hu:Param47 S i u) (sub:T⊆S) (ne:T.Nonempty) :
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
theorem select_roots (hu:Param47 S i u) (sub:T⊆S) (ne:T.Nonempty)
  (n:∀z∈T,u z≠0) (p:K[X]) :
  ∃ U⊆T,T.card≤ U.card+p.natDegree*i∧∀z∈U,∀w∈U,∀x∈roots47 p,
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
 let A:=(roots47 p).biUnion V
 have cap:A.card≤ p.natDegree*i:=by
  apply Finset.card_biUnion_le.trans
  have b:=Finset.sum_le_card_nsmul (roots47 p) (fun x=>(V x).card) i (fun x _ => bd x)
  exact b.trans (Nat.mul_le_mul_right _ (roots47_count p))
 have eq (w:K) (hw:w∈T\A) (x:L₀) (hx:x∈roots47 p):d x w=d x (h x):=by
  obtain ⟨hw,hn⟩:=Finset.mem_sdiff.mp hw
  exact le_antisymm (le_of_not_gt (fun t => hn (Finset.mem_biUnion.mpr
   ⟨x,hx,Finset.mem_filter.mpr ⟨hw,t⟩⟩))) (hmin x w hw)
 exact ⟨T\A,Finset.sdiff_subset,Finset.card_le_card_sdiff_add_card.trans
  (Nat.add_le_add_left cap _),fun z hz w hw x hx => (eq z hz x hx).trans (eq w hw x hx).symm⟩
end Param47
end Span47
end
end Family47
end
section
set_option maxHeartbeats 350000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
open AlphaTerminalLog6430
namespace Square.Frame
local notation "L₀" => AlgebraicClosure K
local notation "EL" => FractionRing L₀[X]
variable {s} {g:s.Square} {r:f.Rich} {l:g.Prepared r} (j:Frame l)
def num (z:K):=qnum47 (f.a z) (f.H*f.b z) j.G j.e f.H g.t (j.mz z)
def den (z:K):=qden47 (f.a z) (f.H*f.b z) j.G j.e g.t
def pi (z:K):EL:=AlphaTerminalLog6430.lift47 (j.num z)/AlphaTerminalLog6430.lift47 (j.den z)
theorem weight (z:K) (hz:z∈S) :
  j.den z≠0∧Profit47 j.G (j.pi z)∧∃v:RatK,planeMap (j.num z)=v^4*planeMap (j.den z):=by
 obtain ⟨D,σ,v,_,ha,hb,_,_,_,a,b⟩:=l.rows z hz
 obtain ⟨P,pn,g0,e0,pm⟩:=j.rescale z hz v a b
 have wh:=qnum47_weight v.data v.input pn g0 e0 r.hl g.tn pm
 rw[←ha,←hb] at wh
 have dn:j.den z≠0:=wh.1
 have pe:j.pi z=(rho v.data)^4 :=
  (div_eq_iff (lift47_ne dn)).mpr wh.2
 refine ⟨dn,?_,?_⟩
 ·rw[pe,g0]
  exact (g_score47 v.data v.input v.variation).mult v.data.secondG_ne pn
 ·have eq:=wh.2
  rw[rho_native47,←map_pow,←map_mul] at eq
  exact ⟨_,(extend (algebraMap K L₀)).injective eq⟩
theorem num_ne (z:K) (hz:z∈S):j.num z≠0:=by
 intro t
 exact (j.weight z hz).2.1.1 (by rw[pi,t,map_zero,zero_div])
theorem den_ne (z:K) (hz:z∈S):j.den z≠0:=(j.weight z hz).1
theorem param (h:f.GHard47) (hq:q=1∨q=2) :
  Param47 S 344 j.num∧Param47 S 344 j.den:=by
 have a:=h.1
 have b:=h.2.1
 have m:Param47 S q j.mz:=by
  have d:=(Param47.const (S:=S) (j.m 0)).add
    ((Param47.scalar q).mul (Param47.const (j.m 1)))
  rw[Nat.add_zero,Nat.zero_max] at d
  exact d
 have dx:=(a.mul b).deriv
 have d:=(((Param47.const (j.e^4)).mul dx).mul (Param47.const (Ndom^2))).add
    ((Param47.const (j.G^4)).mul ((a.mul b).mul (Param47.const Ndom)).deriv)
 have dn:=(d.pow 2).mul (Param47.const (g.t^4))
 have nw:=((((Param47.const ((C (Ndom.coeff 1))^2)).mul (a.pow 4)).mul
   (Param47.const (j.G^8))).mul (Param47.const (f.H^4))).mul (m.pow 4)
 have nr:=((dx.mul d).mul (Param47.const (Ndom^2))).mul (Param47.const (g.t^4))
 have nn:=(Param47.const (j.e^4)).mul (nw.add nr)
 exact ⟨nn.mono (by omega),dn.mono (by decide)⟩
end Square.Frame
end Span47
end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitGroupOfFourthGQuot47

section UnitGroupOfFourthGClose47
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
set_option maxHeartbeats 350000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
open AlphaTerminalLog6430
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
theorem ord_cell47 {a b:K[X]} {x:L₀}
  (eq:rootMultiplicity x (a.map ι₀)=rootMultiplicity x (b.map ι₀)):
  ord x (AlphaTerminalLog6430.lift47 a)=ord x (AlphaTerminalLog6430.lift47 b):=by
 rw[lift47_ord,lift47_ord,eq]
theorem cross47 {P Q:K→K[X]} {G:K[X]}
  (hs:10000000000≤ S.card) (gd:G.natDegree≤714480)
  (pn: ∀z∈S,P z≠0) (qn: ∀z∈S,Q z≠0)
  (par:Param47 S 344 P) (qar:Param47 S 344 Q)
  (pr: ∀z∈S,Profit47 G (AlphaTerminalLog6430.lift47 (P z)/AlphaTerminalLog6430.lift47 (Q z))):
  ∃ U⊆S,9000000000≤ U.card∧∀z∈U,∀w∈U,P z*Q w=P w*Q z:=by
 by_cases n: ∃z∈S,P z+Q z≠0
 swap
 ·push Not at n
  refine ⟨S,Finset.Subset.rfl,by omega,?_⟩
  intro z hz w hw
  have e (x:K) (h:x∈S):P x=Q x:=add_right_cancel ((n x h).trans (CharTwo.add_self_eq_zero _).symm)
  rw[e z hz,e w hw,mul_comm]
 have sum:Param47 S 344 (fun z=>P z+Q z):=par.add qar
 obtain ⟨A,asub,ad,an⟩:=sum.select_nonzero (T:=S) Finset.Subset.rfl n
 obtain ⟨B,ba,bd,be⟩:=par.select_degree asub (Finset.card_pos.mp (by omega))
 have bs:=ba.trans asub
 obtain ⟨D,db,dd,de⟩:=qar.select_degree bs (Finset.card_pos.mp (by omega))
 have ds:=db.trans bs
 obtain ⟨E,ed,eh,ep⟩:=par.select_roots ds (Finset.card_pos.mp (by omega)) (fun z h=>pn z (ds h)) G
 have es:=ed.trans ds
 obtain ⟨F,fe,fh,fq⟩:=qar.select_roots es (Finset.card_pos.mp (by omega)) (fun z h=>qn z (es h)) G
 have fa:=fe.trans (ed.trans (db.trans ba))
 obtain ⟨U,uf,uh,us⟩:=sum.select_roots (fa.trans asub) (Finset.card_pos.mp (by omega))
  (fun z h=>an z (fa h)) G
 have ua:=uf.trans fa
 have sub:=ua.trans asub
 have ue:=uf.trans fe
 have ud:=ue.trans ed
 have ub:=ud.trans db
 refine ⟨U,sub,by omega,?_⟩
 have plus (z:K) (hz:z∈U):AlphaTerminalLog6430.lift47 (P z)/AlphaTerminalLog6430.lift47 (Q z)+1=AlphaTerminalLog6430.lift47 (P z+Q z)/AlphaTerminalLog6430.lift47 (Q z):=by
  rw[map_add,add_div,div_self (lift47_ne (qn z (sub hz)))]
 have non (z:K) (hz:z∈U):AlphaTerminalLog6430.lift47 (P z)/AlphaTerminalLog6430.lift47 (Q z)+1≠0:=by
  rw[plus z hz]
  exact div_ne_zero (lift47_ne (an z (ua hz))) (lift47_ne (qn z (sub hz)))
 intro z hz w hw
 have pz:=pn z (sub hz)
 have qz:=qn z (sub hz)
 have pw:=pn w (sub hw)
 have qw:=qn w (sub hw)
 apply lift47_inj
 rw[map_mul,map_mul]
 apply (div_eq_div_iff (lift47_ne qz) (lift47_ne qw)).mp
 apply g_equal47 (pr z (sub hz)) (pr w (sub hw))
 ·rw[spatialDegree_div (lift47_ne pz) (lift47_ne qz),
    spatialDegree_div (lift47_ne pw) (lift47_ne qw),lift47_degree _ pz,lift47_degree _ qz,
    lift47_degree _ pw,lift47_degree _ qw,be z (ub hz) w (ub hw),de z (ud hz) w (ud hw)]
 ·exact iff_of_false (non z hz) (non w hw)
 ·intro x nx
  change ord x (AlphaTerminalLog6430.lift47 G)≠0 at nx
  have rx:x∈roots47 G:=by
   apply Multiset.mem_toFinset.mpr
   by_contra notin
   apply nx
   rw[lift47_ord,←count_roots,Multiset.count_eq_zero.mpr notin,Int.natCast_zero]
  rw[plus z hz,plus w hw,ord_div _ (lift47_ne pz) (lift47_ne qz),
    ord_div _ (lift47_ne pw) (lift47_ne qw),ord_div _ (lift47_ne (an z (ua hz))) (lift47_ne qz),
    ord_div _ (lift47_ne (an w (ua hw))) (lift47_ne qw),
    ord_cell47 (ep z (ue hz) w (ue hw) x rx),ord_cell47 (fq z (uf hz) w (uf hw) x rx),
    ord_cell47 (us z hz w hw x rx)]
  exact ⟨rfl,rfl⟩
end Span47
end
end Family47
end
section
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
open AlphaTerminalLog6430
namespace Square.Frame
local notation "L₀" => AlgebraicClosure K
local notation "EL" => FractionRing L₀[X]
variable {s} {g:s.Square} {r:f.Rich} {l:g.Prepared r} (j:Frame l)
private theorem scaled_fourth47 {p q:K[X]} {v:RatK}
  (eq:planeMap p=v^4*planeMap q):
  ∃a b:K[X],b≠0∧p*b^4=a^4*q:=by
 obtain ⟨a,b,n,vb⟩:=IsFractionRing.div_surjective K[X] v
 have bn:=nonZeroDivisors.ne_zero n
 refine ⟨a,b,bn,?_⟩
 apply IsFractionRing.injective K[X] RatK
 change planeMap _=planeMap _
 change planeMap a/planeMap b=v at vb
 rw[map_mul,map_mul,map_pow,map_pow,eq,←vb,div_pow]
 field_simp[plane_ne bn]
private theorem weighted_ne47 {G e p q:K[X]} {v:RatK}
  (gn:G≠0) (en:e≠0) (qn:q≠0) (eq:planeMap p=v^4*planeMap q):
  (G^4+Ndom*e^4)*p+Ndom*e^4*q≠0:=by
 obtain ⟨a,b,bn,f⟩:=scaled_fourth47 eq
 intro u
 have y:G^4*a^4+Ndom*e^4*(a^4+b^4)=0:=by
  apply mul_right_cancel₀ qn
  rw[zero_mul]
  linear_combination b^4*u-(G^4+Ndom*e^4)*f
 have d:=congrArg derivative y
 simp only[derivative_add,derivative_mul,derivative_fourth,zero_mul,mul_zero,
  zero_add,add_zero,derivative_zero] at d
 have dn:Ndom.derivative≠0:=by
  rw[locator_structure.1];exact C_ne_zero.mpr locator_structure.2.1
 have h:=(mul_eq_zero.mp d).resolve_left (mul_ne_zero dn (pow_ne_zero _ en))
 rw[h,mul_zero,add_zero] at y
 have a0:=(mul_eq_zero.mp y).resolve_left (pow_ne_zero 4 gn)
 rw[a0,zero_add] at h
 exact pow_ne_zero 4 bn h
def test (w:K):=j.ys*j.num w+Ndom*j.e^4*j.den w
def fixP (w:K):=j.test w*j.ys*Ndom*f.H*g.t^4
theorem test_ne (w:K) (hw:w∈S):j.test w≠0:=by
 obtain ⟨qn,_,v,eq⟩:=j.weight w hw
 exact weighted_ne47 j.gn j.en qn eq
theorem fix_ne (w:K) (hw:w∈S):j.fixP w≠0:=by
 exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (j.test_ne w hw) j.yn)
   ndomN) f.hn) (pow_ne_zero 4 g.tn)
theorem cross (h:f.GHard47) (hq:q=1∨q=2) (hs:10000000000≤ S.card):
  ∃ U⊆S,9000000000≤ U.card∧∀z∈U,∀w∈U,j.num z*j.den w=j.num w*j.den z:=by
 have ed:=j.ed (Finset.card_pos.mp (by omega))
 have gd:=j.gd
 obtain ⟨pn,qn⟩:=j.param h hq
 exact cross47 hs (G:=j.G) (by omega) j.num_ne j.den_ne pn qn
  (fun z hz=> (j.weight z hz).2.1)
end Square.Frame
end Span47
end
end Family47
end
section
set_option maxHeartbeats 350000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
open AlphaTerminalLog6430
theorem den47_expand (a b G e:K[X]):
  den47 a b G e=Ndom*(G^4+Ndom*e^4)*(a*b).derivative+Ndom.derivative*G^4*a*b:=by
 unfold den47
 rw[derivative_mul (f:=a*b)]
 ring
private theorem scale_den47 {a d A:K[X]} (f0:d*A=a)
  (gd:d*A.derivative=a.derivative) (b G e:K[X]):
  den47 a b G e=d*den47 A b G e:=by
 rw[den47_expand,den47_expand,derivative_mul,derivative_mul]
 rw[←gd,←f0]
 ring
private theorem test_dvd47 (a b G e h t m:K[X]) {d A:K[X]}
  (f0:d*A=a) (gd:d*A.derivative=a.derivative):
  d^2*A∣(G^4+Ndom*e^4)*qnum47 a b G e h t m+Ndom*e^4*qden47 a b G e t:=by
 let y:=G^4+Ndom*e^4
 let r:=den47 a b G e
 have adj:y*(a*b).derivative*Ndom+r=Ndom.derivative*G^4*a*b:=by
  have u:r=Ndom*y*(a*b).derivative+Ndom.derivative*G^4*a*b:=den47_expand a b G e
  rw[u,←add_assoc,show y*(a*b).derivative*Ndom=Ndom*y*(a*b).derivative by ring,
   CharTwo.add_self_eq_zero,zero_add]
 let m0:=(C (Ndom.coeff 1))^2*G^8*h^4*m^4
 have fact:y*qnum47 a b G e h t m+Ndom*e^4*qden47 a b G e t=
   e^4*(y*a^4*m0+r*Ndom*t^4*(Ndom.derivative*G^4*a*b)):=by
  rw[←adj]
  unfold r m0 qnum47 qden47
  ring
 change d^2*A∣y*qnum47 a b G e h t m+Ndom*e^4*qden47 a b G e t
 rw[fact]
 have rd:r=d*den47 A b G e:=scale_den47 f0 gd _ _ _
 rw[rd,←f0]
 exact ⟨e^4*(y*d^2*A^3*m0+den47 A b G e*Ndom*t^4*(Ndom.derivative*G^4*b)),by ring⟩
private theorem test_transfer47 (a b G e h t m p q:K[X]) {d A:K[X]}
  (dn:d≠0) (f0:d*A=a) (gd:d*A.derivative=a.derivative)
  (eq:qnum47 a b G e h t m*q=p*qden47 a b G e t):
  A∣((G^4+Ndom*e^4)*p+Ndom*e^4*q)*den47 A b G e^2*t^4:=by
 obtain ⟨k,ke⟩:=test_dvd47 a b G e h t m f0 gd
 have factor:qden47 a b G e t=d^2*den47 A b G e^2*t^4:=by
  rw[qden47,scale_den47 f0 gd,mul_pow]
 refine ⟨k*q,?_⟩
 apply mul_left_cancel₀ (pow_ne_zero 2 dn)
 rw[factor] at eq ke
 linear_combination q*ke-(G^4+Ndom*e^4)*eq
theorem deflate47 {F:Type*} [Field F] [CharP F 2] (a:F[X]) (an:a≠0):
  ∃d:F[X],d≠0∧d*denominator a=a∧d*(denominator a).derivative=a.derivative:=by
 let d:=EuclideanDomain.gcd a a.derivative
 have da:d∣a:=EuclideanDomain.gcd_dvd_left _ _
 have dn:=ne_zero_of_dvd_ne_zero an da
 have f0:d*denominator a=a:=EuclideanDomain.mul_div_cancel' dn da
 obtain ⟨an0,rel⟩:=denominator_nonzero_and_relation a an
 refine ⟨d,dn,f0,?_⟩
 apply mul_left_cancel₀ an0
 calc
  _=(denominator a).derivative*(d*denominator a):=by ring
  _=_:=by rw[f0,rel]
private theorem test_last47 (A b G e t u:K[X]) (cp:IsCoprime A A.derivative)
  (tr:A∣u*den47 A b G e^2*t^4):
  A∣u*(G^4+Ndom*e^4)*Ndom*t^2*b:=by
 have sq:Squarefree A:=(show A.Separable from cp).squarefree
 let y:=G^4+Ndom*e^4
 have dv:A∣u*t^2*den47 A b G e:=by
  apply (sq.dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[show (u*t^2*den47 A b G e)^2=u*den47 A b G e^2*t^4*u by ring]
  exact dvd_mul_of_dvd_left tr _
 rw[den47_expand,derivative_mul] at dv
 apply cp.dvd_of_dvd_mul_right
 change A∣u*y*Ndom*t^2*b*A.derivative
 have tmp:A∣u*t^2*(Ndom*y*(A*b.derivative)+Ndom.derivative*G^4*A*b):=
  ⟨u*t^2*(Ndom*y*b.derivative+Ndom.derivative*G^4*b),by ring⟩
 have d0:=dvd_sub dv tmp
 rw[show u*t^2*(Ndom*(G^4+Ndom*e^4)*(A.derivative*b+A*b.derivative)+Ndom.derivative*G^4*A*b)-
     u*t^2*(Ndom*y*(A*b.derivative)+Ndom.derivative*G^4*A*b)=u*y*Ndom*t^2*b*A.derivative
   by unfold y;ring] at d0
 exact d0
theorem test_row47 (a b G e h t m p q:K[X]) (an:a≠0)
  (eq:qnum47 a b G e h t m*q=p*qden47 a b G e t):
  denominator a∣((G^4+Ndom*e^4)*p+Ndom*e^4*q)*(G^4+Ndom*e^4)*Ndom*t^2*b:=by
 obtain ⟨d,dn,f0,gd⟩:=deflate47 a an
 exact test_last47 _ b G e t _ (reduced_coprime _ an)
  (test_transfer47 a b G e h t m p q dn f0 gd eq)
end Span47
end
end Family47
end
section
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
set_option maxHeartbeats 260000 in
theorem eq_roots_dvd47 {p a b j:K[X]} (pn:p≠0) (an:a≠0) (jp:j∣p) (ja:j∣a)
  (same: ∀x∈roots47 p,rootMultiplicity x (a.map ι₀)=rootMultiplicity x (b.map ι₀)):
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
 by_cases hx:x∈roots47 p
 ·rw[←same x hx]
  exact rootMultiplicity_le_rootMultiplicity_of_dvd (map_ne_zero an)
   kma x
 ·have z:rootMultiplicity x (p.map ι₀)=0:=by
   rw[←count_roots,Multiset.count_eq_zero]
   exact fun h=> hx (Multiset.mem_toFinset.mpr h)
  have h:rootMultiplicity x (k.map ι₀)≤ rootMultiplicity x (p.map ι₀):=
   rootMultiplicity_le_rootMultiplicity_of_dvd (map_ne_zero pn)
    kmp x
  exact h.trans (by rw[z];omega)
theorem Param47.select_gcd {u:K→ K[X]} {i:ℕ} {T:Finset K}
  (hu:Param47 S i u) (sub:T⊆S) (n: ∀z∈T,u z≠0) (p:K[X]) (pn:p≠0)
  (many:p.natDegree*i< T.card):
  ∃ U⊆T,T.card≤ U.card+p.natDegree*i∧∃A:K[X],A≠0∧A∣p ∧
   ∀z∈U,A∣u z∧∀b:K[X],b∣p→b∣u z→b∣A:=by
 obtain ⟨U,us,cap,e⟩:=hu.select_roots sub (Finset.card_pos.mp (by omega)) n p
 obtain ⟨w,hw⟩:=Finset.card_pos.mp (show 0< U.card by omega)
 let A:=gcd p (u w)
 have ap:A∣p:=gcd_dvd_left _ _
 refine ⟨U,us,cap,A,ne_zero_of_dvd_ne_zero pn ap,ap,?_⟩
 intro z hz
 refine ⟨eq_roots_dvd47 pn (n w (us hw)) ap (gcd_dvd_right _ _) (e w hw z hz),?_⟩
 intro b bp bz
 exact dvd_gcd bp (eq_roots_dvd47 pn (n z (us hz)) bp bz (e z hz w hw))
end Span47
end
end Family47
end
section
set_option maxHeartbeats 350000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
private theorem times_gcd47 {a b d p:K[X]} (f0:d∣p*a) (f1:d∣p*b):
  d∣p*gcd a b:=(dvd_gcd f0 f1).trans (gcd_mul_left' _ _ _).dvd
def Trim47 (width k:ℕ) (A a b c:K[X]):Prop:=
 ∃u a0 b0 c0:K[X],u≠0∧a=A*u*a0∧b=u*b0∧c=u*c0 ∧
  a0.natDegree≤ min width (k-A.natDegree)∧b0.natDegree≤ k
theorem trim47 {width k:ℕ} {A p a b c:K[X]} (an:a≠0) (ad:a.natDegree≤ k)
  (bd:b.natDegree≤ k) (wide:a.natDegree≤(denominator a).natDegree+width)
  (ap:A∣p) (aa:A∣a) (core: ∀j:K[X],j∣p→j∣a→j∣A)
  (ab:denominator a∣p*b) (ac:denominator a∣p*c):
  Trim47 width k A a b c:=by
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
 obtain ⟨h,_,he,_⟩:=deflate47 a an
 have da:d∣a:=⟨h,by rw[mul_comm];exact he.symm⟩
 have dr:d∣p*r:=da.trans (by rw[ar];exact mul_dvd_mul_right ap _)
 have dp:d∣p*u:=times_gcd47 dr (times_gcd47 ab ac)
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
end Span47
end
end Family47
end
section
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
open AlphaTerminalLog6430
namespace Square.Frame
local notation "L₀" => AlgebraicClosure K
local notation "EL" => FractionRing L₀[X]
variable {s} {g:s.Square} {r:f.Rich} {l:g.Prepared r} (j:Frame l)
section
private def Bound47 (a:K[X]) (k:ℕ):=a.natDegree≤ k
namespace Bound47
variable {a b:K[X]} {i k:ℕ}
private theorem add (ha:Bound47 a i) (hb:Bound47 b k):Bound47 (a+b) (max i k):=
 (natDegree_add_le _ _).trans (max_le_max ha hb)
private theorem mul (ha:Bound47 a i) (hb:Bound47 b k):Bound47 (a*b) (i+k):=
 natDegree_mul_le.trans (Nat.add_le_add ha hb)
private theorem pow (ha:Bound47 a i) (d:ℕ):Bound47 (a^d) (d*i):=by
 unfold Bound47
 rw[natDegree_pow];exact Nat.mul_le_mul_left _ ha
private theorem deriv (ha:Bound47 a i):Bound47 a.derivative i:=
 (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ha)
end Bound47
theorem fix_degree (w:K) (hw:w∈S):(j.fixP w).natDegree≤40000000:=by
 have a:Bound47 (f.a w) 357229:=f.ad w hw
 have b:Bound47 (f.b w) 357229:=f.bd w hw
 have h:Bound47 f.H 2097152:=f.hu
 have t:Bound47 g.t 714458:=g.td
 have M:Bound47 Ndom 2097152:=locator_degree.le
 have μ:Bound47 (C (Ndom.coeff 1)) 0:=(natDegree_C _).le
 have y:Bound47 j.ys 162244:=j.ybound
 have e:Bound47 j.e 172800:=j.ed ⟨w,hw⟩
 have m:Bound47 (j.mz w) 172800:=j.mz_deg w
 have G:Bound47 j.G 714480:=by
  have d:=j.gd
  unfold Bound47 at *
  omega
 have u:=a.mul (h.mul b)
 have d:=(((e.pow 4).mul u.deriv).mul (M.pow 2)).add ((G.pow 4).mul (u.mul M).deriv)
 have z:=(d.pow 2).mul (t.pow 4)
 have c:=((((μ.pow 2).mul (a.pow 4)).mul (G.pow 8)).mul (h.pow 4)).mul (m.pow 4)
 have p:=(e.pow 4).mul (c.add (((u.deriv.mul d).mul (M.pow 2)).mul (t.pow 4)))
 have test:=(y.mul p).add ((M.mul (e.pow 4)).mul z)
 have f0:=(((test.mul y).mul M).mul h).mul (t.pow 4)
 unfold Bound47 at f0
 exact f0.trans (by decide)
end
section
theorem test_row (w z:K) (hz:z∈S) (eq:j.num z*j.den w=j.num w*j.den z):
  denominator (f.a z)∣j.fixP w*f.b z∧denominator (f.a z)∣j.fixP w*f.c z:=by
 let d:=denominator (f.a z)
 let t:=j.test w*j.ys*Ndom
 have b:d∣t*g.t^2*(f.H*f.b z):=
  test_row47 (f.a z) (f.H*f.b z) j.G j.e f.H g.t (j.mz z) (j.num w) (j.den w) (f.an z hz) eq
 have f0:j.fixP w=t*g.t^2*f.H*g.t^2:=by change t*f.H*g.t^4=_;ring
 obtain ⟨k,_,ka,_⟩:=deflate47 (f.a z) (f.an z hz)
 have da:d∣f.a z:=⟨k,by rw[mul_comm];exact ka.symm⟩
 have row:=(s.eq_row z hz).1
 rw[g.dn] at row
 rw[f0]
 constructor
 ·rw[show t*g.t^2*f.H*g.t^2*f.b z=t*g.t^2*(f.H*f.b z)*g.t^2 by ring]
  exact dvd_mul_of_dvd_left b _
 ·rw[show t*g.t^2*f.H*g.t^2*f.c z=f.H*(t*g.t^2*(g.t^2*f.c z)) by ring,←row,mul_add (t*g.t^2),
   ←mul_assoc (t*g.t^2) (f.H*f.b z)]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right
   (dvd_mul_of_dvd_left da _) _) (dvd_mul_of_dvd_left b _)) _
include j in
theorem pick (h:f.GHard47) (hq:q=1∨q=2) (hs:10000000000≤ S.card) (wide:f.Wider):
  ∃ U⊆S,500000000≤ U.card∧∃A:K[X],A≠0∧A.natDegree≤ l.cap ∧
    ∀z∈U,∃b0:K[X],f.b z≠0∧f.b z=f.roots52^2*b0∧(f.b z).natDegree≤l.cap ∧
     Trim47 (peak49 f) l.cap A (f.a z) b0 (f.c z):=by
 obtain ⟨T,ts,tc,e⟩:=j.cross h hq hs
 obtain ⟨w,hw⟩:=Finset.card_pos.mp (show 0< T.card by omega)
 have deg:=j.fix_degree w (ts hw)
 have pre: f.roots52∣f.a w:=(f.rootRows52 w (ts hw)).1
 have fn:=ne_zero_of_dvd_ne_zero (f.an _ (ts hw)) pre
 have top:=(natDegree_le_of_dvd pre (f.an _ (ts hw))).trans (f.ad _ (ts hw))
 let fixed:=j.fixP w*f.roots52^2
 have pn:fixed≠0:=mul_ne_zero (j.fix_ne w (ts hw)) (pow_ne_zero 2 fn)
 have fd:fixed.natDegree≤41000000:=by
  have bound:=natDegree_mul_le (p:=j.fixP w) (q:=f.roots52^2)
  rw[natDegree_pow] at bound
  unfold fixed
  omega
 obtain ⟨U,ut,uc,A,an,ap,core⟩:=
  h.1.select_gcd ts (fun z hz=> f.an z (ts hz)) fixed pn (by omega)
 have us:=ut.trans ts
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (show 0< U.card by omega)
 have ad:=(natDegree_le_of_dvd (core x hx).1 (f.an x (us hx))).trans (l.limits x (us hx)).1
 refine ⟨U,us,by omega,A,an,ad,?_⟩
 intro z hz
 obtain ⟨b,c⟩:=j.test_row w z (us hz) (e z (ut hz) w hw)
 have gap:(f.a z).natDegree≤(denominator (f.a z)).natDegree+peak49 f:=by
  have le:(f.a z).natDegree-(denominator (f.a z)).natDegree≤ peak49 f:=
   Finset.le_sup (f:=fun y=>(f.a y).natDegree-(denominator (f.a y)).natDegree) (us hz)
  omega
 obtain ⟨d,σ,v,_,_,be,_⟩:=l.rows z (us hz)
 have non:f.b z≠0:=right_ne_zero_of_mul (show f.H*f.b z≠0 by rw[be];exact v.input.bn)
 obtain ⟨b0,hb⟩:=(f.rootRows52 _ (us hz)).2.1
 have bb:=(l.limits z (us hz)).2
 have lim:=natDegree_le_of_dvd (show b0∣f.b z by rw[hb];exact dvd_mul_left _ _) non
 refine ⟨b0,non,hb,bb,trim47 (f.an z (us hz)) (l.limits z (us hz)).1
  (lim.trans bb) gap ap (core z hz).1 (core z hz).2 ?_ ?_⟩
 ·unfold fixed
  rw[mul_assoc,←hb]
  exact b
 ·unfold fixed
  rw[mul_right_comm]
  exact dvd_mul_of_dvd_left c _
end
end Square.Frame
end Span47
end
end Family47
end
section
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
section
def Prim:Prop:=
 ∀ c:K[X],c∣s.D→(∀i,c∣s.u i)→(∀i,c∣s.v i)→IsUnit c
private theorem drop_deg {c g:K[X]} (cn:c≠0):g.natDegree≤(c*g).natDegree:=by
 by_cases n:g=0
 ·simp[n]
 rw[natDegree_mul cn n]
 omega
theorem primitive (flat: ∀ i,s.T i=0):
  ∃ r:f.Span47,(∀i,r.T i=0)∧r.Prim:=by
 classical
 let pred (n:ℕ):= ∃ t:f.Span47,(∀i,t.T i=0)∧t.D.natDegree=n
 have someP: ∃n,pred n:=⟨_,s,flat,rfl⟩
 obtain ⟨t,tflat,te⟩:=Nat.find_spec someP
 refine ⟨t,tflat,?_⟩
 intro c cd cu cv
 obtain ⟨m,md⟩:=cd
 choose u ue using cu
 choose v ve using cv
 have cn:c≠0:=by intro h;apply t.dn;rw[md,h,zero_mul]
 have mn:m≠0:=by intro h;apply t.dn;rw[md,h,mul_zero]
 let U:=fun i=> m*(f.recv i)^2+f.H^2*u i
 let V:=fun i=> m*(f.recv i)^4+f.H^3*v i
 have eU (i:Fin 2):t.U i=c*U i:=by
  rw[t.ui,ue,md];unfold U;ring
 have eV (i:Fin 2):t.V i=c*V i:=by
  rw[t.vi,ve,md];unfold V;ring
 have mdg:=t.dd
 rw[md,natDegree_mul cn mn] at mdg
 let r:f.Span47:=⟨m,mn,by omega,U,V,u,v,fun i=>
  (drop_deg cn).trans (by rw[←eU];exact t.ud i),fun i=>
  (drop_deg cn).trans (by rw[←eV];exact t.vd i),fun i=>
  (Nat.add_le_add_right (drop_deg cn) _).trans (by rw[←eU];exact t.sharpU i),fun i=>
  (drop_deg cn).trans (by rw[←eV];exact t.sharpV i),fun _=> rfl,fun _=> rfl⟩
 have rf (i:Fin 2):r.T i=0:=by
  have d:=tflat i
  rw[T,md,ue,show c*m*(c*u i)=c^2*(m*u i) by ring,derivative_mul,
    derivative_square,zero_mul,zero_add] at d
  exact (mul_eq_zero.mp d).resolve_left (pow_ne_zero _ cn)
 have bd:Nat.find someP≤ m.natDegree:=Nat.find_min' someP ⟨r,rf,rfl⟩
 rw[md,natDegree_mul cn mn] at te
 apply isUnit_iff_degree_eq_zero.mpr
 rw[degree_eq_natDegree cn,show c.natDegree=0 by omega]
 rfl
theorem flat_factor (flat: ∀ i,s.T i=0):
  ∃ d k:K[X],d≠0∧s.D=d*k^2∧∀ i,d∣s.u i:=by
 let g:=EuclideanDomain.gcd s.D s.D.derivative
 have gd:g∣s.D:=EuclideanDomain.gcd_dvd_left _ _
 have ge:g∣s.D.derivative:=EuclideanDomain.gcd_dvd_right _ _
 have gn:g≠0:=by intro h;rw[h] at gd;exact s.dn (zero_dvd_iff.mp gd)
 have gf:g.derivative=0:=by
  have eg:=congrArg derivative (EuclideanDomain.gcd_eq_gcd_ab s.D s.D.derivative)
  simp only[derivative_add,derivative_mul,derivative_twice_zero,zero_mul,zero_add] at eg
  have dg:g∣g.derivative:=by
   change g∣(EuclideanDomain.gcd s.D s.D.derivative).derivative
   rw[eg]
   exact dvd_add (dvd_add (dvd_mul_of_dvd_left ge _) (dvd_mul_of_dvd_left gd _))
    (dvd_mul_of_dvd_left ge _)
  by_cases h:g.natDegree=0
  ·exact derivative_of_natDegree_zero h
  by_contra nz
  exact (Nat.not_le_of_lt (natDegree_derivative_lt h)) (natDegree_le_of_dvd dg nz)
 obtain ⟨k,ke⟩:=(derivative_eq_zero_iff_sq _).mp gf
 obtain ⟨d,de⟩:=gd
 refine ⟨d,k,fun h=> s.dn (by rw[de,h,mul_zero]),by rw[de,ke,mul_comm],?_⟩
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
theorem generic_labels {D:K[X]} (dn:D≠0) (F:K→K[X]) (S:Finset K)
  (pair: ∀{z y:K},z≠y → ∀{x:K[X]},x∣D→x∣F z→x∣F y→IsUnit x):
  ∃ U⊆S,S.card≤ U.card+D.natDegree∧∀ z∈U,IsCoprime D (F z):=by
 classical
 let G:K→ K[X]:=fun z=> EuclideanDomain.gcd D (F z)
 let E:=S.filter fun z=> ¬IsCoprime D (F z)
 have gD (z:K):G z∣D:=EuclideanDomain.gcd_dvd_left _ _
 have gF (z:K):G z∣F z:=EuclideanDomain.gcd_dvd_right _ _
 have nz (z:K):G z≠0:=by
  intro e
  have:=gD z
  rw[e] at this
  exact dn (zero_dvd_iff.mp this)
 have pos (z:K) (hz:z∈E):1≤(G z).natDegree:=by
  by_contra! h
  apply (Finset.mem_filter.mp hz).2
  apply EuclideanDomain.gcd_isUnit_iff.mp
  change IsUnit (G z)
  apply isUnit_iff_degree_eq_zero.mpr
  rw[degree_eq_natDegree (nz z),show (G z).natDegree=0 by omega]
  rfl
 have dvd:(∏ z∈E,G z)∣D:=by
  apply Finset.prod_dvd_of_coprime _ (fun z _=> gD z)
  intro z _ y _ h
  apply EuclideanDomain.gcd_isUnit_iff.mp
  have l:EuclideanDomain.gcd (G z) (G y)∣G z:=EuclideanDomain.gcd_dvd_left _ _
  have r:EuclideanDomain.gcd (G z) (G y)∣G y:=EuclideanDomain.gcd_dvd_right _ _
  exact pair h (l.trans (gD z)) (l.trans (gF z)) (r.trans (gF y))
 have cap:=natDegree_le_of_dvd dvd dn
 rw[natDegree_prod _ _ (fun z _=> nz z)] at cap
 have size:=(Finset.sum_le_sum pos).trans cap
 simp only[Finset.sum_const,nsmul_eq_mul,mul_one] at size
 refine ⟨S\E,Finset.sdiff_subset,?_,?_⟩
 ·exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add (le_refl _) size)
 intro z hz
 obtain ⟨a,b⟩:=Finset.mem_sdiff.mp hz
 exact by_contra fun h=> b (Finset.mem_filter.mpr ⟨a,h⟩)
theorem clean_rows (pr:s.Prim) (hq:q=1∨q=2)
  {d:K[X]} (dn:d≠0) (de:d∣s.D) (du: ∀ i,d∣s.u i):
  ∃ U⊆S,S.card≤ U.card+d.natDegree ∧
   ∀ z∈U,d∣f.a z:=by
 have pair {z y:K} (h:z≠y) {x:K[X]} (xd:x∣d) (xz:x∣s.vz z)
   (xy:x∣s.vz y):IsUnit x:=by
  have dif:IsUnit (zc47 q z^2-zc47 q y^2):=by
   have e:zc47 q z^2-zc47 q y^2=(zc47 q z-zc47 q y)^2:=by
    rw[sub_eq_add_neg,CharTwo.neg_eq,sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2]
   rw[e]
   exact (zc47_unit hq h).pow _
  have xv:x∣s.v 1:=by
   have d0:=dvd_sub xz xy
   rw[vz,vz,part,part,show s.v 0+zc47 q z^2*s.v 1-(s.v 0+zc47 q y^2*s.v 1)=
    (zc47 q z^2-zc47 q y^2)*s.v 1 by ring] at d0
   obtain ⟨a,e⟩:=dif.exists_right_inv
   exact d0.trans ⟨a,by rw[mul_right_comm,e,one_mul]⟩
  refine pr x (xd.trans de) (fun i=> xd.trans (du i)) ?_
  intro i
  fin_cases i
  ·have h0:=dvd_sub xz (dvd_mul_of_dvd_right xv (zc47 q z^2))
   rw[vz,part,show s.v 0+zc47 q z^2*s.v 1-zc47 q z^2*s.v 1=s.v 0 by ring] at h0
   exact h0
  ·exact xv
 obtain ⟨U,sub,large,good⟩:=generic_labels dn s.vz S pair
 refine ⟨U,sub,large,?_⟩
 intro z hz
 have dv:=de.trans (s.vz_dvd z (sub hz))
 have uz:d∣s.uz z:=dvd_add (du 0) (dvd_mul_of_dvd_right (du 1) _)
 apply (good z hz).dvd_of_dvd_mul_right
 simpa only [add_sub_cancel_right] using dvd_sub dv (dvd_mul_of_dvd_right uz (f.b z))
end
section
theorem cramer_col (A:Matrix (Fin 4) (Fin 4) K[X]) (B:Fin 4→K[X])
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
theorem cramer_value (A:Matrix (Fin 4) (Fin 4) K[X]) (B V:Fin 4→K[X])
  (D:K[X]) (h: ∀ i,A i ⬝ᵥ V=D*B i) (j:Fin 4):
  A.det*V j=D*A.cramer B j:=by
 have v:A *ᵥ V=D • B:=funext h
 have w:=congrArg (fun x=> A.adjugate *ᵥ x) v
 rw[Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,
  Matrix.one_mulVec,Matrix.mulVec_smul,←Matrix.cramer_eq_adjugate_mulVec] at w
 exact congrFun w j
theorem clear_denom (pr:s.Prim) {E:K[X]}
  (du: ∀i,s.D∣E*s.u i) (dv: ∀i,s.D∣E*s.v i):s.D∣E:=by
 obtain ⟨g,r,t,gn,cop,e,e'⟩:=split_pair (A:=s.D) (B:=E) (Or.inl s.dn)
 have reduce {x:K[X]} (h:s.D∣E*x):r∣x:=by
  rw[e,e',mul_assoc,mul_dvd_mul_iff_left gn] at h
  exact cop.dvd_of_dvd_mul_left h
 have ru:=pr r (by rw[e];exact dvd_mul_left _ _)
   (fun i=> reduce (du i)) (fun i=> reduce (dv i))
 rw[e,e']
 exact mul_dvd_mul_left _ ru.dvd
theorem clear_denom_times (pr:s.Prim) {E d:K[X]}
  (de:d∣s.D) (sd: ∀i,d∣s.u i)
  (du: ∀i,s.D∣E*s.u i) (dv: ∀i,s.D*d∣E*s.v i):s.D*d∣E:=by
 obtain ⟨t,te⟩:=s.clear_denom pr du (fun i=> (dvd_mul_right _ _).trans (dv i))
 have tv (i:Fin 2):d∣t*s.v i:=by
  have h:=dv i
  rw[te,mul_assoc,mul_dvd_mul_iff_left s.dn] at h
  exact h
 obtain ⟨g,r,w,gn,cop,e,e'⟩:=split_pair (A:=d) (B:=t)
  (Or.inl (fun h=> s.dn (zero_dvd_iff.mp (h ▸ de))))
 have rd:r∣d:=by rw[e];exact dvd_mul_left _ _
 have ru:=pr r (rd.trans de) (fun i=> rd.trans (sd i)) (fun i=> by
  have h:=tv i
  rw[e,e',mul_assoc,mul_dvd_mul_iff_left gn] at h
  exact cop.dvd_of_dvd_mul_left h)
 rw[te,e,e']
 exact mul_dvd_mul_left _ (mul_dvd_mul_left _ ru.dvd)
end
section
def localV:Fin 4→K[X]:= ![s.v 0,s.v 1,s.u 0,s.u 1]
def mainV:Fin 4→K[X]:= ![s.V 0,s.V 1,f.H*s.U 0,f.H*s.U 1]
theorem local_dvd (z:K) (hz:z∈S):s.D∣f.row z ⬝ᵥ s.localV:=by
 convert (s.eq_row z hz).2 using 1
 simp[row,localV,part,dotProduct,Fin.sum_univ_four]
 ring
theorem main_eq (z:K) (hz:z∈S):
  f.row z ⬝ᵥ s.mainV=s.D*f.c z:=by
 rw[←(s.eq_row z hz).1]
 simp[row,mainV,part,dotProduct,Fin.sum_univ_four]
 ring
theorem det_cover (pr:s.Prim) {d:K[X]} (de:d∣s.D) (du: ∀i,d∣s.u i)
  (A:Matrix (Fin 4) (Fin 4) K[X])
  (rows: ∀i,∃z∈S,A i=f.row z∧d∣f.a z):s.D*d∣A.det:=by
 choose z hz e using rows
 have d0 (i:Fin 4):d∣A i 0:=by rw[(e i).1];exact (e i).2
 have d1 (i:Fin 4):d∣A i 1:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2 (C ((z i)^q)^4)
 have ex (i:Fin 4):s.D∣A i ⬝ᵥ s.localV:=by rw[(e i).1];exact s.local_dvd _ (hz i)
 choose B sol using ex
 have dv (j:Fin 4):s.D*d∣A.det*s.localV j:=by
  rw[cramer_value A B s.localV s.D sol j]
  exact mul_dvd_mul_left _ (cramer_col A B d d0 d1 j)
 apply s.clear_denom_times pr de du
 ·intro i;fin_cases i
  ·exact (dvd_mul_right _ _).trans (dv 2)
  ·exact (dvd_mul_right _ _).trans (dv 3)
 ·intro i;fin_cases i
  ·exact dv 0
  ·exact dv 1
private theorem tightRows60 (hard:f.Hard) (z:K) (hz:z∈S):
  let l:=2097152-f.H.natDegree
  (f.a z).natDegree+l≤357229∧(f.a z).natDegree+2*l≤372653∧(f.b z).natDegree+l≤372653 ∧
    (f.c z).natDegree+2*l≤4566953:=by
 obtain ⟨_,_,r,data⟩:=hard
 obtain ⟨bn,D,σ,a,b,c,h,⟨cap,strong,_⟩,_⟩:=data z hz
 have deg:=degABC D
 have len:=D.n_sum_eq_N
 have hl:=congrArg natDegree h
 rw[loc_deg,nativeHighSites_card] at hl
 have db:=congrArg natDegree b
 rw[natDegree_mul f.hn bn] at db
 rw[a,c]
 unfold wY at deg
 unfold N at len
 dsimp only
 omega
open B6407NativeLabelAssembly
private theorem splitNative67 {D:KerD45Data} (σ:KerD45Syzygy D):
  loc (nativeHighSites D)=loc (off σ)*loc (highPlaneSites σ):=by
 have hd:Disjoint (off σ) (highPlaneSites σ):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h g
  exact (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp g).1
 have e:nativeHighSites D=off σ∪highPlaneSites σ:=by
  ext x;by_cases g:x∈planeIndices σ<;>simp[nativeHighSites,off,highPlaneSites,g]
 rw[e,loc,Finset.prod_union hd]
 rfl
private theorem ab_pair_gap67 (t n m v d e:ℤ)
  (nn:0≤n) (mn:0≤m) (high:3*v≤e)
  (even:t-d+2097166+8*v≤7*t+8*(n+m))
  (raw:e+2097166+8*v≤7*t+8*(n+m))
  (low:1000000*t+2446384*n+1223102*m-1143624*v-74742*d<291323000000) :
  2*t+2*(n+m)+e<3*d:=by
 linarith
private theorem gapRows60 (hard:f.Hard) (cases60:f.GHard47∨f.AbHard47) (z:K) (hz:z∈S)
 (u:f.Rich):DegreeGap67 (f.a z) (f.b z) u.l (denominator (f.a z)):=by
 have ul:u.l.natDegree=2097152-f.H.natDegree:=by
  have a:=congrArg natDegree u.hl
  have n:u.l≠0:=by intro e;exact ndomN (by rw[←u.hl,e,mul_zero])
  rw[natDegree_mul f.hn n,locator_degree] at a
  omega
 rcases cases60 with h|h
 ·left
  obtain ⟨_,_,r,κ,w⟩:=h
  obtain ⟨D,σ,inp,_,a,b,_,_,ld,_⟩:=w z hz
  have bd:=inp.weighted52.2.2.2.2.2.2.1
  -- For a short low-site interval use the denominator floor and
  -- gap. For the rest the unused low-site term pays the width.
  have lowgap70:=inp.weighted52.2.2.2.2.2.1
  have lowden70:=inp.weighted52.2.2.2.1
  have bn:=right_ne_zero_of_mul (show f.H*f.b z≠0 by rw[b];exact inp.nonzero)
  have db:=congrArg natDegree b
  rw[natDegree_mul f.hn bn] at db
  have len:=congrArg natDegree r.hl
  have ln:r.l≠0:=by intro e;exact ndomN (by rw[←r.hl,e,mul_zero])
  rw[natDegree_mul f.hn ln,locator_degree,ld] at len
  rw[a]
  have deg:=degABC D
  have lo:=D.hWF_lo
  unfold cost wY at deg
  unfold wY at lo
  omega
 ·obtain ⟨_,_,r,wt,orders,w⟩:=h
  obtain ⟨D,σ,inp,_,_,a,b,_,_,_,_,_,_,hh⟩:=w z hz
  have lo65:=inp.low65.2
  have bn:=right_ne_zero_of_mul (show f.H*f.b z≠0 by rw[b];exact inp.nonzero)
  obtain ⟨twin,flat,_⟩:=inp
  obtain ⟨cool⟩:=twin.cool flat
  have ho:=hh.trans (splitNative67 σ)
  have lh:u.l=loc (low D):=by
   apply mul_left_cancel₀ f.hn
   rw[u.hl,loc_split σ,ho]
   ring
  have mm:twin.m=f.b z*u.l:=by
   apply mul_left_cancel₀ ndomN
   rw[←twin.mm,←b,←lh,←u.hl]
   ring
  have sq:cool.n^2=u.l*(f.b z*twin.E):=by rw[cool.m2,mm];ring
  have div:u.l∣f.b z*twin.E:=by
   have sf:Squarefree u.l:=by rw[lh];exact loc_squarefree47 _
   have v:u.l∣cool.n:=(sf.dvd_pow_iff_dvd (by decide:2≠0)).mp ⟨_,sq⟩
   obtain ⟨k,eq⟩:=v
   have ln:u.l≠0:=by rw[lh];exact loc_nonzero _
   refine ⟨k^2,mul_left_cancel₀ ln ?_⟩
   rw[←sq,eq];ring
  refine Or.inr ⟨twin.E,twin.en,div,?_⟩
  have raw:=twin.cap.raw
  have sy:=twin.cap.syz
  rw[loc_deg,low_card] at raw sy
  have pairGap:=ab_pair_gap67 (cost D) D.n0 D.n1 D.n3 _ twin.E.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) twin.cap.high twin.even60 (by omega) (by linarith only [lo65])
  have db:=congrArg natDegree b
  rw[natDegree_mul f.hn bn] at db
  have deg:=degABC D
  have hlen:=congrArg natDegree hh
  rw[loc_deg,nativeHighSites_card] at hlen
  have nsum:=D.n_sum_eq_N
  unfold N at nsum
  unfold wY at deg
  rw[a]
  omega
theorem mass60 (hard:f.Hard) (cases60:f.GHard47∨f.AbHard47) (A:Matrix (Fin 4) (Fin 4) K[X])
  (an:A.det≠0) (rows: ∀i,∃z∈S,A i=f.row z) (div:s.D.natDegree+2*f.roots52.natDegree≤A.det.natDegree):s.Mass60:=by
 choose z hz e using rows
 let B:Fin 4→K[X]:=fun i=> f.c (z i)
 let l:=2097152-f.H.natDegree
 have hd:=f.hd
 have hu:=f.hu
 have le:l≤85234:=by unfold l;omega
 -- The first pair pays for the root divisor. Its two copies in the
 -- determinant cancel exactly against the common square in the other pair.
 let w:=f.roots52.natDegree
 change s.D.natDegree+2*w≤A.det.natDegree at div
 -- In a short low-site strip charge the two middle columns at
 -- their absolute height. In the complementary strip the leading
 -- rank and constant column have a stronger common root discount.
 let ca:=if 12000≤l then 318000 else 320553
 let cb:=if 12000≤l then 372653 else 369229
 have sum:ca+cb≤690653:=by unfold ca cb; split<;>omega
 have al:318000≤ca:=by unfold ca;split<;>omega
 have bl:369229≤cb:=by unfold cb;split<;>omega
 let colCap (u:Fin 4):ℕ := if u.val < 2 then ca+w-l else cb-l
 have db (i j:Fin 4):(A i j).natDegree≤colCap j:=by
  have u:=tightRows60 hard _ (hz i)
  change _+l≤357229∧_+2*l≤372653∧_+l≤372653∧_+2*l≤4566953 at u
  have mid:(f.b (z i)).natDegree+l≤cb:=by
   have ud:=f.bd _ (hz i)
   unfold cb;split<;>omega
  have up:(f.a (z i)).natDegree + l ≤ ca+w:=by
   unfold ca
   split
   ·rename_i h
    have y:=(f.tight70 _ (hz i) h).1
    unfold l w; omega
   have a:=f.support53 _ (hz i)
   unfold l w
   omega
  rw[e i]
  have aux (n:ℕ) {p:K[X]} {m:ℕ} (a:p.natDegree≤m):
    (C ((z i)^q)^n*p).natDegree≤m:=by
   apply natDegree_mul_le.trans
   rw[←map_pow,natDegree_C,zero_add]
   exact a
  fin_cases j <;> norm_num [colCap]
  · change (f.a (z i)).natDegree ≤ _; omega
  · exact aux 4 (by omega)
  · change (f.b (z i)).natDegree ≤ _; omega
  · exact aux 2 (by omega)
 have dd:=det_degree A colCap db
 norm_num[colCap,Fin.sum_univ_four] at dd
 have m (i:Fin 4):A i ⬝ᵥ s.mainV=s.D*B i:=by rw[e];exact s.main_eq _ (hz i)
 have bound (j:Fin 4):(s.mainV j).natDegree+5*l ≤ if j.val < 2 then 5575606+l else 5575606:=by
  let load:Fin 4→ℕ:=fun u=> if u=j then (if j.val < 2 then 4194300+ca+w-l else 4194300+cb-2*l) else colCap u
  have b (i u:Fin 4):((A.updateCol j B) i u).natDegree≤load u:=by
   by_cases eq:u=j
   ·subst u
    rw[Matrix.updateCol_self]
    have h:= (tightRows60 hard _ (hz i)).2.2.2
    change (B i).natDegree+2*l≤4566953 at h
    have nn:(B i).natDegree+2*l≤4194300+cb:=by
     have b:=f.cf _ (hz i)
     unfold B cb
     split
     ·omega
     unfold l at *
     omega
    have hcf:(B i).natDegree+l≤4194300+ca+w:=by
     unfold ca
     split
     ·rename_i h
      have y:=(f.tight70 _ (hz i) h).2
      unfold B l w; omega
     have k:=f.cf60 _ (hz i)
     unfold B l w
     omega
    have eq:l+f.H.natDegree=2097152:=by unfold l;omega
    simp only[load,if_true]
    split<;>omega
   rw[Matrix.updateCol_ne eq]
   simp only[load,if_neg eq]
   exact db i u
  have md:(A.cramer B j).natDegree+5*l ≤ if j.val < 2 then 5575606+l+2*w else 5575606+2*w:=by
   rw[Matrix.cramer_apply]
   have v:=det_degree _ load b
   fin_cases j<;>simp[load,colCap,Fin.sum_univ_four] at v ⊢<;>omega
  by_cases n:s.mainV j=0
  ·rw[n,natDegree_zero];fin_cases j<;>simp<;>omega
  have d:=natDegree_mul_le (p:=s.D) (q:=A.cramer B j)
  rw[←cramer_value A B s.mainV s.D m j,natDegree_mul an n] at d
  fin_cases j<;>simp at d md ⊢<;>omega
 have aux (p:K[X]) (b:(f.H*p).natDegree+5*l≤5575606):p.natDegree+4*l≤3478454:=by
  by_cases n:p=0
  ·rw[n,natDegree_zero];omega
  rw[natDegree_mul f.hn n] at b
  unfold l at *
  omega
 refine ⟨?_,?_,?_,gapRows60 hard cases60⟩
 ·change s.D.natDegree+4*l≤1381306;omega
 ·intro i
  fin_cases i
  ·exact aux _ (by simpa [Span47.mainV] using bound 2)
  ·exact aux _ (by simpa [Span47.mainV] using bound 3)
 ·intro i
  fin_cases i
  ·change (s.V 0).natDegree+4*l≤5575606;have h:=bound 0;norm_num [Span47.mainV] at h;omega
  ·change (s.V 1).natDegree+4*l≤5575606;have h:=bound 1;norm_num [Span47.mainV] at h;omega
theorem det_bounds {d:K[X]} (A:Matrix (Fin 4) (Fin 4) K[X])
  (an:A.det≠0) (rows: ∀i,∃z∈S,A i=f.row z) (div:s.D*d∣A.det):
  (s.D*d).natDegree≤1428916 ∧
  (∀ i,(d*s.U i).natDegree≤3526064)∧(∀ i,(d*s.V i).natDegree≤5623216) ∧
  (∀ i,(d*s.U i).natDegree+4194304≤3526064+2*f.H.natDegree)∧
  (∀ i,(d*s.V i).natDegree≤3526064+f.H.natDegree):=by
 choose z hz e using rows
 let B:Fin 4→K[X]:=fun i=> f.c (z i)
 have m (i:Fin 4):A i ⬝ᵥ s.mainV=s.D*B i:=by rw[e];exact s.main_eq _ (hz i)
 have bd (i j:Fin 4):(A i j).natDegree≤357229:=by rw[e i];exact f.row_degree _ (hz i) _
 have col (i j:Fin 4) (low:j=0∨j=1):
   (A i j).natDegree≤f.H.natDegree-1739923:=by
  have lim:=f.support (z i) (hz i)
  rw[e i]
  rcases low with rfl|rfl
  ·change (f.a (z i)).natDegree≤_
   omega
  ·change (C ((z i)^q)^4*f.a (z i)).natDegree≤_
   apply natDegree_mul_le.trans
   rw[←map_pow,natDegree_C,zero_add]
   omega
 have uc (j:Fin 4) (hi:j=2∨j=3):
   (A.cramer B j).natDegree+4194304≤3526064+3*f.H.natDegree:=by
  let load:Fin 4→ℕ:=fun l=> if l=j then 2454377+f.H.natDegree
   else if l=0∨l=1 then f.H.natDegree-1739923 else 357229
  have db (i l:Fin 4):((A.updateCol j B) i l).natDegree≤load l:=by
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
 have u:=cramer_degree f.H.natDegree A B
  (fun i j=> by rw[e i];exact f.row_degree _ (hz i) _)
  (fun i=> f.cf _ (hz i))
 refine ⟨(natDegree_le_of_dvd div an).trans u.1,?_⟩
 obtain ⟨r,re⟩:=div
 have rn:r≠0:=by intro h;rw[re,h,mul_zero] at an;exact an rfl
 have deg (j:Fin 4):(d*s.mainV j).natDegree≤3526064+f.H.natDegree:=by
  have g:=cramer_value A B s.mainV s.D m j
  rw[re,mul_assoc s.D,mul_assoc s.D] at g
  have g:=mul_left_cancel₀ s.dn g
  have dg:=u.2 j
  rw[←g,show d*r*s.mainV j=r*(d*s.mainV j) by ring] at dg
  by_cases h:d*s.mainV j=0
  ·simp[h]
  rw[natDegree_mul rn h] at dg
  omega
 have strict (j:Fin 4) (hj:j=2∨j=3):(d*s.mainV j).natDegree+4194304≤3526064+3*f.H.natDegree:=by
  have g:=cramer_value A B s.mainV s.D m j
  rw[re,mul_assoc s.D,mul_assoc s.D] at g
  have g:=mul_left_cancel₀ s.dn g
  have dg:=uc j hj
  rw[←g,show d*r*s.mainV j=r*(d*s.mainV j) by ring] at dg
  by_cases h:d*s.mainV j=0
  ·rw[h,natDegree_zero];have:=f.hd;omega
  rw[natDegree_mul rn h] at dg
  omega
 have low (p:K[X]) (h:(d*(f.H*p)).natDegree+4194304≤3526064+3*f.H.natDegree):
    (d*p).natDegree+4194304≤3526064+2*f.H.natDegree:=by
  have:=f.hd
  by_cases n:d*p=0
  ·rw[n,natDegree_zero];omega
  rw[mul_left_comm,natDegree_mul f.hn n] at h
  omega
 have hu (i:Fin 2):(d*s.U i).natDegree+4194304≤3526064+2*f.H.natDegree:=by
  fin_cases i
  ·exact low _ (strict 2 (.inl rfl))
  ·exact low _ (strict 3 (.inr rfl))
 have hv (i:Fin 2):(d*s.V i).natDegree≤3526064+f.H.natDegree:=by
  fin_cases i
  ·exact deg 0
  ·exact deg 1
 refine ⟨?_,?_,hu,hv⟩
 ·intro i;have:=f.hu;have:=hu i;omega
 ·intro i;have:=f.hu;have:=hv i;omega
end
section
private theorem split_four47 (x:Fin 4 → K[X]) :
  ∏i,x i=x 0*x 1*(x 2*x 3):=by
 rw[Fin.prod_univ_four];ring
theorem cramer_both (M:Matrix (Fin 4) (Fin 4) K[X]) (k:Fin 4 → K[X])
  (a b:K[X]) (d0:∀ i,a∣M i 0) (d1:∀ i,a∣M i 1)
  (d2:∀ i,b∣M i 2) (d3:∀ i,b∣M i 3) (j:Fin 4) :
  a*b∣M.cramer k j:=by
 rw[Matrix.cramer_apply,Matrix.det_apply']
 apply Finset.dvd_sum
 intro σ _
 apply dvd_mul_of_dvd_right
 rw[split_four47]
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
theorem det_both (M:Matrix (Fin 4) (Fin 4) K[X])
  (a b:K[X]) (d0:∀ i,a∣M i 0) (d1:∀ i,a∣M i 1)
  (d2:∀ i,b∣M i 2) (_d3:∀ i,b∣M i 3) :
  a^2*b∣M.det:=by
 rw[Matrix.det_apply',pow_two]
 apply Finset.dvd_sum
 intro σ _
 apply dvd_mul_of_dvd_right
 rw[split_four47]
 exact mul_dvd_mul (mul_dvd_mul (d0 _) (d1 _)) (dvd_mul_of_dvd_left (d2 _) _)
theorem det_extra (pr:s.Prim) {d:K[X]} (de:d∣s.D) (du:∀i,d∣s.u i)
  (M:Matrix (Fin 4) (Fin 4) K[X]) (B P:K[X])
  (rows:∀i,∃z∈S,M i=f.row z∧d∣f.a z∧B∣f.b z∧P∣f.a z)
  (cp:IsCoprime (s.D*d) P):s.D*d*B*P^2∣M.det:=by
 choose z hz e using rows
 have d0 (i:Fin 4):d∣M i 0:=by rw[(e i).1];exact (e i).2.1
 have d1 (i:Fin 4):d∣M i 1:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.1 (C ((z i)^q)^4)
 have p0 (i:Fin 4):P∣M i 0:=by rw[(e i).1];exact (e i).2.2.2
 have p1 (i:Fin 4):P∣M i 1:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.2.2 (C ((z i)^q)^4)
 have b2 (i:Fin 4):B∣M i 2:=by rw[(e i).1];exact (e i).2.2.1
 have b3 (i:Fin 4):B∣M i 3:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.2.1 (C ((z i)^q)^2)
 obtain ⟨r,re⟩:=det_both M P B p0 p1 b2 b3
 by_cases bn:B=0
 ·simp[bn,re]
 let E:=P^2*r
 have me:M.det=B*E:=by rw[re];unfold E;ring
 have ex (i:Fin 4):s.D∣M i ⬝ᵥ s.localV:=by rw[(e i).1];exact s.local_dvd _ (hz i)
 choose k sol using ex
 have dv (j:Fin 4):s.D*d∣E*s.localV j:=by
  obtain ⟨x,xe⟩:=cramer_both M k d B d0 d1 b2 b3 j
  have eq:=cramer_value M k s.localV s.D sol j
  rw[me,xe] at eq
  refine ⟨x,?_⟩
  apply mul_left_cancel₀ bn
  linear_combination eq
 have div:s.D*d∣E:=by
  apply s.clear_denom_times pr de du
  ·intro i; fin_cases i
   ·exact (dvd_mul_right _ _).trans (dv 2)
   ·exact (dvd_mul_right _ _).trans (dv 3)
  ·intro i; fin_cases i
   ·exact dv 0
   ·exact dv 1
 have dr:s.D*d∣r:=(cp.pow_right (n:=2)).dvd_of_dvd_mul_left div
 rw[re,show s.D*d*B*P^2=P^2*B*(s.D*d) by ring]
 exact mul_dvd_mul_left _ dr
theorem normalizeSquare (hard:f.Hard) (gready:f.GHard47) (hq:q=1∨q=2) (hs:1000000000≤ S.card)
  (flat: ∀i,s.T i=0):
  (∃U:Finset K,∃sub:U⊆S,600000000≤ U.card∧(f.restrict sub).Dependent) ∨
  ∃s':f.Span47,∃T:K[X],s'.Mass60∧s'.D=T^2∧(∀i,s'.T i=0)∧
   (∀b:ℕ,(∀z∈S,(f.a z).natDegree≤b∧(f.b z).natDegree≤b)→s'.D.natDegree+2*f.roots52.natDegree≤4*b):=by
 obtain ⟨r,rf,rp⟩:=s.primitive flat
 obtain ⟨d,k,dn,eq,du⟩:=r.flat_factor rf
 have de:d∣r.D:=⟨_,eq⟩
 obtain ⟨U,sub,large,da⟩:=r.clean_rows rp hq dn de du
 by_cases e:(f.restrict sub).Dependent
 ·have:=(natDegree_le_of_dvd de r.dn).trans r.dd
  exact Or.inl ⟨U,sub,by omega,e⟩
 right
 obtain ⟨A,an,rows⟩:=(f.restrict sub).select_rows e
 have full (i:Fin 4): ∃z∈S,A i=f.row z∧d∣f.a z:=by
  obtain ⟨z,hz,g⟩:=rows i
  exact ⟨z,sub hz,g,da z hz⟩
 have dv:=r.det_cover rp de du A full
 have bd:=r.det_bounds A an (fun i=> by
  obtain ⟨z,hz,g,_⟩:=full i
  exact ⟨z,hz,g⟩) dv
 let t:f.Span47:=
  ⟨r.D*d,mul_ne_zero r.dn dn,bd.1,fun i=> d*r.U i,fun i=> d*r.V i,
   fun i=> d*r.u i,fun i=> d*r.v i,bd.2.1,bd.2.2.1,bd.2.2.2.1,bd.2.2.2.2,
   fun i=> by rw[r.ui];ring,fun i=> by rw[r.vi];ring⟩
 have lower (b:ℕ) (lim:∀z∈S,(f.a z).natDegree≤b∧(f.b z).natDegree≤b):
   t.D.natDegree+2*f.roots52.natDegree≤4*b:=by
  have db (i j:Fin 4):(A i j).natDegree≤b:=by
   obtain ⟨z,hz,ze,_⟩:=full i
   rw[ze]
   have aux (n:ℕ) {p:K[X]} (a:p.natDegree≤b):
     (C (z^q)^n*p).natDegree≤b:=by
    apply natDegree_mul_le.trans
    rw[←map_pow,natDegree_C,zero_add]
    exact a
   fin_cases j
   ·exact (lim z hz).1
   ·exact aux 4 (lim z hz).1
   ·exact (lim z hz).2
   ·exact aux 2 (lim z hz).2
  have h:=det_degree A (fun _=>b) db
  simp only[Fin.sum_univ_four] at h
  have full2 (i:Fin 4):∃z∈S,A i=f.row z∧d∣f.a z∧f.roots52^2∣f.b z∧(1:K[X])∣f.a z:=by
   obtain ⟨z,hz,e,u⟩:=full i
   exact ⟨z,hz,e,u,(f.rootRows52 _ hz).2.1,one_dvd _⟩
  have strong:=r.det_extra rp de du A (f.roots52^2) 1 full2 (isCoprime_one_right)
  rw[one_pow,mul_one] at strong
  have rn:=ne_zero_of_dvd_ne_zero an strong
  have hi:=natDegree_le_of_dvd strong an
  rw[natDegree_mul (left_ne_zero_of_mul rn) (right_ne_zero_of_mul rn),natDegree_pow] at hi
  change (r.D*d).natDegree+2*f.roots52.natDegree≤4*b
  omega
 have full2 (i:Fin 4):∃z∈S,A i=f.row z∧d∣f.a z∧f.roots52^2∣f.b z∧(1:K[X])∣f.a z:=by
  obtain ⟨z,hz,e,u⟩:=full i
  exact ⟨z,hz,e,u,(f.rootRows52 _ hz).2.1,one_dvd _⟩
 have strong:=r.det_extra rp de du A (f.roots52^2) 1 full2 (isCoprime_one_right)
 rw[one_pow,mul_one] at strong
 have rn:=ne_zero_of_dvd_ne_zero an strong
 have hi:=natDegree_le_of_dvd strong an
 rw[natDegree_mul (left_ne_zero_of_mul rn) (right_ne_zero_of_mul rn),natDegree_pow] at hi
 have mass:=t.mass60 hard (.inl gready) A an (fun i=>by
  obtain ⟨z,hz,g,_⟩:=full i
  exact ⟨z,hz,g⟩) hi
 refine ⟨t,d*k,mass,?_,?_,lower⟩
 ·change r.D*d=(d*k)^2
  rw[eq];ring
 intro i
 change (r.D*d*(d*r.u i)).derivative=0
 have h:(r.D*r.u i).derivative=0:=rf i
 rw[show r.D*d*(d*r.u i)=d^2*(r.D*r.u i) by ring,derivative_mul,
    derivative_square,h,zero_mul,mul_zero,zero_add]
end
end Span47
end
end Family47
end
section
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
section
theorem trimmed_cramer47 {U:Finset K} (sub:U⊆S) (nd: ¬(f.restrict sub).Dependent)
  {width k:ℕ} (A:K[X]) (cut: ∀z∈U,∃b0:K[X],f.b z≠0∧f.b z=f.roots52^2*b0∧(f.b z).natDegree≤k ∧
    Trim47 width k A (f.a z) b0 (f.c z)):
  ∃D:K[X],D≠0∧D.natDegree+2*f.roots52.natDegree≤2*k+2*min width (k-A.natDegree) ∧
    (∀ i,s.D∣D*(A*s.V i))∧(∀i,s.D∣D*(f.H*s.U i)):=by
 obtain ⟨M,mn,row0⟩:=(f.restrict sub).select_rows nd
 change ∀i,∃z∈U,M i=f.row z at row0
 choose z hz e using row0
 have cut' (i:Fin 4):=cut _ (hz i)
 choose b0 non fb fbdeg tr using cut'
 unfold Trim47 at tr
 choose u a b c un ae be ce ad bd using tr
 let t (i:Fin 4):=C ((z i)^q)
 let B:Matrix (Fin 4) (Fin 4) K[X]:=Matrix.of fun i=>
  ![a i,t i^4*a i,b i,t i^2*b i]
 let d:Fin 4→K[X]:= ![A,A,f.roots52^2,f.roots52^2]
 have mat:M=diagonal u*B*diagonal d:=by
  ext i j:2
  rw[Matrix.mul_diagonal,Matrix.diagonal_mul,e i]
  fin_cases j<;>simp[row,d,B,t,ae i,fb i,be i]<;>ring
 have bn:B.det≠0:=by
  intro n
  exact mn (by rw[mat,Matrix.det_mul,Matrix.det_mul,n,mul_zero,zero_mul])
 have rn:f.roots52≠0:=ne_zero_of_dvd_ne_zero (f.an _ (sub (hz 0))) (f.rootRows52 _ (sub (hz 0))).1
 have shr (i:Fin 4):(b i).natDegree+2*f.roots52.natDegree≤k:=by
  have h:=fbdeg i
  have nz:=non i
  rw[fb i,be i] at h nz
  have ni:=right_ne_zero_of_mul (right_ne_zero_of_mul nz)
  rw[natDegree_mul (pow_ne_zero _ rn) (mul_ne_zero (un i) ni),
    natDegree_mul (un i) ni,natDegree_pow] at h
  omega
 have dg:B.det.natDegree+4*f.roots52.natDegree≤2*k+2*min width (k-A.natDegree):=by
  let r:=min width (k-A.natDegree)
  let m:=k-2*f.roots52.natDegree
  have bs:=shr 0
  suffices bound:B.det.natDegree≤∑j:Fin 4,(![r,r,m,m] j) by
   simp[Fin.sum_univ_four,r,m] at bound
   omega
  apply det_degree
  intro i j
  have low (m:ℕ) (p:K[X]) (k:ℕ) (pd:p.natDegree≤ k):
    (t i^m*p).natDegree≤ k:=by
   apply natDegree_mul_le.trans
   unfold t
   rw[←map_pow,natDegree_C,zero_add];exact pd
  fin_cases j
  ·exact ad i
  ·exact low 4 _ _ (ad i)
  ·have:=shr i
   exact show (b i).natDegree≤m by unfold m;omega
  ·have:=shr i
   exact low 2 _ m (by unfold m;omega)
 let V:Fin 4→K[X]:= ![A*s.V 0,A*s.V 1,f.roots52^2*(f.H*s.U 0),f.roots52^2*(f.H*s.U 1)]
 have eq (i:Fin 4):B i ⬝ᵥ V=s.D*c i:=by
  have r:=(s.eq_row (z i) (sub (hz i))).1
  rw[ae i,fb i,be i,ce i] at r
  simp only[part] at r
  simp[B,V,t,dotProduct,Fin.sum_univ_four,-map_pow]
  apply mul_left_cancel₀ (un i)
  linear_combination r
 have dv (j:Fin 4):s.D∣B.det*V j:=⟨_,cramer_value B c V s.D eq j⟩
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
open AlphaTerminalLog6430
namespace Square.Frame
local notation "L₀" => AlgebraicClosure K
local notation "EL" => FractionRing L₀[X]
variable {s} {g:s.Square} {r:f.Rich} {l:g.Prepared r} (j:Frame l)
theorem final_bound (z:K) (D:K[X]) (du: ∀i,s.D∣D*(f.H*s.U i)):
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
 rw[←pow_mul,mul_pow] at a
 have y:=cut60 (e:=j.e) f.hs r.hl w (G:=j.G) a
 change g.t^2∣D*j.ys*(j.mz z)^4*j.ys^2 at y
 convert y using 1
 ring
private theorem final_arith67 (T D M Y₀ B P A G:ℕ) (b:4*T≤2*D+6*M+2*B+8*Y₀) (peak:A-G≤P) (deg:G+B=A):
 4*T≤2*D+6*M+2*P+8*Y₀:=by omega
set_option maxHeartbeats 1550000 in
include j in
private theorem final_degree67 (z:K) (hz:z∈S) (D:K[X]) (dn:D≠0)
 (du:∀i,s.D∣D*(f.H*s.U i)):
 4*g.t.natDegree≤2*D.natDegree+6*(j.mz z).natDegree+2*peak49 f+8*j.ys.natDegree:=by
 have w:=s.wz_eq z
 have loc:=s.vz_dvd z hz
 rw[g.dn] at w loc
 have line (i:Fin 2):s.D∣D*f.H^3*s.u i:=by
  have t:=du i
  rw[s.ui,mul_add,mul_add] at t
  have d:s.D∣D*(f.H*(s.D*(f.recv i)^2)):=
   dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
  have rest := (dvd_add_right d).mp t
  rw[show D*f.H^3*s.u i=D*(f.H*(f.H^2*s.u i)) by ring]
  exact rest
 have use0:g.t^2∣D*f.H^3*s.uz z:=by
  rw[←g.dn,uz,part,mul_add,mul_left_comm _ (zc47 q z)]
  exact dvd_add (line 0) (dvd_mul_of_dvd_right (line 1) _)
 have u:=l.p.aadv g z
 rw[j.az] at u
 have unit:IsUnit Ndom.derivative:=by
  rw[locator_structure.1,isUnit_C,isUnit_iff_ne_zero]
  exact locator_structure.2.1
 have ln:r.l≠0:=Prepared.ln (r:=r)
 have b:=RootBudget67.degree (F:=K) (T:=g.t) (H:=f.H) (a:=f.a z) (b:=f.b z)
     (D:=D) (u:=s.uz z) (v:=s.vz z) (W:=s.wz z) (M:=j.mz z)
     (y0:=j.ys) (G:=j.G) (l:=r.l) (e:=j.e) (N:=Ndom)
     g.tn f.hn dn (f.an z hz) (j.mz_ne z hz) j.yn j.gn ln
     w loc use0 (j.mw z) r.hl (show j.ys=j.G^4+Ndom*j.e^4 from rfl) u unit
 have peak:(f.a z).natDegree-(denominator (f.a z)).natDegree≤peak49 f:=
  Finset.le_sup (f:=fun k=>(f.a k).natDegree-(denominator (f.a k)).natDegree) hz
 have deg:=Twin.deggcd47 _ (f.an z hz)
 exact final_arith67 _ _ _ _ (Twin.core47 (f.a z)).natDegree _ _ _ b peak deg
include j in
theorem close (td:g.t.natDegree+f.roots52.natDegree≤2*l.cap) (D A:K[X]) (dn:D≠0) (an:A≠0) (dd:D.natDegree+2*f.roots52.natDegree≤2*l.cap+2*min (peak49 f) (l.cap-A.natDegree))
  (ad:A.natDegree≤ l.cap) (dv: ∀ i,s.D∣D*(A*s.V i)) (du: ∀i,s.D∣D*(f.H*s.U i)):
  False:=by
 obtain ⟨z,hz,_,b⟩:=j.volume
 rcases b with b|b
 case inr =>
  have deg:=j.final_degree67 z hz D dn du
  change 8*l.cap+6*peak49 f+6*(j.mz z).natDegree+8*j.ys.natDegree+1≤6*g.t.natDegree+6*f.roots52.natDegree at b
  clear * - dd td b deg
  omega
 have n:=j.mz_ne z hz
 have y3:=pow_ne_zero 3 (show j.ys≠0 from j.yn)
 have d:=natDegree_le_of_dvd (j.final_bound z D du)
  (mul_ne_zero (mul_ne_zero dn y3) (pow_ne_zero 4 n))
 rw[natDegree_mul (mul_ne_zero dn y3) (pow_ne_zero 4 n),
   natDegree_mul dn y3,natDegree_pow,natDegree_pow,natDegree_pow] at d
 change 12*l.cap+4*peak49 f+6*j.ys.natDegree+4194304+8*(j.mz z).natDegree≤4194303+8*g.t.natDegree+8*f.roots52.natDegree at b
 omega
end Square.Frame
end
end Span47
end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitGroupOfFourthGClose47

section UnitGroupOfFourthAbFibre47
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
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
theorem bothFlat (hard:f.Hard) (wider:f.Wider) (gready:f.GHard47)
  (hq:q=1∨q=2) (hs:10000000000≤ S.card) (flat: ∀i,s.T i=0):
  ∃U:Finset K,∃sub:U⊆S,500000000≤ U.card∧(f.restrict sub).Dependent:=by
 rcases s.normalizeSquare hard gready hq (by omega) flat with ⟨U,sub,large,dep⟩|⟨t,P,mass,n,k,lower⟩
 ·exact ⟨U,sub,by omega,dep⟩
 obtain ⟨g⟩:=t.square_of_flat mass P n k
 obtain ⟨r,⟨l⟩⟩:=g.prepared hard.1 gready hq (by omega)
 obtain ⟨j⟩:=Square.frame l (Finset.card_pos.mp (by omega))
 obtain ⟨U,us,cap,A,an,ad,cut⟩:=j.pick gready hq hs wider
 refine ⟨U,us,cap,?_⟩
 by_contra nd
 obtain ⟨D,dn,dd,dv,du⟩:=t.trimmed_cramer47 us nd A cut
 have sh:=lower l.cap l.limits
 rw[g.dn,natDegree_pow] at sh
 exact j.close (by omega) D A dn an dd ad dv du
end Span47
end
end Family47
section
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace Family47
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
theorem gReduction47 (hard:f.Hard) (wider:f.Wider) (gready:f.GHard47)
  (hq:q=1∨q=2) (hs:10000000000≤ S.card):
  ∃U:Finset K,∃sub:U⊆S,100000000≤ U.card∧(f.restrict sub).Dependent:=by
 apply f.spanReduce47 hard hq hs
 intro s flat
 obtain ⟨U,sub,sz,dep⟩:=s.bothFlat hard wider gready hq hs flat
 exact ⟨U,sub,by omega,dep⟩
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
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
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
noncomputable section
namespace Span47
variable {s:f.Span47}
namespace Square
variable (g:s.Square) {r:f.Rich} (p:Parts (s:=s) r)
section
theorem op_L47 (a κ J:K[X]):
  op a κ J=a*L κ (a*J)+a.derivative^2*J:=by
 rw[delta_product]
 unfold L op
 ring
theorem op_scale47 (a κ J E:K[X]):
  op (a*E) κ (E*J)=E^3*op a κ J:=by
 have sq:L κ (E^2)=E.derivative^2:=by rw[L,hasse2_square,derivative_square,mul_zero,add_zero]
 rw[op_L47,op_L47,show a*E*(E*J)=E^2*(a*J) by ring,delta_product,
  sq,derivative_square,zero_mul,add_zero,derivative_mul,add_pow_char _ _ 2]
 linear_combination a^2*E*J*E.derivative^2*CharTwo.two_eq_zero (R:=K[X])
theorem op_square47 (a κ J:K[X]) (flat:L κ a=0):
  op a κ (J^2)=(a*J).derivative^2:=by
 have sq:L κ (J^2)=J.derivative^2:=by rw[L,hasse2_square,derivative_square,mul_zero,add_zero]
 rw[op_L47,delta_product,flat,sq,derivative_square,zero_mul,mul_zero,derivative_mul,add_pow_char _ _ 2]
 ring
theorem op_H47 (a κ b E l m:K[X]) (en:E≠0) (ln:l≠0)
  (flat:L κ (a*E)=0) (mm:m^2=b*l*E):
  E*l^2*op a κ (l*b^3)=b^2*(a*l*m).derivative^2:=by
 have rel:E*(l*b^3)=(m*b)^2:=by rw[mul_pow,mm];ring
 have id:l^2*((a*E)*(m*b))=m^2*(a*l*m):=by
  linear_combination-(a*l*m)*mm
 have d:=congrArg derivative id
 rw[derivative_mul,derivative_square,zero_mul,zero_add,derivative_mul (f:=m^2),
  derivative_square,zero_mul,zero_add] at d
 have o:=op_scale47 a κ (l*b^3) E
 rw[rel,op_square47 _ _ _ flat] at o
 have op:=congrArg (fun x:K[X]=> x^2) d
 rw[mul_pow,mul_pow,mm,o] at op
 apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero en ln))
 linear_combination op
theorem op_rel47 (a κ b E l m H G t δ n R:K[X])
  (en:E≠0) (ln:l≠0) (bn:b≠0) (tn:t≠0)
  (flat:L κ (a*E)=0) (mm:m^2=b*l*E)
  (opq:(b*t)^4*(G^4*E)=(H*b*t*(R*t+δ*n))^2*op a κ (l*b^3)):
  H*(R*t+δ*n)*(a*l*m).derivative=t*E*l*G^2:=by
 have d:=op_H47 _ _ _ _ _ _ en ln flat mm
 apply Twin.sq_inj47
 apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 bn) (pow_ne_zero 2 tn))
 linear_combination -E*l^2*opq-(H*b*t*(R*t+δ*n))^2*d
end
section
theorem dual_factor47 (A β Fp d M γ m h t:K[X]):
  (A^2*Fp^2+M*β^2*d^2+γ*m*h*t)^2+M*(A*d+β*Fp)^4=
  (A^4+M*β^4)*(Fp^4+M*d^4)+γ^2*m^2*h^2*t^2:=by
 rw[add_pow_char _ _ 2,add_pow_char _ _ 2,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2]
 ring
theorem dual_charge47 (x y M t J:K[X]) (md:IsUnit M.derivative)
  (eq:x^2+M*y^4=t^4*J):t∣y∧t^2∣x:=by
 have d0:=congrArg derivative eq
 rw[derivative_add,derivative_square,zero_add,derivative_mul,derivative_fourth,
  mul_zero,add_zero,derivative_mul (f:=t^4),derivative_fourth,zero_mul,zero_add] at d0
 have dl:t^4∣y^4:=md.dvd_mul_left.mp ⟨_,d0⟩
 have dL:t^4∣x^2:=by
  refine ⟨J-M*(Classical.choose dl),?_⟩
  linear_combination eq-M*Classical.choose_spec dl
 rw[show t^4=(t^2)^2 by ring] at dL
 exact ⟨(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp dl,
  (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp dL⟩
theorem local_congr47 (a b E l m A β γ M t v h Fp d:K[X])
  (md:IsUnit M.derivative)
  (ae:γ^2*a*E=A^4+M*β^4) (be:m^2=b*l*E)
  (jet:t^2*(l*v)=Fp^4+M*d^4)
  (row:t^2∣a*v+b*h^2):
  t^2∣d^4∧t∣A*d+β*Fp∧t^2∣A^2*Fp^2+M*β^2*d^2+γ*m*h*t:=by
 obtain ⟨P,ep⟩:=row
 have dj:=congrArg derivative jet
 rw[derivative_mul,derivative_square,zero_mul,zero_add,derivative_add,
  derivative_fourth,zero_add,derivative_mul (f:=M),derivative_fourth,mul_zero,add_zero] at dj
 have dd:t^2∣d^4:=md.dvd_mul_left.mp ⟨_,dj.symm⟩
 refine ⟨dd,dual_charge47 (A^2*Fp^2+M*β^2*d^2+γ*m*h*t) (A*d+β*Fp) M t (γ^2*E*l*P) md ?_⟩
 rw[dual_factor47,←ae,←jet,be]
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
 rw[g.wz_formula] at e
 unfold dd
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,←r.hl] at *
 linear_combination e-r.l*f.H*(g.hz z)^4*CharTwo.two_eq_zero (R:=K[X])
end Parts
end
section
open B6407NativeLabelAssembly
section
theorem split_native47 (σ:KerD45Syzygy D):
  loc (nativeHighSites D)=loc (off σ)*loc (highPlaneSites σ):=by
 have hd:Disjoint (off σ) (highPlaneSites σ):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h g
  exact (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp g).1
 have e:nativeHighSites D=off σ∪highPlaneSites σ:=by
  ext x;by_cases g:x∈planeIndices σ<;>simp[nativeHighSites,off,highPlaneSites,g]
 rw[e,loc,Finset.prod_union hd]
 rfl
structure AbRow (g:s.Square) (p:Parts (s:=s) r) (z:K) where
 hz:z∈S
 wide:f.Wide
 D:KerD45Data
 σ:KerD45Syzygy D
 w:Twin σ
 c:Twin.Cool w
 unpaid: ¬ FourthRow47 D
 nop63: ¬ CrossObjective6430 D
 tail63:abTail48 D
 a:f.a z=D.gj 2
 b:f.H*f.b z=D.gj 1
 q0:f.c z=D.gj 0
 lh:r.l=loc (low D)
 hh:f.H=loc (off σ)*loc (highPlaneSites σ)
 mh1:r.M1 z=Mi D 1
theorem abRows47 (wide:f.Wide) (h:f.AbHard47):
  ∃ r:f.Rich,∃ wt:ℕ,∃ orders:I→ℕ,∀ t:Parts (s:=s) r,∀z∈S,∃ y:AbRow g t z,cost y.D+r.l.natDegree=wt∧y.D.k=orders:=by
 obtain ⟨_,_,u,wt,orders,h⟩:=h
 refine ⟨u,wt+1-5242875+u.l.natDegree,orders,?_⟩
 intro t z hz
 obtain ⟨D,σ,⟨w,flat,nop,_,_,_,tail⟩,eqwt,ok,a,b,c,h1,_,_,_,_,hh⟩:=h z hz
 obtain ⟨e⟩:=w.cool flat
 have hq: ¬FourthRow47 D:=by
  intro o;apply nop;unfold CrossObjective6430
  iterate 10 right
  right;left
  unfold FourthRow47 at o;omega
 have ho:=hh.trans (split_native47 σ)
 have lh:u.l=loc (low D):=by
  apply mul_left_cancel₀ f.hn
  rw[u.hl,loc_split σ,ho]
  ring
 refine ⟨⟨hz,wide,D,σ,w,e,hq,nop,tail,a,b,c,lh,ho,h1⟩,?_,ok⟩
 change D.W_F+1-5242875+u.l.natDegree=_
 rw[eqwt]
namespace AbRow
variable {g:s.Square} {p:Parts (s:=s) r} {z:K}
variable (y:AbRow g p z)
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
theorem dn':delta y.σ≠0:=delta_nonzero _
theorem low:r.l≠0:=by intro n;exact ndomN (by rw[←r.hl,n,mul_zero])
include y in
theorem b_ne:f.b z≠0:=by
 intro h;apply y.w.m0
 apply mul_left_cancel₀ ndomN
 rw[←y.w.mm,←y.b,h,mul_zero,zero_mul,mul_zero]
theorem mm:y.c.n^2=f.b z*r.l*y.E:=by
 rw[y.c.m2,E]
 congr 1
 apply mul_left_cancel₀ ndomN
 rw[←y.w.mm,←y.b,←y.lh,←r.hl]
 ring
theorem aeq:Ndom.derivative*f.a z*y.E=y.A^4+Ndom*y.β^4:=by
 rw[A,β,y.c.a4,E,y.a,y.w.md,add_assoc,CharTwo.add_self_eq_zero,add_zero]
theorem beq:y.m^2=Ndom.derivative*(f.b z*r.l*y.E):=by
 rw[m,mul_pow,←map_pow,y.w.mg,←y.w.md,y.mm]
theorem qeq:y.Q^2=(f.a z*(f.H*f.b z)).derivative:=by rw[y.a,y.b];exact y.w.q2
theorem qmu:y.Q*r.l*y.E=y.c.n*y.A^2:=by rw[y.lh];exact y.c.qh
theorem qd:y.Δ∣y.Q:=⟨_,y.w.qd⟩
theorem dd2:y.Δ^2=delta y.σ:=y.w.dd
theorem first:g.t∣y.A*(p.dd g z)+y.β*p.FF z ∧
  g.t^2∣y.A^2*p.FF z^2+Ndom*y.β^2*(p.dd g z)^2+y.m*g.hz z*g.t:=by
 have md:IsUnit Ndom.derivative:=by
  rw[y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
 have ae:(C y.w.γ)^2*f.a z*y.E=y.A^4+Ndom*y.β^4:=by
  rw[←map_pow,y.w.mg,←y.w.md,y.aeq]
 have e:=s.vz_dvd z y.hz
 rw[g.dn,g.uz_sq] at e
 exact (local_congr47 _ _ _ _ _ _ _ _ _ _ _ _ _ _ md ae y.mm (p.jet g z) e).2
end AbRow
end
section
theorem flat_product47 (M a β α κ:K[X]) (μ:K) (mn:μ≠0)
  (mh:hasseDeriv 2 M=κ*M.derivative) (e:C μ*a=α^4+M*β^4):
  L κ a=0:=by
 apply mul_left_cancel₀ (C_ne_zero.mpr mn)
 rw[mul_zero]
 have z:=congrArg (L κ) e
 unfold L at *
 simp only[map_add,hasse2_mul,hasse2_fourth,derivative_mul,derivative_fourth,
  derivative_C,show hasseDeriv 2 (C μ)=0 by simp[hasseDeriv_C],mh,zero_mul,mul_zero,zero_add,add_zero] at z
 linear_combination z+κ*M.derivative*β^4*CharTwo.two_eq_zero (R:=K[X])
namespace AbRow
variable {g:s.Square} {p:Parts (s:=s) r} {z:K}
variable (y:AbRow g p z)
theorem phase:
  y.J*(y.σ.R*g.t+delta y.σ*g.nz z)=g.t*y.E*Ndom:=by
 have d:Ndom.derivative≠0:=by rw[y.w.md];exact C_ne_zero.mpr y.w.mn
 have k:g.κ=y.w.κ:=mul_right_cancel₀ d (g.mh.symm.trans y.w.mh)
 have f0:L g.κ (f.a z*y.E)=0:=by
  apply flat_product47 Ndom _ y.β y.A _ y.w.μ y.w.mn g.mh
  rw[←mul_assoc,←y.w.md,y.aeq]
 have eq:=g.op_eq r y.wide z y.hz y.b_ne y.σ y.a y.b y.q0 y.mh1
 rw[k,y.w.oe,←k,twist] at eq
 have d:=op_rel47 (f.a z) g.κ _ y.E _ _ _ _ _ _ _ _ y.en
  (low (r:=r)) y.b_ne g.tn f0 y.mm eq
 apply mul_left_cancel₀ f.hn
 rw[J,←r.hl]
 rw[y.hh] at d ⊢
 linear_combination loc (off y.σ)^2*d
theorem jn:y.J≠0:=by
 intro e
 have n:=y.phase
 rw[e,zero_mul] at n
 exact (mul_ne_zero (mul_ne_zero g.tn y.en) ndomN) n.symm
theorem jd:y.J.derivative=0:=by rw[J,derivative_mul,derivative_square,
  derivative_twice_zero,mul_zero,zero_mul,zero_add]
theorem local_phase:
  delta y.σ*y.J*f.H*g.hz z=g.t*(y.E*Ndom+y.J*(y.σ.R+delta y.σ*f.msg z)):=by
 have e:=y.phase
 rw[nz] at e
 linear_combination e-(g.t*y.J*(y.σ.R+delta y.σ*f.msg z))*CharTwo.two_eq_zero (R:=K[X])
theorem vder:
  g.t^2*r.l^4*(part s.V (C (z^q)^4)).derivative=
   Ndom^2*Ndom.derivative*p.FF z^4:=by
 have eq:Ndom^3*(p.FF z^4+Ndom*p.BB z^4)=
   (r.l*g.nz z)^4+g.t^2*r.l^4*part s.V (C (z^q)^4):=by
  rw[←p.zw,←r.hl]
  linear_combination r.l^4*g.wz_main z
 rw[show Ndom^3*(p.FF z^4+Ndom*p.BB z^4)=
   (Ndom^2*Ndom)*p.FF z^4+(Ndom*p.BB z)^4 by ring] at eq
 have e:=congrArg derivative eq
 rw[derivative_add,derivative_fourth,add_zero,derivative_mul,derivative_fourth,mul_zero,
  add_zero,derivative_mul,derivative_square,zero_mul,zero_add,derivative_add,
  derivative_fourth,zero_add,derivative_mul (f:=g.t^2*r.l^4),
  derivative_mul (f:=g.t^2),derivative_square,derivative_fourth,mul_zero,zero_mul,
  zero_add,zero_mul,zero_add] at e
 exact e.symm
theorem residue:
  delta y.σ*(Mi y.D 2*part s.V (C (z^q)^4)+Mi y.D 1*(g.nz z)^2+g.t^2*Mi y.D 0)=
  f.a z*y.σ.R*(part s.V (C (z^q)^4)).derivative:=by
 have e:y.D.gj 2*y.σ.R*part s.V (C (z^q)^4)+y.D.gj 1*y.σ.R*(g.nz z)^2 =
    g.t^2*(y.D.gj 0*y.σ.R):=by
  rw[←y.a,←y.b,←y.q0]
  linear_combination y.σ.R*g.row_actual_v z y.hz
 have de:=congrArg derivative e
 rw[derivative_add,derivative_mul,syzygy_derivative,derivative_mul (f:=y.D.gj 1*y.σ.R),
  syzygy_derivative,derivative_square,mul_zero,add_zero,derivative_mul (f:=g.t^2),
  derivative_square,zero_mul,zero_add,syzygy_derivative] at de
 rw[y.a]
 unfold Mi delta
 linear_combination -de+(y.σ.p.comp (X^2)*((y.D.Pj 2).comp (X^2)*part s.V (C (z^q)^4)+(y.D.Pj 1).comp (X^2)*(g.nz z)^2))*CharTwo.two_eq_zero (R:=K[X])
end AbRow
end
section
structure Root4 where
 l:K[X]
 m:K[X]
 ln:l.natDegree<4
 eq:Ndom=l+m^4
theorem root4:Nonempty Root4:=by
 obtain ⟨l,m,_,ln,_,eq⟩:=native_locator_power_split 2 (by decide)
 exact ⟨⟨l,m,ln,eq⟩⟩
namespace AbRow
variable {g:s.Square} {p:Parts (s:=s) r} {z:K}
variable (y:AbRow g p z)
def u (k:Root4):=y.A+k.m*y.β
theorem lo (k:Root4):
  Ndom.derivative*f.a z*y.E=y.u k^4+k.l*y.β^4:=by
 rw[y.aeq,u,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow,k.eq];ring
theorem acaps:
  (f.a z).natDegree≤357229∧r.l.natDegree≤85234∧y.E.natDegree≤110028 ∧
  (Twin.core47 (f.a z)).natDegree≤68407 ∧
  (Twin.core47 (f.a z)).natDegree+2*y.E.natDegree≤227133∧cost y.D≤357229:=by
 obtain ⟨_,c,e,_,_,t,_,g,_⟩:=y.w.guard47 y.unpaid
 rw[y.a]
 exact ⟨(degABC _).1.trans t,r.ld,e,c,g,t⟩
theorem uprice54 (k:Root4):
  4*(y.u k).natDegree+2097163+8*y.D.n3≤8*(cost y.D+r.l.natDegree):=by
 have b:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,E,β,←y.w.js,y.c.jj,←pow_mul]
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
 rw[←lo,natDegree_pow] at u
 have h:=natDegree_mul_le (p:=k.l) (q:=y.β^4)
 rw[natDegree_pow] at h
 have l:=k.ln
 have a:=(degABC y.D).1
 rw[←y.a] at a
 have sy:=y.w.cap.syz
 have raw:=y.w.cap.raw
 rw[←y.lh] at sy raw
 unfold E at *
 omega
theorem bcaps (k:Root4):
  (y.u k).natDegree≤116816∧y.β.natDegree≤116816 ∧
  4*y.A.natDegree=2097152+4*y.β.natDegree:=by
 obtain ⟨a,_,e,_⟩:=y.acaps
 have b:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,E,β,←y.w.js,y.c.jj,←pow_mul]
 have bd:4*y.β.natDegree≤467257:=by
  rw[←natDegree_pow,b]
  exact ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans (Nat.add_le_add a e))
 have dn:Ndom.derivative.natDegree=0:=by rw[y.w.md,natDegree_C]
 have s:(Ndom.derivative*f.a z*y.E).natDegree≤467257:=by
  refine natDegree_mul_le.trans (Nat.add_le_add (show (Ndom.derivative*f.a z).natDegree≤357229 from ?_) e)
  exact natDegree_mul_le.trans (by rw[dn,zero_add];exact a)
 have v:=ab_small _ _ _ y.aeq (s.trans (by decide)) y.bn
 have lo:y.u k^4=Ndom.derivative*f.a z*y.E+k.l*y.β^4:=by
  rw[y.lo k,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have u:=natDegree_add_le (Ndom.derivative*f.a z*y.E) (k.l*y.β^4)
 rw[←lo,natDegree_pow] at u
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
theorem cgbez53 {F:Type*} [Field F] (a:F[X]):∃ u v:F[X],Twin.core47 a=a*u+a.derivative*v:=by
 exact ⟨_,_,EuclideanDomain.gcd_eq_gcd_ab _ _⟩
theorem cgne {F:Type*} [Field F] {a:F[X]} (an:a≠0):Twin.core47 a≠0:=by
 intro n
 exact an (zero_dvd_iff.mp (n ▸ cgdvd a))
theorem ldiv (k:Root4) (e:K[X]) (da:e∣y.u k) (db:e∣y.β):
  e.natDegree≤45605∧3*e.natDegree≤(Twin.core47 (y.D.gj 2)).natDegree+y.E.natDegree:=by
 obtain ⟨_,_,_,_,cap,_⟩:=y.acaps
 have u:IsUnit Ndom.derivative:=by rw[y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
 have d:e^4∣f.a z*y.E:=u.dvd_mul_left.mp (by
  rw[←mul_assoc,y.lo k];exact dvd_add (pow_dvd_pow_of_dvd da _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd db _) _))
 have dd:e^4∣(f.a z*y.E).derivative:=by
  obtain ⟨a,ea⟩:=d
  rw[ea,derivative_mul,derivative_fourth,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have s0:e^4∣(f.a z).derivative*y.E^2:=by
  have:=dvd_sub (dvd_mul_of_dvd_right dd y.E) (dvd_mul_of_dvd_left d y.E.derivative)
  rw[derivative_mul,show y.E*((f.a z).derivative*y.E+f.a z*y.E.derivative)-
   f.a z*y.E*y.E.derivative=(f.a z).derivative*y.E^2 by ring] at this
  exact this
 have s1:e^4∣f.a z*y.E^2:=by rw[pow_two,←mul_assoc];exact dvd_mul_of_dvd_left d _
 have t:=cgdiv s1 s0
 have cn:=cgne (f.an z y.hz)
 have h:=natDegree_le_of_dvd t (mul_ne_zero cn (pow_ne_zero _ y.en))
 rw[natDegree_mul cn (pow_ne_zero _ y.en),natDegree_pow,natDegree_pow] at h
 have d3:e^3∣f.a z*y.E:=dvd_trans (pow_dvd_pow _ (show 3≤4 from by decide)) d
 have h3:e^3∣(f.a z).derivative*y.E:=by
  let i:=algebraMap K (AlgebraicClosure K)
  have an:=f.an z y.hz
  have en:e≠0:=by
   intro ez
   rw[ez,zero_pow (by decide:4≠0)] at d
   exact mul_ne_zero an y.en (zero_dvd_iff.mp d)
  apply at4_dvd47 i (pow_ne_zero _ en)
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
 exact ⟨(y.w.guard50 y.unpaid _ q h).1,q⟩
end AbRow
end
namespace AbRow
variable {g:s.Square} {p:Parts (s:=s) r} {z:K}
variable (y:AbRow g p z)
theorem rd:
  y.σ.R.natDegree≤2*y.Δ.natDegree+1048575+over47 y.σ:=by
 have e:=congrArg natDegree y.dd2
 rw[natDegree_pow] at e
 unfold over47
 norm_num[wY] at *
 omega
theorem qbound (k:Root4):
  2*y.m.natDegree+4*y.β.natDegree+over47 y.σ≤2*(cost y.D+r.l.natDegree+y.E.natDegree):=by
 obtain ⟨a,l,e,_,_,t⟩:=y.acaps
 obtain ⟨_,_,u⟩:=y.bcaps k
 have q:=congrArg natDegree y.qmu
 rw[natDegree_mul (mul_ne_zero y.qn (low (r:=r))) y.en,natDegree_mul y.qn (low (r:=r)),
  natDegree_mul y.c.nn (pow_ne_zero _ y.an),natDegree_pow] at q
 have mn:y.m.natDegree=y.c.n.natDegree:=by rw[m,natDegree_mul y.w.γn y.c.nn,natDegree_C,zero_add]
 have cb:2*y.Q.natDegree+over47 y.σ≤2097152+2*cost y.D:=by
  obtain ⟨a,b,c⟩:=degABC y.D
  by_cases h:over47 y.σ=0
  ·have hq:=natDegree_derivative_le (y.D.gj 2*y.D.gj 1)
   rw[←y.w.q2,natDegree_pow] at hq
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
   have h1:=syzygy_derivative y.σ 1
   have h2:=syzygy_derivative y.σ 2
   rw[derivative_mul] at h1 h2
   unfold delta Mi
   linear_combination y.D.gj 2*h1+y.D.gj 1*h2-y.D.gj 2*y.D.gj 1*y.σ.R.derivative*CharTwo.two_eq_zero (R:=K[X])
  have db:=natDegree_mul_le (p:=delta y.σ) (q:=y.D.gj 2*Mi y.D 1+y.D.gj 1*Mi y.D 2)
  rw[←op,natDegree_mul (pow_ne_zero _ y.qn) rr,natDegree_pow] at db
  have d:=natDegree_add_le (y.D.gj 2*Mi y.D 1) (y.D.gj 1*Mi y.D 2)
  have d1:=natDegree_mul_le (p:=y.D.gj 2) (q:=Mi y.D 1)
  have d2:=natDegree_mul_le (p:=y.D.gj 1) (q:=Mi y.D 2)
  have b1:=y.D.two_mul_natDegree_Pj_le 1
  have b2:=y.D.two_mul_natDegree_Pj_le 2
  norm_num[Mi,natDegree_comp_X_sq,wY,cost] at db d1 d2 d a b t b1 b2 ⊢
  omega
 omega
theorem joint60 (k:Root4):
  2*y.Δ.natDegree+over47 y.σ≤714458 ∧
  2*y.J.natDegree+4*y.Δ.natDegree+3*over47 y.σ+4*y.β.natDegree+8*y.D.n3+10≤
  8*(cost y.D+r.l.natDegree)+2*y.E.natDegree:=by
 have short:=y.w.cap.short
 have short63:=y.w.width63
 rw[←y.lh] at short63
 have v:=(y.w.guard47 y.unpaid).2.2.2.2.1
 have l:=y.w.cap.syz
 rw[←y.lh,←y.dd2,natDegree_pow] at l
 rw[←y.lh] at short
 have a:=(degABC y.D).1
 rw[←y.a] at a
 have m:=y.qbound k
 have mn:y.m.natDegree=y.c.n.natDegree:=by rw[AbRow.m,natDegree_mul y.w.γn y.c.nn,natDegree_C,zero_add]
 have j:=natDegree_mul_le (p:=loc (off y.σ)^2) (q:=(f.a z*r.l*y.c.n).derivative)
 change y.J.natDegree≤_ at j
 rw[natDegree_pow] at j
 have s:=natDegree_derivative_le (f.a z*r.l*y.c.n)
 have x:=natDegree_mul_le (p:=f.a z*r.l) (q:=y.c.n)
 have x2:=natDegree_mul_le (p:=f.a z) (q:=r.l)
 constructor<;>omega
theorem joint (k:Root4):
  2*y.Δ.natDegree+over47 y.σ≤714458 ∧
  2*y.J.natDegree+4*y.Δ.natDegree+3*over47 y.σ+4*y.β.natDegree≤
  2564414+2*y.E.natDegree:=by
 have h:=y.joint60 k
 have sh:=y.w.width63
 rw[←y.lh] at sh
 have v:=(y.w.guard47 y.unpaid).2.2.2.2.1
 have cap:cost y.D+r.l.natDegree≤320553+y.D.n3:=by omega
 exact ⟨h.1,by omega⟩
theorem big {B κ:ℕ} (k:Root4) (ud:2*(g.nz z).natDegree+B+2*r.l.natDegree≤2097148+4*κ):
  (1048577+y.E.natDegree≤ y.J.natDegree+2*y.Δ.natDegree+over47 y.σ ∧
    4*y.β.natDegree+over47 y.σ≤467264) ∨
  (2097156+2*(g.t.natDegree+r.l.natDegree)+B+2*y.E.natDegree≤2*y.J.natDegree+4*y.Δ.natDegree+4*κ):=by
 have d:=natDegree_mul_le (p:=y.J) (q:=y.σ.R*g.t+delta y.σ*g.nz z)
 rw[y.phase,natDegree_mul (mul_ne_zero g.tn y.en) ndomN,
  natDegree_mul g.tn y.en,locator_degree] at d
 have a:=natDegree_add_le (y.σ.R*g.t) (delta y.σ*g.nz z)
 have b:=natDegree_mul_le (p:=y.σ.R) (q:=g.t)
 have c:=natDegree_mul_le (p:=delta y.σ) (q:=g.nz z)
 rw[←y.dd2,natDegree_pow] at c
 rw[←y.dd2] at a d
 have r:=y.rd
 have w:=y.joint k
 omega
end AbRow
section
structure Measure (t B j d o β m w k l v:ℤ):Prop where
 nn:0≤ o∧0≤ B∧0≤ w∧0≤ m∧0≤ v∧0≤ l
 tcap:2*t+B≤4*k
 bcap:B≤380340
 dcap:2*d+o+4*v+5≤2*k
 bdcap:β≤116816
 wcap:4*w+2097156+B≤2*t+4*k
 lower:(1048577+m≤ j+2*d+o∧4*β+o≤467264)∨2097156+2*t+B+2*m≤2*j+4*d+4*k
 caps:k≤357229∧l≤85234∧m≤110028∧3*v≤ m
 wid:1000*k+282*l≤313368000+1210*v
 joint:m+2097166+8*v≤7*k+l
 joint60:2*j+4*d+3*o+4*β+8*v+10≤8*k+2*m
end
section
theorem local_scale47 (a b l t d Fp M h v L0:K[X]) (tn:t≠0)
  (jet:t^2*(l*v)=Fp^4+M*d^4) (row:t^2∣a*v+b*h^2)
  (fdiv:t∣L0*Fp) (ddiv:t∣L0*d):t^2∣l*b*L0^4*h^2:=by
 have dv:t^2∣l*v*L0^4:=by
  apply (mul_dvd_mul_iff_left (pow_ne_zero 2 tn)).mp
  rw[←mul_assoc,jet,show t^2*t^2=t^4 by ring,
   show (Fp^4+M*d^4)*L0^4=(L0*Fp)^4+M*(L0*d)^4 by ring]
  exact dvd_add (pow_dvd_pow_of_dvd fdiv _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ddiv _) _)
 have:=dvd_sub (dvd_mul_of_dvd_left row (l*L0^4)) (dvd_mul_of_dvd_left dv a)
 rw[show (a*v+b*h^2)*(l*L0^4)-l*v*L0^4*a=l*b*L0^4*h^2 by ring] at this
 exact this
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
theorem high_charge47 (x1 x2 z1 z2 w:K[X]) (x1n:x1≠0) (z1n:z1≠0)
  (eq:x1*x2=z1*(z2+w)) (z2n:z2≠0)
  (wx:At4 i x w (v4 i x z2+1)):
  x2≠0∧v4 i x x1+v4 i x x2=v4 i x z1+v4 i x z2:=by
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
 rw[←vmul i x x1n n,eq,vmul i x z1n u,v]
 exact ⟨n,rfl⟩
namespace AbRow
variable {g:s.Square} {p:Parts (s:=s) r} {z:K}
variable (y:AbRow g p z)
theorem j_even:v4 i x y.J%2=0:=by
 obtain ⟨a,b⟩:=(derivative_eq_zero_iff_sq _).mp y.jd
 have n:a≠0:=fun h=>y.jn (by rw[b,h,zero_pow (by decide:2≠0)])
 rw[b,vpow i x n]
 omega
theorem hcharge (high:v4 i x Ndom+v4 i x y.E< v4 i x y.J):
  g.hz z≠0∧v4 i x g.t+v4 i x y.E+v4 i x r.l=
   2*v4 i x y.Δ+v4 i x y.J+v4 i x (g.hz z):=by
 have e:=y.local_phase
 have a:At4 i x (y.J*(y.σ.R+delta y.σ*f.msg z)) (v4 i x (y.E*Ndom)+1):=by
  rw[vmul i x y.en ndomN]
  exact ((a4 i x y.J).mul (a40 i x _)).weaken (by omega)
 obtain ⟨n,b⟩:=high_charge47 i x _ _ _ _ _ (mul_ne_zero (mul_ne_zero y.dn' y.jn) f.hn)
  g.tn e (mul_ne_zero y.en ndomN) a
 rw[vmul i x (mul_ne_zero y.dn' y.jn) f.hn,vmul i x y.dn' y.jn,
  ←y.dd2,vpow i x y.dn,vmul i x y.en ndomN,←r.hl,vmul i x f.hn (low (r:=r))] at b
 exact ⟨n,by omega⟩
theorem high (high:v4 i x Ndom+v4 i x y.E< v4 i x y.J)
  {L0:K[X]} (ln:L0≠0)
  (fd:g.t∣L0*p.FF z) (dd:g.t∣L0*p.dd g z):
  2*v4 i x y.J+4*v4 i x y.Δ ≤
   4*v4 i x L0+v4 i x (f.b z)+2*v4 i x y.E+3*v4 i x r.l:=by
 obtain ⟨hn,hc⟩:=y.hcharge i x high
 have e:=s.vz_dvd z y.hz
 rw[g.dn,g.uz_sq] at e
 have div:=local_scale47 _ _ _ _ _ _ _ _ _ _ g.tn (p.jet g z) e fd dd
 have l:=low (r:=r)
 have d:=vdvd i x (mul_ne_zero (mul_ne_zero (mul_ne_zero l y.b_ne) (pow_ne_zero _ ln))
  (pow_ne_zero _ hn)) div
 rw[vpow i x g.tn,vmul i x (mul_ne_zero (mul_ne_zero l y.b_ne) (pow_ne_zero _ ln)) (pow_ne_zero _ hn),
  vmul i x (mul_ne_zero l y.b_ne) (pow_ne_zero _ ln),vmul i x l y.b_ne,vpow i x ln,vpow i x hn] at d
 omega
end AbRow
end
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
namespace AbRow
variable {g:s.Square} {p:Parts (s:=s) r} {z:K}
variable (y:AbRow g p z)
theorem vmn:v4 i x y.m=v4 i x y.c.n:=by rw[m,vmul i x y.w.γn y.c.nn,vconst,zero_add]
theorem vmb:2*v4 i x y.m=v4 i x (f.b z)+v4 i x r.l+v4 i x y.E:=by
 have e:=congrArg (v4 i x) y.mm
 rw[vpow i x y.c.nn,vmul i x (mul_ne_zero y.b_ne (low (r:=r))) y.en,
  vmul i x y.b_ne (low (r:=r)),←y.vmn i x] at e
 exact e
theorem vqa:4*v4 i x y.A+v4 i x (f.b z) =
  v4 i x (f.a z*(f.H*f.b z)).derivative+v4 i x r.l+v4 i x y.E:=by
 have e:=congrArg (v4 i x) y.qmu
 rw[vmul i x (mul_ne_zero y.qn (low (r:=r))) y.en,vmul i x y.qn (low (r:=r)),
  vmul i x y.c.nn (pow_ne_zero _ y.an),vpow i x y.an,←y.vmn i x] at e
 rw[←y.qeq,vpow i x y.qn]
 have:=y.vmb i x
 omega
theorem va:v4 i x (f.a z)+v4 i x y.m≤ v4 i x y.J+1:=by
 have u:=((a40 i x (loc (off y.σ)^2)).mul
  (((a4 i x (f.a z)).mul (a40 i x r.l)).mul (a4 i x y.c.n)).deriv)
 rw[y.vmn i x];have h:=u y.jn;unfold J;omega
theorem vj:v4 i x y.J≤ v4 i x g.t+v4 i x y.E+v4 i x Ndom:=by
 have dv:y.J∣g.t*y.E*Ndom:=⟨_,y.phase.symm⟩
 have h:=vdvd i x (mul_ne_zero (mul_ne_zero g.tn y.en) ndomN) dv
 rw[vmul i x (mul_ne_zero g.tn y.en) ndomN,vmul i x g.tn y.en] at h;exact h
theorem moving_defect (nt:v4 i x g.t=0) (nm:v4 i x Ndom=0) (d:0< v4 i x y.Δ):
  2*v4 i x (f.a z)+2*v4 i x y.σ.R+2*v4 i x y.J≤
   3*v4 i x y.E+2*v4 i x (Twin.core47 (f.a z)):=by
 have d2:0< v4 i x (delta y.σ):=by rw[←y.dd2,vpow i x y.dn];omega
 obtain ⟨rn,rp⟩:=dR_mul i x y.σ d2
 have an:=f.an z y.hz
 have cr:v4 i x (f.a z)-1≤v4 i x (Twin.core47 (f.a z)):=by
  apply (show At4 i x (Twin.core47 (f.a z)) (v4 i x (f.a z)-1) from ?_) (cgne an)
  obtain ⟨g₁,g₂,h₁⟩:=cgbez53 (f.a z)
  rw[h₁]
  apply At4.add
  ·apply At4.weaken ((a4 i x (f.a z)).mul (a40 i x _))
   omega
  apply At4.weaken ((a4 i x (f.a z)).deriv.mul (a40 i x _))
  omega
 have cn:=vnn i x (Twin.core47 (f.a z))
 have bound:v4 i x y.J+v4 i x y.σ.R≤v4 i x y.E:=by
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
 by_cases ep:2≤v4 i x y.E
 ·omega
 have:=y.j_even i x
 have mv:=y.vmb i x
 have:=vnn i x (f.b z)
 have:=vnn i x r.l
 have ar:=vparity i x y.σ d2
 rw[←y.a] at ar
 have rp0:=vnn i x y.σ.R
 omega
theorem move_div:delta y.σ∣f.a z*y.σ.R*(Ndom^2*p.FF z^4):=by
 have un:IsUnit Ndom.derivative:=by rw[y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
 apply un.dvd_mul_left.mp
 rw[show Ndom.derivative*(f.a z*y.σ.R*(Ndom^2*p.FF z^4))=
  g.t^2*r.l^4*(f.a z*y.σ.R*(part s.V (C (z^q)^4)).derivative) by
   linear_combination -(f.a z*y.σ.R)*(vder (g:=g) (p:=p) (z:=z))]
 rw[←y.residue]
 exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
theorem moving (nt:v4 i x g.t=0) (nm:v4 i x Ndom=0) (fn:p.FF z≠0):
  4*v4 i x y.Δ+2*v4 i x y.J≤8*v4 i x (p.FF z)+3*v4 i x y.E+2*v4 i x (Twin.core47 (f.a z)):=by
 have hc:=vnn i x (Twin.core47 (f.a z))
 by_cases d:0< v4 i x y.Δ
 case neg=> have:=vnn i x (p.FF z);have h:=vnn i x y.E;have:=y.vj i x;omega
 have r:=(dR_mul i x y.σ (by rw[←y.dd2,vpow i x y.dn];omega)).1
 have an:=f.an z y.hz
 have mn:=pow_ne_zero 2 ndomN
 have ff:=pow_ne_zero 4 fn
 have a:=vdvd i x (mul_ne_zero (mul_ne_zero an r) (mul_ne_zero mn ff)) y.move_div
 rw[←y.dd2,vpow i x y.dn,vmul i x (mul_ne_zero an r) (mul_ne_zero mn ff),
   vmul i x an r,vmul i x mn ff,vpow i x fn,vpow i x ndomN] at a
 have h:=y.moving_defect i x nt nm d
 omega
theorem moving_defect_flux (nt:v4 i x g.t=0) (nm:v4 i x Ndom=0) (d:0< v4 i x y.Δ):
  2*v4 i x (f.a z)+2*v4 i x y.σ.R+2*v4 i x y.J≤5*v4 i x y.E:=by
 have d2:0< v4 i x (delta y.σ):=by rw[←y.dd2,vpow i x y.dn];omega
 obtain ⟨rn,rp⟩:=dR_mul i x y.σ d2
 have ar:=vparity i x y.σ d2
 rw[←y.a] at ar
 have a:=y.va i x
 have j:=y.vj i x
 have m:=vnn i x y.m
 have n:=vnn i x (f.a z)
 have e:=vnn i x y.E
 by_cases ep:0< v4 i x y.E
 ·have:=y.j_even i x
  have:=y.vmb i x
  have:=vnn i x (f.b z)
  have:=vnn i x r.l
  omega
 by_contra! h
 have ss:v4 i x (f.a z)=1∧v4 i x y.m=0:=by omega
 have f0:=congrArg (v4 i x) r.hl
 rw[vmul i x f.hn (low (r:=r))] at f0
 have mv:=y.vmb i x
 have f1:=vnn i x f.H
 have l:=vnn i x r.l
 have pn:f.a z*(f.H*f.b z)≠0:=mul_ne_zero (f.an z y.hz) (mul_ne_zero f.hn y.b_ne)
 have one:v4 i x (f.a z*(f.H*f.b z))=1:=by
  rw[vmul i x (f.an z y.hz) (mul_ne_zero f.hn y.b_ne),vmul i x f.hn y.b_ne]
  omega
 have qv:=vdvd i x y.qn y.qd
 have qe:(f.a z*(f.H*f.b z)).derivative≠0:=by rw[←y.qeq];exact pow_ne_zero _ y.qn
 have op:0< v4 i x (f.a z*(f.H*f.b z)).derivative:=by rw[←y.qeq,vpow i x y.qn];omega
 have more:=(vtwo i x pn).mpr ⟨(vroot i x pn).mp (by omega),(vroot i x qe).mp op⟩
 omega
theorem moving_flux (nt:v4 i x g.t=0) (nm:v4 i x Ndom=0) (fn:p.FF z≠0):
  4*v4 i x y.Δ+2*v4 i x y.J≤8*v4 i x (p.FF z)+5*v4 i x y.E:=by
 by_cases d:0< v4 i x y.Δ
 case neg=> have:=vnn i x (p.FF z);have h:=vnn i x y.E;have:=y.vj i x;omega
 have r:=(dR_mul i x y.σ (by rw[←y.dd2,vpow i x y.dn];omega)).1
 have an:=f.an z y.hz
 have mn:=pow_ne_zero 2 ndomN
 have ff:=pow_ne_zero 4 fn
 have a:=vdvd i x (mul_ne_zero (mul_ne_zero an r) (mul_ne_zero mn ff)) y.move_div
 rw[←y.dd2,vpow i x y.dn,vmul i x (mul_ne_zero an r) (mul_ne_zero mn ff),
   vmul i x an r,vmul i x mn ff,vpow i x fn,vpow i x ndomN] at a
 have h:=y.moving_defect_flux i x nt nm d
 omega
end AbRow
end
section
theorem inv_row47 (a b c t n v P Q R:K[X])
  (row:a*v+b*n^2=t^2*c)
  (p:P^2=(a*c).derivative)
  (q:Q^2=(a*b).derivative)
  (r:R^2=(b*c).derivative):
  t^4*(P^2+Q*R)^2=Q^4*(n^4+t^2*v)+Q^2*a*b*t^2*v.derivative+a^4*v.derivative^2:=by
 have E1:(a*b)*n^2+a^2*v=t^2*(a*c):=by linear_combination a*row
 have E2:(a*b)*v+b^2*n^2=t^2*(b*c):=by linear_combination b*row
 have e1:=congrArg derivative E1
 have e2:=congrArg derivative E2
 rw[derivative_add,derivative_mul (f:=a*b),←q,derivative_square,mul_zero,add_zero,
  derivative_mul (f:=a^2),derivative_square,zero_mul,zero_add,
  derivative_mul (f:=t^2),derivative_square,zero_mul,zero_add,←p] at e1
 rw[derivative_add,derivative_mul (f:=a*b),←q,derivative_mul (f:=b^2),
  derivative_square,derivative_square,zero_mul,mul_zero,zero_add,add_zero,
  derivative_mul (f:=t^2),derivative_square,zero_mul,zero_add,←r] at e2
 have E:=congrArg (fun x:K[X]=>x^2) e1
 change (Q^2*n^2+a^2*v.derivative)^2=(t^2*P^2)^2 at E
 rw[add_pow_char _ _ 2] at E
 rw[add_pow_char _ _ 2]
 linear_combination -E-Q^2*t^2*e2
theorem inv_pure47 (a b t N W V Fp A G μ q l H:K[X]) (nn:N≠0)
  (hl:H*l=N) (Wf:l*W=Fp^4)
  (jet:t^2*l^4*V=N^2*μ*Fp^4)
  (id:t^4*(H^2*A)^2=q^4*(H^3*W)+q^2*a*(H*b)*t^2*V+a^4*V^2)
  (qq:(q*l)^2=μ*a*(b*l)+N*G^2):
  (t^4*l^2*A)^2=(q*l*G*Fp^2*t^2)^2+μ^2*a^4*Fp^8:=by
 have x:t^4*l^8*(H^3*W)=t^4*l^4*N^3*Fp^4:=by rw[←hl,←Wf];ring
 have y:t^4*l^8*(q^2*a*(H*b)*t^2*V)=t^4*l^3*q^2*a*b*N^3*μ*Fp^4:=by
  rw[←hl] at jet ⊢
  linear_combination t^4*l^4*q^2*a*(H*b)*jet
 have y2:t^4*l^8*V^2=N^4*μ^2*Fp^8:=by
  rw[show t^4*l^8*V^2=(t^2*l^4*V)^2 by ring,jet];ring
 have e:(q*l)^2+μ*a*(b*l)=N*G^2:=by
  rw[qq,add_comm (μ*a*(b*l)),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have z:l^8*H^4=l^4*N^4:=by rw[←hl];ring
 apply mul_left_cancel₀ (pow_ne_zero 4 nn)
 linear_combination t^4*l^8*id+q^4*x+y+a^4*y2-t^8*A^2*z+
  (q*l)^2*t^4*N^3*Fp^4*e
end
section
include g in
theorem wz_ne47 (z:K) (hz:z∈S):s.wz z≠0:=by
 intro n
 apply f.noRoot z hz (g.nz z) _ g.tn
 rw[g.row_actual z hz,n,mul_zero]
namespace Parts
include g in
theorem zw_cap60 (z:K):(r.l*s.wz z).natDegree+4*r.l.natDegree≤721516:=by
 have b:=part_deg (n:=721516-5*r.l.natDegree) (A:=s.W)
  (fun i=>by have:=g.W60 r i;omega) (z^q) 4
 have h:s.wz z=part s.W (C (z^q)^4):=by
  rw[wz,zc47,←pow_mul]
 rw[h]
 have d:=natDegree_mul_le (p:=r.l) (q:=part s.W (C (z^q)^4))
 have:=r.ld
 omega
include g in
theorem zw_small (z:K):(r.l*s.wz z).natDegree≤721516:=by
 have:=zw_cap60 (r:=r) g z;omega
include g in
theorem fn (z:K) (hz:z∈S):p.FF z≠0:=by
 by_cases n:p.BB z=0
 ·intro a
  have d:r.l*s.wz z≠0:=mul_ne_zero (AbRow.low (r:=r)) (wz_ne47 (g:=g) z hz)
  apply d;rw[p.zw,n,a];simp
 ·exact (ab_small _ _ _ (p.zw z) (zw_small g z) n).1
theorem fd (z:K):g.t∣(p.FF z)^2:=by
 rw[FF,part,add_pow_char _ _ 2,mul_pow]
 exact dvd_add (p.adiv g _) (dvd_mul_of_dvd_right (p.adiv g _) _)
include g in
theorem pair (z y:K):p.FF z*p.BB y=p.FF y*p.BB z:=by
 unfold FF BB part
 linear_combination (C (y^q)-C (z^q))*p.pair_AB g 0 1
end Parts
theorem pure_impossible47 (T A0 l Fq μ a G Q:K[X])
  (tn:T≠0) (gn:G≠0) (qn:Q≠0) (fn:Fq≠0) (vd:T∣Fq^2)
  (fd:4*Fq.natDegree+4*l.natDegree≤729256) (ad:a.natDegree≤320553+G.natDegree) (ld:l.natDegree≤85234)
  (cap:A0.natDegree≤2*(320553+G.natDegree)) (md:μ.natDegree=0)
  (qd:Q.natDegree=1048576+G.natDegree)
  (e:(T^4*l^2*A0)^2=(Q*G*Fq^2*T^2)^2+μ^2*a^4*Fq^8):False:=by
 have eq:(Q*G*Fq^2*T^2)^2=(T^4*l^2*A0)^2+μ^2*a^4*Fq^8:=by
  rw[e,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have v:=natDegree_add_le ((T^4*l^2*A0)^2) (μ^2*a^4*Fq^8)
 rw[←eq,natDegree_pow,natDegree_mul (mul_ne_zero (mul_ne_zero qn gn) (pow_ne_zero _ fn))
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
namespace AbRow
variable {g:s.Square} {p:Parts (s:=s) r} {z:K}
variable (y:AbRow g p z)
def orig:=delta y.σ*loc (off y.σ)^2*y.w.C0
-- A triple label contributes three middle contacts. Removing the
-- one simple locator factor leaves at least two orders in m. Differentiating
-- the product defining g squared therefore leaves a root of g.
theorem gTriple67:y.D.n3≤y.w.g.natDegree:=by
 let H:=Finset.univ.filter fun j:I=>3≤y.D.k j
 have div:loc H∣y.w.g:=by
  let i:=algebraMap K (AlgebraicClosure K)
  apply at4_dvd47 i (loc_nonzero _)
  intro x gn
  by_cases pos:0<v4 i x (loc H)
  case neg=>exact (le_of_not_gt pos).trans (vnn ..)
  have dv:loc H∣Ndom:=by
   rw[v_univ47]
   exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  have upper:=vdvd i x ndomN dv
  have simple:=vnode i x
  obtain ⟨j,hj,hx⟩:=vloc i x pos
  have jk:3≤y.D.k j:=(Finset.mem_filter.mp hj).2
  let ℓ:K[X]:=X-C (BinaryIRSProfile.domain j)
  have yn:ℓ≠0:=X_sub_C_ne_zero _
  have yl:0<v4 i x ℓ:=by
   apply (vroot i x yn).mpr
   rw[hx,veval];simp[ℓ]
  have prod:=mul_ne_zero ndomN y.w.m0
  have bn:y.D.gj 1≠0:=left_ne_zero_of_mul (show y.D.gj 1*loc (Fourth47.low y.D)^2≠0 by
   rw[y.w.mm];exact prod)
  have d:ℓ^3∣y.D.gj 1:=(pow_dvd_pow _ (by omega:3≤2*y.D.k j-3)).trans
    (B6407HighThreeProfile.native_middle_contact (D:=y.D) j)
  have v:=vdvd i x bn d
  rw[vpow i x yn] at v
  have m:=(a4 i x (y.D.gj 1)).mul (a40 i x (loc (Fourth47.low y.D)^2))
  rw[y.w.mm] at m
  have mb:=m prod
  rw[vmul i x ndomN y.w.m0] at mb
  have h:=((a40 i x (y.D.gj 2)).mul (a4 i x y.w.m)).deriv
  rw[←y.w.gg] at h
  have b:=h (pow_ne_zero _ gn)
  rw[vpow i x gn] at b
  omega
 have a:=natDegree_le_of_dvd div y.w.gn
 unfold KerD45Data.n3
 exact (loc_deg H).symm.le.trans a

theorem kg67:cost y.D+r.l.natDegree≤320553+y.w.g.natDegree:=by
 have sh:=y.w.width63
 rw[←y.lh] at sh
 have v:=(y.w.guard47 y.unpaid).2.2.2.2.1
 have tr:=y.gTriple67
 omega
theorem opcap:y.orig.natDegree≤2*(320553+y.w.g.natDegree):=by
 have kg:=y.kg67
 obtain ⟨_,l,_,_,_,t⟩:=y.acaps
 have sh:=y.w.cap.short
 have wt:=y.w.weight50
 rw[←y.lh] at wt
 rw[←y.lh] at sh
 have v:=(y.w.guard47 y.unpaid).2.2.2.2.1
 have b:=y.w.cd
 rw[←y.lh] at b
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
 have fd:=Parts.zw_cap60 (s:=s) (r:=r) g z
 rw[w,natDegree_pow] at fd
 have eq:=inv_row47 (f.a z) (f.H*f.b z) (f.c z) g.t (g.nz z)
  (part s.V (C (z^q)^4)) y.w.p y.w.q y.w.r (g.row_actual_v z y.hz)
  (by rw[y.a,y.q0];exact y.w.p2) (by rw[y.a,y.b];exact y.w.q2)
  (by rw[y.b,y.q0];exact y.w.r2)
 have ck:y.w.p^2+y.w.q*y.w.r=f.H^2*y.orig:=by rw[y.w.ck,y.hh,orig];ring
 rw[ck,←g.wz_main z] at eq
 have mb:y.w.m=f.b z*r.l:=by
  apply mul_right_cancel₀ y.w.en
  rw[←y.c.m2,y.mm,E]
 have qq:(y.w.q*r.l)^2=Ndom.derivative*f.a z*(f.b z*r.l)+Ndom*y.w.g^2:=by
  rw[y.w.md,y.a,←mb,y.lh,y.w.qq]
 have iv:=inv_pure47 _ _ _ _ _ _ _ _ _ _ _ _ _ ndomN r.hl w
  (vder (g:=g) (p:=p) (z:=z)) eq qq
 obtain ⟨_,l,_⟩:=y.acaps
 have a:(f.a z).natDegree≤320553+y.w.g.natDegree:=by
  rw[y.a]
  exact (degABC _).1.trans ((Nat.le_add_right _ _).trans y.kg67)
 exact pure_impossible47 g.t y.orig r.l (p.FF z) Ndom.derivative (f.a z) y.w.g y.w.Q
  g.tn y.w.gn y.w.nQ fn (p.fd g z) (fd.trans (by decide)) a l y.opcap (by rw[y.w.md,natDegree_C])
  (y.w.deg_Q y.w.gn) (by rw[Twin.Q,←y.lh];exact iv)
end AbRow
namespace Parts
include g
theorem tmin {z:K} (y:AbRow g p z):691168≤2*g.t.natDegree:=by
 by_contra! h
 have b (j:Fin 2):p.B j=0:=by by_contra n;have:=p.degree_B g j n;omega
 apply y.bb
 simp[BB,part,b]
theorem bd {z:K} (y:AbRow g p z) (j:Fin 2):
  4*(p.B j).natDegree+691168≤2*g.t.natDegree:=by
 by_cases n:p.B j=0
 ·rw[n,natDegree_zero];exact p.tmin g y
 ·have:=p.degree_B g _ n;omega
theorem bdz {z:K} (y:AbRow g p z):
  4*(p.BB z).natDegree+691168≤2*g.t.natDegree:=by
 have b:=natDegree_add_le (p.B 0) (C (z^q)*p.B 1)
 have t:=natDegree_mul_le (p:=C (z^q)) (q:=p.B 1)
 rw[natDegree_C] at t
 have b0:=p.bd g y 0
 have b1:=p.bd g y 1
 unfold BB part
 omega
theorem fdz {z:K} (y:AbRow g p z):(p.FF z).natDegree≤714480:=by
 have a:=(ab_small _ _ _ (p.zw z) (zw_small g z) y.bb).2
 have b:=p.bdz g y
 have t:=g.tt60
 omega
end Parts
end
end Square
end Span47
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitGroupOfFourthAbFibre47
