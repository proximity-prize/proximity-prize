import ProximityPrize.SubmissionBinaryLower.FourthAb47
import ProximityPrize.SubmissionBinaryLower.RootBudget67
set_option Elab.async false
set_option linter.all false
section UnitGroupOfFourthGHard47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
section
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace TD
variable {f} (s:f.TD)
namespace ueG
variable {u v:K->K[X]} {i j:ℕ}
lemma mono (a:ueG S i u) (k:i<=j):ueG S j u:=by
 intro n
 obtain⟨p,h,e⟩:=a n
 exact⟨p,h.trans k,e⟩
lemma congr (b:ueG S i u) (k: ∀z∈S,u z=v z):ueG S i v:=by
 intro n
 obtain⟨p,h,e⟩:=b n
 exact⟨p,h,fun z a=>by rw[<-k z a,e z a]⟩
lemma const (a:K[X]):ueG S 0 (fun _=>a):=by
 intro n
 exact⟨C (a.coeff n),by simp,fun _ _=>(eval_C).symm⟩
lemma scalar (m:ℕ):ueG S m (fun z=>C (z^m)):=by
 intro n
 by_cases e:n=0
 ·exact⟨X^m,by simp,fun z _=>by rw[coeff_C];simp[e]⟩
 exact⟨0,by simp,fun z _=>by rw[coeff_C];simp[e]⟩
lemma add (b:ueG S i u) (c:ueG S j v):
  ueG S (max i j) (fun z=>u z+v z):=by
 intro n
 obtain⟨p,h,e⟩:=b n
 obtain⟨r,h',e'⟩:=c n
 refine⟨p+r,(natDegree_add_le _ _).trans (max_le_max h h'),?_⟩
 intro z a
 simp only[coeff_add,eval_add,e z a,e' z a]
lemma mul (c:ueG S i u) (d:ueG S j v):
  ueG S (i+j) (fun z=>u z*v z):=by
 intro n
 choose p h e using c
 choose r h' e' using d
 refine⟨∑ a∈_root_.Finset.HasAntidiagonal.antidiagonal n,p a.1*r a.2,?_,?_⟩
 ·apply natDegree_sum_le_of_forall_le
  exact fun a _=>natDegree_mul_le.trans (Nat.add_le_add (h _) (h' _))
 ·intro z b
  simp only[coeff_mul,eval_finsetSum,eval_mul,e _ z b,e' _ z b]
lemma deriv (a:ueG S i u):ueG S i (fun z=>(u z).derivative):=by
 intro n
 obtain⟨p,h,e⟩:=a (n+1)
 refine⟨p*C ((n+1:ℕ):K),natDegree_mul_le.trans (by simpa using h),?_⟩
 intro z b
 simp[coeff_derivative,e z b,mul_comm]
lemma pow (a:ueG S i u) (m:ℕ):ueG S (m*i) (fun z=>(u z)^m):=by
 induction m with
 | zero=>simpa only[zero_mul,pow_zero] using (const (S:=S) 1)
 | succ m ih=>simpa only[Nat.succ_mul,pow_succ] using ih.mul a
lemma interpolate (e:ueG S i u) {T:Finset K} (c:T⊆S) (b:i< T.card)
  (t:K) (d:t∈S):
  u t = ∑ z∈T,C ((Lagrange.basis T id z).eval t)*(u z):=by
 apply Polynomial.ext
 intro n
 obtain⟨p,pd,pe⟩:=e n
 have a:=Lagrange.eq_interpolate (s:=T) (v:=id) (f:=p)
  (Function.injective_id.injOn) ((degree_le_natDegree).trans_lt (by exact_mod_cast pd.trans_lt b))
 have h:=congrArg (fun p:K[X]=>p.eval t) a
 simp only[Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,id_eq] at h
 simp only[finsetSum_coeff,coeff_C_mul,pe t d]
 rw[h]
 exact Finset.sum_congr rfl fun z g=>by rw[pe z (c g),mul_comm]
end ueG
end TD
end
end ubr
end
section
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
section
open TD
private lemma mlb {a b c H n t p:K[X]}
  (g:a≠0) (l:a.natDegree+2*t.natDegree+1714555<=H.natDegree)
  (bd:b.natDegree<=382597) (s:c.natDegree<=2479745+H.natDegree) (x:H.natDegree<=2097152)
  (y:p.natDegree<=1048575) (e:a*n^4+H*b*n^2+c*t^2=0):
  (a*(t*p+n)).natDegree+620731<H.natDegree:=by
 have k:a.natDegree+n.natDegree+620731<H.natDegree:=by
  by_cases f:n=0
  ·rw[f,natDegree_zero];omega
  have d:a*n^4= -(H*b*n^2+c*t^2):=by linear_combination e
  have m:=congrArg natDegree d
  rw[natDegree_mul g (pow_ne_zero _ f),natDegree_pow,natDegree_neg] at m
  have o:=natDegree_add_le (H*b*n^2) (c*t^2)
  have h:=natDegree_mul_le (p:=H*b) (q:=n^2)
  have r:=natDegree_mul_le (p:=H) (q:=b)
  have j:=natDegree_mul_le (p:=c) (q:=t^2)
  rw[natDegree_pow] at h j
  omega
 have u:=natDegree_mul_le (p:=a) (q:=t*p+n)
 have v:=natDegree_add_le (t*p) n
 have w:=natDegree_mul_le (p:=t) (q:=p)
 omega
lemma l6E {a b c H J p:K[X]} (l:a≠0)
  (s:a.natDegree+1714555<=H.natDegree) (bd:b.natDegree<=382597) (v:c.natDegree<=2479745+H.natDegree)
  (M:H.natDegree<=2097152) (O:Squarefree H) (P:p.natDegree<=1048575)
  (S:H.natDegree<=J.natDegree+620731) (q:J∣H)
  (L:J^3∣a*p^4+H*b*p^2+c) (G:a*p^4+H*b*p^2+c≠0)
  (N T:K[X]) (j:T≠0) (o:a*N^4+H*b*T^2*N^2+c*T^4=0):False:=by
 obtain⟨g,n,t,gn,XA,e,e'⟩:=bcR (A:=N) (B:=T) (Or.inr j)
 have f:t≠0:=by intro h;rw[e',h,mul_zero] at j;exact j rfl
 have r:a*n^4+H*b*t^2*n^2+c*t^4=0:=by
  apply mul_left_cancel₀ (pow_ne_zero 4 gn)
  rw[e,e'] at o
  linear_combination o
 have C:t^2∣a*n^4:=⟨-(H*b*n^2+c*t^2),by linear_combination r⟩
 obtain⟨A,hA⟩:=(XA.symm.pow).dvd_of_dvd_mul_right C
 have d:A≠0:=by intro h;rw[hA,h,mul_zero] at l;exact l rfl
 have m:A*n^4+H*b*n^2+c*t^2=0:=by
  apply mul_left_cancel₀ (pow_ne_zero 2 f)
  rw[hA] at r
  linear_combination r
 have w:A.natDegree+2*t.natDegree+1714555<=H.natDegree:=by
  rw[hA,natDegree_mul (pow_ne_zero _ f) d,natDegree_pow] at s
  omega
 let W:=t*p+n
 have E:t^2*(a*p^4+H*b*p^2+c)=A*W^4+H*b*W^2:=by
  unfold W
  rw[hA,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  linear_combination -m+c*t^2*CharTwo.two_eq_zero (R:=K[X])
 have Q:W≠0:=by
  intro h
  apply(mul_ne_zero (pow_ne_zero 2 f) G)
  rw[E,h];ring
 have x:J∣A*W^4:=by
  have D:J∣A*W^4+H*b*W^2:=E ▸ dvd_mul_of_dvd_right
   ((dvd_pow_self J (by decide:3≠0)).trans L) (t^2)
  have h:=dvd_sub D (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left q b) (W^2))
  rw[show A*W^4+H*b*W^2-H*b*W^2=A*W^4 by ring] at h
  exact h
 have y:J∣(A*W)^4:=x.trans ⟨A^3,by ring⟩
 have z:=((O.squarefree_of_dvd q).dvd_pow_iff_dvd (by decide:4≠0)).mp y
 have k:=natDegree_le_of_dvd z (mul_ne_zero d Q)
 unfold W at k
 have u:=mlb d w bd v M P m
 omega
end
section
lemma lrU (D:kA) (i:I) (h:3<=D.k i) (Yp:K[X])
 (g:Yp.eval (BinaryIRSProfile.domain i)=D.y i):
 (X-C (BinaryIRSProfile.domain i))^5∣D.gj 0+D.gj 2*Yp^4+D.gj 1*Yp^2:=by
 let π:=X-C (BinaryIRSProfile.domain i)
 let y:=D.y i
 have f:π∣Yp+C y:=dvd_iff_isRoot.mpr (by rw[IsRoot,eval_add,eval_C,g];exact CharTwo.add_self_eq_zero _)
 have a:π^1∣D.gj 2:=(pow_dvd_pow _ (by omega:1<=2*D.k i-5)).trans (D.utB i)
 have b:π^3∣D.gj 1:=(pow_dvd_pow _ (by omega:3<=2*D.k i-3)).trans
   (ujA.ul2 (D:=D) i)
 have c:π^5∣D.gj 2*C y^4+D.gj 1*C y^2+D.gj 0:=
  (pow_dvd_pow _ (by omega:5<=2*D.k i-1)).trans (blJ D i)
 have d:π^5∣D.gj 2*(Yp+C y)^4:=by
  rw[show (5:ℕ)=1+4 from rfl,pow_add]
  exact mul_dvd_mul a (pow_dvd_pow_of_dvd f 4)
 have e:π^5∣D.gj 1*(Yp+C y)^2:=by
  rw[show (5:ℕ)=3+2 from rfl,pow_add]
  exact mul_dvd_mul b (pow_dvd_pow_of_dvd f 2)
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2] at d
 rw[add_pow_char _ _ 2] at e
 convert dvd_add (dvd_add d e) c using 1
 linear_combination -(D.gj 2*C y^4+D.gj 1*C y^2)*CharTwo.two_eq_zero (R:=K[X])
lemma lrZ (A B:Finset I) (h:loc B∣loc A) {P:K[X]}
 (a:loc A^3∣P) (b:loc B^5∣P):loc A^3*loc B^2∣P:=by
 obtain⟨Q,e⟩:=h
 have c:IsRelPrime (loc B) Q:=IsRelPrime.of_squarefree_mul (by rw[<-e];exact cpr _)
 have q:Q^3∣P:=(pow_dvd_pow_of_dvd (show Q∣loc A from ⟨loc B,by rw[e,mul_comm]⟩) 3).trans a
 rw[e,show (loc B*Q)^3*loc B^2=loc B^5*Q^3 by ring]
 exact c.pow.mul_dvd b q
lemma lYZ (D:kA) (A:Finset I) (Yp:K[X])
  (c:A=ugY D) (d: ∀i∈A,Yp.eval (BinaryIRSProfile.domain i)=D.y i):
  loc A∣D.gj 1 /\
  loc A^3∣D.gj 0+D.gj 2*Yp^4+D.gj 1*Yp^2 /\
  loc A^2∣Mi D 1+(D.gj 1*Yp).derivative /\
  loc A^4∣Mi D 0+Mi D 1*Yp^2+Mi D 2*Yp^4+
   ((D.gj 2*Yp^4+D.gj 1*Yp^2+D.gj 0)*Yp).derivative:=by
 have h (i:I) (a:i∈A):2<=D.k i:=(Finset.mem_filter.mp (c ▸ a:i∈ugY D)).2
 have b (i:I) (a:i∈A):=ftn D i (h i a) Yp (d i a)
 refine⟨?_,umV _ _ (fun i a=>(b i a).1),
  umV _ _ (fun i a=>(b i a).2.1),umV _ _ (fun i a=>(b i a).2.2)⟩
 rw[<-pow_one (loc A)]
 apply umV
 intro i a
 rw[pow_one]
 exact dvd_iff_isRoot.mpr (upT i (h i a))
lemma lYV (D:kA) (A:Finset I) (Yp:K[X])
  (c:A=ugY D) (d: ∀i∈A,Yp.eval (BinaryIRSProfile.domain i)=D.y i):
  let J:=loc (A∩D.Az)
  (loc A).natDegree<=J.natDegree+620731/\J∣loc A/\J∣D.P+Yp/\J^3∣D.f1.eval D.P:=by
 intro J
 have b (i:I) (a:i∈A∩D.Az):i∈ugY D:=
  c ▸ (Finset.mem_inter.mp a).1
 refine⟨?_,?_,?_,?_⟩
 ·have u:=Finset.card_union_add_card_inter A D.Az
  have m:(A∪D.Az).card<=2097152:=
   (Finset.card_le_univ _).trans (by rw[ahk.ahW];decide)
  have k:1476421<=D.Az.card:=le_trans (by decide) D.hAz_card
  unfold J;rw[ada,ada];omega
 ·rw[<-pow_one J]
  apply umV
  intro i a
  rw[pow_one]
  exact atn i A (Finset.mem_inter.mp a).1
 ·rw[<-pow_one J]
  apply umV
  intro i a
  obtain⟨ha,hb⟩:=Finset.mem_inter.mp a
  rw[pow_one,dvd_iff_isRoot,IsRoot,eval_add,d i ha,D.hagree i hb,CharTwo.add_self_eq_zero]
 ·apply umV
  intro i a
  have h:2<=D.k i:=(Finset.mem_filter.mp (b i a)).2
  exact(pow_dvd_pow _ (by omega:3<=2*D.k i-1)).trans
    (D.cpb i (Finset.mem_inter.mp a).2)
lemma lYW (D:kA) (A:Finset I) (b:K[X]) (l:D.gj 1=loc A*b)
  (e:A=ugY D) (cap:cost D+(D.n0+D.n1)<=382597):
  (D.gj 2).natDegree<=382597/\b.natDegree<=382597/\(D.gj 0).natDegree<=4576897 /\
  (Mi D 0).natDegree<=5625471/\(Mi D 1).natDegree<=3528321/\(Mi D 2).natDegree<=1431171:=by
 obtain⟨a,d,c⟩:=afM D
 have h:b.natDegree<=382597:=by
  by_cases f:b=0
  ·simp[f]
  have s:=D.asJ
  rw[l,natDegree_mul (Ox _) f,ada,e,uk0] at d
  norm_num[wY,N] at s d
  omega
 have g:=D.ulA 0
 have j:=D.ulA 1
 have k:=D.ulA 2
 unfold cost at *
 norm_num[Mi,ujX,wY] at a c cap g j k ⊢
 omega
end
section
private lemma mld (D:kA) (A B:Finset I) (b:K[X])
  (m:D.gj 1=loc A*b) (a:A=ugY D)
  (l:B=Finset.univ.filter (fun j:I=>3<=D.k j))
  (cap:cost D+(D.n0+D.n1)<=(min 329778 (319555+21*D.n3/100))+D.n3):
  loc B∣D.gj 2/\loc B^2∣b /\
  (D.gj 2).natDegree<=(min 329778 (319555+21*(loc B).natDegree/100))+(loc B).natDegree/\b.natDegree<=(min 329778 (319555+21*(loc B).natDegree/100))+(loc B).natDegree:=by
 have n:(loc B).natDegree=D.n3:=by
  rw[l]
  unfold kA.n3
  exact ada (Finset.univ.filter (fun j:I=>3<=D.k j))
 have c (i:I) (h:i∈B):3<=D.k i:=by rw[l] at h;exact(Finset.mem_filter.mp h).2
 refine⟨?_,?_,?_,?_⟩
 ·rw[<-pow_one (loc B)]
  apply umV
  intro j f
  have:=c j f
  exact(pow_dvd_pow _ (by omega:1<=2*D.k j-5)).trans (D.utB j)
 ·have e:loc B^3∣loc A*b:=by
   rw[<-m]
   apply umV
   intro j f
   have:=c j f
   exact(pow_dvd_pow _ (by omega:3<=2*D.k j-3)).trans
    (ujA.ul2 (D:=D) j)
  obtain⟨p,hp⟩:=e
  have d:loc A∣loc B*p:=by
   apply((cpr A).dvd_pow_iff_dvd (by decide:3≠0)).mp
   rw[mul_pow]
   exact⟨b*p^2,by rw[<-mul_assoc,hp];ring⟩
  obtain⟨r,hr⟩:=d
  exact⟨r,mul_left_cancel₀ (Ox A) (by rw[hp,show loc B^3*p=loc B^2*(loc B*p) by ring,hr];ring)⟩
 ·have:=(afM D).1
  omega
 ·by_cases g:b=0
  ·simp[g]
  have d:=(afM D).2.1
  have s:=D.asJ
  rw[m,natDegree_mul (Ox _) g,ada,a,uk0] at d
  norm_num[wY,N] at s d
  omega
lemma hA7 (S:Finset K) (q:ℕ) (D:K->kA) (A:Finset I)
  (Y0 Y1:K[X]) (hd:1975069<=A.card)
  (l: ∀z∈S,A=ugY (D z))
  (U: ∀z∈S,∀i∈A,(Y0+C (z^q)*Y1).eval (BinaryIRSProfile.domain i)=(D z).y i)
  (cap: ∀z∈S,cost (D z)+((D z).n0+(D z).n1)<=382597)
  (B:Finset I) (W:∀z∈S,B=Finset.univ.filter (fun j:I=>3<=(D z).k j))
  (sh:∀z∈S,cost (D z)+((D z).n0+(D z).n1)<=(min 329778 (319555+21*(D z).n3/100))+(D z).n3)
  (jS:∀z∈S,0<=(D z).n0+(D z).n1->cost (D z)+((D z).n0+(D z).n1)<=min ((686392-((D z).n0+(D z).n1))/2) ((319555000-278*((D z).n0+(D z).n1)+210*(D z).n3)/1000)+(D z).n3)
  (V:∀x∈S,94000+(denominator ((D x).gj 2)).natDegree <
    cost (D x)+((D x).n0+(D x).n1) -> ∀z∈S,cost (D z)+((D z).n0+(D z).n1)<=342071):
  ∃ f:ubr S q,∃ r:f.abH,f.H=loc A/\f.roots52=loc B /\
   (∀z∈S,r.M0 z=Mi (D z) 0/\r.M1 z=Mi (D z) 1/\r.M2 z=Mi (D z) 2/\r.P z=(D z).P) /\
   ∀z∈S,f.a z=(D z).gj 2/\f.H*f.b z=(D z).gj 1/\f.c z=(D z).gj 0:=by
 classical
 let b:=fun z=>(D z).gj 1/loc A
 let O:=fun z=>Y0+C (z^q)*Y1
 let J:=fun z=>loc (A∩(D z).Az)
 have s (z:K) (e:z∈S):=lYZ (D z) A (O z) (l z e) (U z e)
 have n (z:K) (e:z∈S):=lYV (D z) A (O z) (l z e) (U z e)
 have Q (z:K) (e:z∈S):(D z).gj 1=loc A*b z:=
  (EuclideanDomain.mul_div_cancel' (Ox _) (s z e).1).symm
 have u (z:K) (e:z∈S):=lYW (D z) A (b z) (Q z e) (l z e) (cap z e)
 have ub:(loc A).natDegree<=2097152:=by
  rw[ada]
  exact(Finset.card_le_univ A).trans (by rw[ahk.ahW];decide)
 have fp (z:K) (e:z∈S):
   J z^3∣(D z).gj 2*(D z).P^4+loc A*b z*(D z).P^2+(D z).gj 0:=by
  rw[<-Q z e,<-cY0]
  exact(n z e).2.2.2
 have fn (z:K) (e:z∈S):
   (D z).gj 2*(D z).P^4+loc A*b z*(D z).P^2+(D z).gj 0≠0:=by
  rw[<-Q z e,<-cY0]
  exact(D z).u0K
 have G (z:K) (e:z∈S):((D z).gj 0).natDegree<=2479745+(loc A).natDegree:=by
  have:=cap z e
  have c:=(afM (D z)).2.2
  have g:=(D z).asJ
  unfold wY at c
  unfold N at g
  rw[ada,l _ e,uk0]
  omega
 have t (z:K) (e:z∈S):((D z).gj 2).natDegree+1714555<=(loc A).natDegree:=by
  have wd:=cap z e
  have a:=(afM (D z)).1
  have g:=(D z).asJ
  unfold N at g
  rw[ada,l _ e,uk0]
  omega
 have v (z:K) (e:z∈S):
   ((D z).gj 2).natDegree+2097152<=(min 329778 (319555+21*(loc B).natDegree/100))+(loc B).natDegree+(loc A).natDegree:=by
  have h:=(afM (D z)).1
  have m:=sh z e
  have g:=(D z).asJ
  unfold N at g
  have E:(loc B).natDegree=(D z).n3:=by
   rw[W _ e]
   unfold kA.n3
   exact ada (Finset.univ.filter (fun j:I=>3<=(D z).k j))
  rw[E,ada,l _ e,uk0]
  omega
 have wb (z:K) (e:z∈S):
   ((D z).gj 0).natDegree<=2097148+(min 329778 (319555+21*(loc B).natDegree/100))+(loc B).natDegree+(loc A).natDegree:=by
  have h:=(afM (D z)).2.2
  unfold wY at h
  have m:=sh z e
  have g:=(D z).asJ
  unfold N at g
  have E:(loc B).natDegree=(D z).n3:=by
   rw[W _ e]
   unfold kA.n3
   exact ada (Finset.univ.filter (fun j:I=>3<=(D z).k j))
  rw[E,ada,l _ e,uk0]
  omega
 have L (z:K) (e:z∈S) (hi:0<=2097152-(loc A).natDegree):
   ((D z).gj 2).natDegree+2097152<=min ((686392-(2097152-(loc A).natDegree))/2) ((319555000-278*(2097152-(loc A).natDegree)+210*(loc B).natDegree)/1000)+(loc B).natDegree+(loc A).natDegree /\
   ((D z).gj 0).natDegree<=2097148+min ((686392-(2097152-(loc A).natDegree))/2) ((319555000-278*(2097152-(loc A).natDegree)+210*(loc B).natDegree)/1000)+(loc B).natDegree+(loc A).natDegree /\
   (b z).natDegree<=min ((686392-(2097152-(loc A).natDegree))/2) ((319555000-278*(2097152-(loc A).natDegree)+210*(loc B).natDegree)/1000)+(loc B).natDegree:=by
  have E:(loc B).natDegree=(D z).n3:=by
   rw[W _ e]
   unfold kA.n3
   exact ada (Finset.univ.filter (fun j:I=>3<=(D z).k j))
  have hd:=(D z).asJ
  unfold N at hd
  rw[E,ada,l _ e,uk0]
  rw[ada,l _ e,uk0] at hi
  have w:2097152-((D z).n2+(D z).n3)=(D z).n0+(D z).n1:=by clear*-hd;omega
  rw[w]
  have wa:=jS z e (Nat.zero_le _)
  have d:=afM (D z)
  have db:(b z).natDegree<=cost (D z)+((D z).n0+(D z).n1):=by
   by_cases bn:b z=0
   ·simp[bn]
   have F:=d.2.1
   rw[Q z e,natDegree_mul (Ox _) bn,ada,l _ e,uk0] at F
   unfold wY at F
   omega
  unfold wY at d
  clear*-d db wa hd
  generalize min ((686392-((D z).n0+(D z).n1))/2) ((319555000-278*((D z).n0+(D z).n1)+210*(D z).n3)/1000)=M at wa ⊢
  omega
 have p (z:K) (e:z∈S):loc B∣loc A:=by
  rw[<-pow_one (loc B)]
  apply umV
  intro i hi
  rw[pow_one]
  apply atn
  rw[W z e] at hi
  rw[l z e]
  have h:3<=(D z).k i:=(Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,by omega⟩
 have R (z:K) (e:z∈S):loc A^3*loc B^2∣
     (D z).gj 0+(D z).gj 2*(O z)^4+loc A*b z*(O z)^2:=by
  rw[<-Q z e]
  apply lrZ A B (p z e) (s z e).2.1
  apply umV
  intro j hj
  rw[W z e] at hj
  have k:3<=(D z).k j:=(Finset.mem_filter.mp hj).2
  apply lrU _ _ k
  apply U z e
  rw[l z e]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
 let f:ubr S q:=
  ⟨fun z=>(D z).gj 2,b,fun z=>(D z).gj 0,loc A,Y0,Y1,Ox _,
   by rw[ada];exact hd,ub,cpr _,fun z _=>(D z).GV,
   fun z e=>(u z e).1,fun z e=>(u z e).2.1,fun z e=>(u z e).2.2.1,
   G,fun z e=>by rw[<-Q z e];exact(s z e).2.1,
   t,fun z e=>l6E (D z).GV (t z e) (u z e).2.1 (G z e)
    ub (cpr _) (D z).hPdeg (n z e).1 (n z e).2.1
    (fp z e) (fn z e),loc B,
   fun z e=>mld (D z) A B (b z) (Q z e) (l z e) (W z e) (sh z e),v,wb,p,R,L⟩
 have T (z:K) (e:z∈S):f.H.natDegree<=(J z).natDegree+620731:=(n z e).1
 have wc (z:K) (e:z∈S):
   (Mi (D z) 0).natDegree+(2097152-f.H.natDegree)<=5625471 /\
   (Mi (D z) 1).natDegree+(2097152-f.H.natDegree)<=3528321 /\
   (Mi (D z) 2).natDegree+(2097152-f.H.natDegree)<=1431171:=by
  have hh:f.H.natDegree+(D z).n0+(D z).n1=2097152:=by
   change (loc A).natDegree+_+_=_
   rw[ada,l z e,uk0]
   have:=(D z).asJ
   unfold N at *
   omega
  have cc:=cap z e
  have d0:=(D z).ulA 0
  have F:=(D z).ulA 1
  have d2:=(D z).ulA 2
  unfold cost at cc
  norm_num[Mi,ujX,wY] at d0 F d2 cc ⊢
  omega
 have o (x:K) (hx:x∈S) (EV:94000+(denominator (f.a x)).natDegree <
   (f.a x).natDegree+(2097152-f.H.natDegree)) (z:K) (e:z∈S):
   (Mi (D z) 0).natDegree+(2097152-f.H.natDegree)<=5584945 /\
   (Mi (D z) 1).natDegree+(2097152-f.H.natDegree)<=3487795 /\
   (Mi (D z) 2).natDegree+(2097152-f.H.natDegree)<=1390645:=by
  have hh:f.H.natDegree+(D z).n0+(D z).n1=2097152:=by
   change (loc A).natDegree+_+_=_
   rw[ada,l z e,uk0]
   have:=(D z).asJ
   unfold N at *
   omega
  have we:f.H.natDegree+(D x).n0+(D x).n1=2097152:=by
   change (loc A).natDegree+_+_=_
   rw[ada,l x hx,uk0]
   have:=(D x).asJ
   unfold N at *
   omega
  have cc:=V x hx (by
   change 94000+(denominator ((D x).gj 2)).natDegree < ((D x).gj 2).natDegree+(2097152-f.H.natDegree) at EV
   have da:=(afM (D x)).1
   clear*-EV we da
   omega) z e
  have d0:=(D z).ulA 0
  have F:=(D z).ulA 1
  have d2:=(D z).ulA 2
  unfold cost at cc
  norm_num[Mi,ujX,wY] at d0 F d2 cc ⊢
  omega
 let r:f.abH:=
  ⟨loc (Finset.univ \ A),?_,?_,fun z=>(D z).P,J,
  fun z _=>(D z).hPdeg,T,
  fun z e=>(n z e).2.1,fun z e=>(n z e).2.2.1,fp,fn,
  fun z=>Mi (D z) 0,fun z=>Mi (D z) 1,fun z=>Mi (D z) 2,
  fun z e=>(u z e).2.2.2.1,fun z e=>(u z e).2.2.2.2.1,
  fun z e=>(u z e).2.2.2.2.2,
  fun z _=>uif _,fun z _=>uif _,
  fun z _=>uif _,?_,?_,wc,o⟩
 ·exact⟨f,r,rfl,rfl,fun _ _=>⟨rfl,rfl,rfl,rfl⟩,fun z e=>⟨rfl,(Q z e).symm,rfl⟩⟩
 ·rw[show jF=loc Finset.univ by unfold jF;rfl]
  change loc A*loc (Finset.univ \ A)=loc Finset.univ
  unfold loc
  rw[<-Finset.prod_union (Finset.disjoint_left.mpr fun i hi hu=>(Finset.mem_sdiff.mp hu).2 hi),Finset.union_sdiff_of_subset (Finset.subset_univ _)]
 ·rw[ada,Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ,
    ahk.ahW]
  unfold N
  omega
 ·intro z e
  change loc A^2∣Mi (D z) 1+(loc A*b z*O z).derivative
  rw[<-Q z e]
  exact(s z e).2.2.1
 ·intro z e
  change loc A^4∣Mi (D z) 0+Mi (D z) 1*O z^2+Mi (D z) 2*O z^4+
    (((D z).gj 2*O z^4+loc A*b z*O z^2+(D z).gj 0)*O z).derivative
  rw[<-Q z e]
  exact(s z e).2.2.2
end
section
open ucb ucZ ucK ubw
open ukA (uep)
def urN:Prop:=
 TD.ueG S 84 f.a/\TD.ueG S 84 (fun z=>f.H*f.b z) /\
 ∃ r:f.abH,∃κ:ℕ,∀z∈S,∃D:kA,∃s:pX D,
  uqd s/\cost D=κ/\f.a z=D.gj 2/\f.H*f.b z=D.gj 1/\f.c z=D.gj 0 /\
   r.M1 z=Mi D 1/\r.l.natDegree=D.n0+D.n1/\f.roots52.natDegree=D.n3 /\
   r.M0 z=Mi D 0/\r.M2 z=Mi D 2/\r.P z=D.P
lemma urN.restrict {f:ubr S q} (h:f.urN) {U:Finset K} (a:U⊆S):
  (f.restrict a).urN:=by
 obtain⟨pa,pb,r,κ,h⟩:=h
 refine⟨?_,?_,r.restrict a,κ,fun z b=>h z (a b)⟩
 ·intro n
  obtain⟨p,d,e⟩:=pa n
  exact⟨p,d,fun z b=>e z (a b)⟩
 ·intro n
  obtain⟨p,d,e⟩:=pb n
  exact⟨p,d,fun z b=>e z (a b)⟩
private lemma lZZ {b c:I->K} {q:ℕ} {f:Model b c q}
  {z:K} {P:K[X]} {Az:Finset I} (n:Hz f z P Az):
  n.D.gj 2=((f.F.coeff 1).coeff 4).map (evalRingHom z):=by
 have a:n.D.f1.coeff 4=n.D.gj 2:=by simpa only[Fin.val_two] using n.D.ukh 2
 have d:n.D.f1=(ubu f.F z).coeff 1:=by
  rw[<-n.aed]
  unfold lY.kA.f1
  rfl
 rw[<-a,d]
 simp only[ubu,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
private lemma l25 {b c:I->K} {q:ℕ} {f:Model b c q}
  {z:K} {P:K[X]} {Az:Finset I} (n:Hz f z P Az):
  n.D.gj 1=((f.F.coeff 1).coeff 2).map (evalRingHom z):=by
 have a:n.D.f1.coeff 2=n.D.gj 1:=by simpa only[Fin.val_one] using n.D.ukh 1
 have d:n.D.f1=(ubu f.F z).coeff 1:=by
  rw[<-n.aed]
  unfold lY.kA.f1
  rfl
 rw[<-a,d]
 simp only[ubu,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
private lemma fGD {D:kA} (c:¬ujH D):
   924707*cost D+2460846*D.n0+1230349*D.n1<=298224000000+1146553*D.n3:=by
 have d:1000000*((D.W_F:ℤ)-5242874)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-
    1146553*(D.n3:ℤ)-75293*((denominator (D.gj 2)).natDegree:ℤ)<298224000000:=by
  by_contra e
  apply c
  unfold ujH
  iterate 7 right
  left
  have g:=Int.natCast_nonneg (Ef.HV D)
  omega
 have b:=DF.unP _ D.GV
 have a:=(afM D).1
 have f:=D.hWF_lo
 unfold cost at a ⊢
 unfold wY at f a ⊢
 omega
lemma l41 {L M:I->K} {g:Model L M q} {P:K->K[X]} {Az:K->Finset I}
  (hq:q=1\/q=2) (height:mixed q g.F<=42*q) (hs:S.Nonempty)
  (W:kA->Prop)
  (wc: ∀z∈S,∃ d:Hz g z (P z) (Az z),∃ s:pX d.D,
   uqd s/\W d.D):
  ∃ f:ubr S q,f.atD/\f.axo/\f.urN/\∃ r:f.abH,∀z∈S,∃d:Hz g z (P z) (Az z),
   W d.D/\f.a z=d.D.gj 2/\f.H*f.b z=d.D.gj 1/\f.c z=d.D.gj 0 /\
   r.M0 z=Mi d.D 0/\r.M1 z=Mi d.D 1/\r.M2 z=Mi d.D 2/\r.P z=d.D.P /\
   f.H=loc (ugY d.D):=by
 classical
 obtain⟨z,hz⟩:=hs
 choose w s giv keep using wc
 have wi (x:K) (h:x∈S):
   cost (w x h).D+((w x h).D.n0+(w x h).D.n1)<=382597:=by
  have e:=(giv x h).bound
  have d:=e.1
  have n:=e.2.1
  unfold cost wY
  omega
 have R (x:K) (h:x∈S):
   (100*cost (w x h).D+200*((w x h).D.n0+(w x h).D.n1)<=40506382/\250*cost (w x h).D+493*((w x h).D.n0+(w x h).D.n1)<=100600818) /\
    (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)<=1150145+(denominator ((w x h).D.gj 2)).natDegree /\
     (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)<=1048577+(denominator ((w x h).D.gj 2)).natDegree \/
       16*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)<=3555731+7*(denominator ((w x h).D.gj 2)).natDegree)) /\
    1000*cost (w x h).D+1278*(2*(w x h).D.n0+(w x h).D.n1)<=319555000+1210*(w x h).D.n3/\
    cost (w x h).D+((w x h).D.n0+(w x h).D.n1)<=122083+(denominator ((w x h).D.gj 2)).natDegree /\
    u9c (w x h).D:=by
  have bound:=(giv x h).uu3
  obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,bad79,_,sg,_⟩:=giv x h
  have sh:=sg.short41b
  simp only[ucl.pU] at sh
  have p:1000*(((w x h).D.W_F:ℤ)-5242874)+1278*(2*((w x h).D.n0:ℤ)+(w x h).D.n1)<=319555000+1210*((w x h).D.n3:ℤ):=by
   exact_mod_cast sh
  have lo:=(w x h).D.hWF_lo
  have d:=DF.unP _ (w x h).D.GV
  have a:=(afM (w x h).D).1
  have wa: ¬ 297478*1000000<=1000000*(((w x h).D.W_F:ℤ)-5242874)+2434298*((w x h).D.n0:ℤ)+
    1217079*((w x h).D.n1:ℤ)-1122903*((w x h).D.n3:ℤ)-74742*((denominator ((w x h).D.gj 2)).natDegree:ℤ):=by
   intro wj
   apply bad79
   unfold ujH
   iterate 9 right
   left
   right
   left
   clear*-wj
   omega
  have o:=sg.short63
  simp only[ucl.pU] at o
  have t:1000*(((w x h).D.W_F:ℤ)-5242874)+1266*(2*((w x h).D.n0:ℤ)+(w x h).D.n1)<=319953000+1186*((w x h).D.n3:ℤ):=by
   exact_mod_cast o
  clear*-bound p lo wa t
  refine⟨?_,⟨?_,Or.inl ?_⟩,?_,?_,⟨?_,?_,Or.inl ?_⟩⟩<;>unfold cost<;>norm_num[wY] at lo ⊢<;>omega
 have wb (x:K) (h:x∈S):(w x h).D.n0+(w x h).D.n1<=122083:=by have:=(giv x h).bound.2.1;omega
 have wm:=fun x h=>(giv x h).bound.2.2.2
 have wp:=fun x h=>(giv x h).nonzero
 let d:=w z hz
 let D:=fun x=>if h:x∈S then (w x h).D else d.D
 have E (x:K) (h:x∈S):D x=(w x h).D:=dite_eq_left h
 have wd (x:K) (h:x∈S):(D x).k=d.D.k:=by rw[E _ h,(w x h).orders,d.orders]
 let A:=ugY d.D
 have hd:1975069<=A.card:=by
  have m:d.D.n0+d.D.n1<=122083:=wb z hz
  have:=d.D.asJ
  unfold A
  rw[uk0]
  unfold N at *
  omega
 have J (x:K) (h:x∈S):A=ugY (D x):=by
  unfold A ugY
  rw[wd _ h]
 let Y0:=Lagrange.interpolate A BinaryIRSProfile.domain L
 let Y1:=Lagrange.interpolate A BinaryIRSProfile.domain M
 have wo (x:K) (h:x∈S) (i:I) (hi:i∈A):
   (Y0+C (x^q)*Y1).eval (BinaryIRSProfile.domain i)=(D x).y i:=by
  have e0:Y0.eval (BinaryIRSProfile.domain i)=L i:=
   Lagrange.eval_interpolate_at_node L BinaryIRSProfile.domain.injective.injOn hi
  have e1:Y1.eval (BinaryIRSProfile.domain i)=M i:=
   Lagrange.eval_interpolate_at_node M BinaryIRSProfile.domain.injective.injOn hi
  rw[eval_add,eval_mul,eval_C,e0,e1,E _ h,(w x h).received]
 have bd (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)<=382597:=by
  rw[E _ h];exact wi x h
 let B:=Finset.univ.filter (fun j:I=>3<=d.D.k j)
 have bt (x:K) (h:x∈S):B=Finset.univ.filter (fun j:I=>3<=(D x).k j):=by rw[wd x h]
 have sh (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)<=(min 329778 (319555+21*(D x).n3/100))+(D x).n3:=by
  rw[E x h]
  have U:=(giv x h).bound
  have v:=U.2.2.1
  obtain⟨_,_,_,_,_,_,_,_,_,_,p,_,_,_,guard,_⟩:=giv x h
  have le:=guard.short41b
  simp only[ucl.pU] at le
  have pr:1000*(((w x h).D.W_F:ℤ)-5242874)+1278*(2*((w x h).D.n0:ℤ)+(w x h).D.n1)<=319555000+1210*((w x h).D.n3:ℤ):=by exact_mod_cast le
  unfold cost wY
  clear*-pr v U p
  omega
 have wn (x:K) (h:x∈S):0<=(D x).n0+(D x).n1->cost (D x)+((D x).n0+(D x).n1)<=min ((686392-((D x).n0+(D x).n1))/2) ((319555000-278*((D x).n0+(D x).n1)+210*(D x).n3)/1000)+(D x).n3:=by
  rw[E x h]
  have U:=(giv x h).bound
  have v:=U.2.2.1
  obtain⟨_,_,_,_,_,_,_,_,_,_,p,_,_,_,guard,_⟩:=giv x h
  have le:=guard.short41b
  simp only[ucl.pU] at le
  have pr:1000*(((w x h).D.W_F:ℤ)-5242874)+1278*(2*((w x h).D.n0:ℤ)+(w x h).D.n1)<=319555000+1210*((w x h).D.n3:ℤ):=by exact_mod_cast le
  unfold cost wY
  intro _
  clear*-pr p v U
  omega
 have wh:∀x∈S,94000+(denominator ((D x).gj 2)).natDegree <
    cost (D x)+((D x).n0+(D x).n1) -> ∀z∈S,cost (D z)+((D z).n0+(D z).n1)<=342071:=by
  intro x hx G y V
  rw[E x hx] at G
  have wl:=(giv x hx).uu3
  have O:cost (D y)+((D y).n0+(D y).n1)=
      cost (w x hx).D+((w x hx).D.n0+(w x hx).D.n1):=by
   rw[E y V]
   unfold cost kA.n0 kA.n1
   rw[(w y V).weight,(w x hx).weight,(w y V).orders,(w x hx).orders]
  rw[O]
  have lo:=(w x hx).D.hWF_lo
  clear*-wl G lo
  unfold cost wY at G ⊢
  unfold wY at lo
  omega
 obtain⟨f,r,hA,hB,Mc,rp⟩:=hA7 S q D A Y0 Y1 hd J wo bd B bt sh wn wh
 have we:f.axo:=by
  intro x h
  rw[(rp x h).1,E _ h]
  have:=wm x h
  omega
 have pa:TD.ueG S 84 f.a:=by
  intro k
  refine⟨((g.F.coeff 1).coeff 4).coeff k,?_,?_⟩
  ·by_cases zero:((g.F.coeff 1).coeff 4).coeff k=0
   ·rw[zero,natDegree_zero];omega
   have u:=(ujW q (42*q) g.F).mp height 1 4 k zero
   omega
  ·intro x h
   rw[(rp x h).1,E _ h,lZZ (w x h),Polynomial.coeff_map]
   rfl
 have pb:TD.ueG S 84 (fun z=>f.H*f.b z):=by
  intro k
  refine⟨((g.F.coeff 1).coeff 2).coeff k,?_,?_⟩
  ·by_cases zero:((g.F.coeff 1).coeff 2).coeff k=0
   ·rw[zero,natDegree_zero];omega
   have u:=(ujW q (42*q) g.F).mp height 1 2 k zero
   omega
  ·intro x h
   dsimp only
   rw[(rp x h).2.1,E _ h,l25 (w x h),Polynomial.coeff_map]
   rfl
 refine⟨f,⟨fun x h=>le_trans (by decide:160072<=160072) (we x h),?_,r,?_⟩,we,⟨pa,pb,r,cost d.D,?_⟩,r,?_⟩
 ·intro T wq wr B wk x h
  rw[pa.interpolate wq (by omega) x h]
  exact Finset.dvd_sum fun y V=>dvd_mul_of_dvd_right (wk y V) _
 ·intro x h
  have a:=rp x h
  have b:=Mc x h
  have l:=J x h
  rw[E _ h] at a b l
  obtain⟨cSpan,cFund,cShort,cGap,cSim⟩:=R x h
  have wf:f.roots52.natDegree=(w x h).D.n3:=by
   rw[hB,bt x h,E x h]
   unfold kA.n3
   exact ada _
  have wg:=fGD (by
   obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,jR,_⟩:=giv x h
   exact jR)
  refine⟨?_,(w x h).D,s x h,a.1,a.2.1,a.2.2,by rw[hA,l],⟨wi x h,cSpan,cFund,cShort,cGap,cSim,wf,wg⟩,wb x h,b.1,b.2.1,b.2.2.1,
   ucg.u7M (w x h) (fun i=>bg7.uv1
    (by decide) _ _ g.fc g.F g.eq g.irreducible g.slope g.degree (g.ord i)),?_⟩
  ·intro n
   exact wp x h (by rw[<-a.2.1,n,mul_zero])
  intro y V
  rw[(rp y V).2.2,E y V]
  have Q:cost (w y V).D=cost (w x h).D:=by
   unfold cost
   rw[(w y V).weight,(w x h).weight]
  rw[<-Q]
  exact(afM (w y V).D).2.2
 ·intro x h
  have a:=rp x h
  have b:=Mc x h
  have l:=J x h
  rw[E _ h] at a b l
  refine⟨(w x h).D,s x h,giv x h,by unfold cost;rw[(w x h).weight,d.weight],a.1,a.2.1,a.2.2,b.2.1,?_,?_,b.1,b.2.2⟩
  ·have e:=congrArg natDegree r.hl
   have ln:r.l≠0:=by intro hl;exact aat (by rw[<-r.hl,hl,mul_zero])
   rw[natDegree_mul f.hn ln,UZ,hA,ada,l,uk0] at e
   have s:=(w x h).D.asJ
   unfold N at s
   omega
  rw[hB,bt x h,E x h]
  unfold kA.n3
  exact ada (Finset.univ.filter (fun j:I=>3<=(w x h).D.k j))
 ·intro x h
  have a:=rp x h
  have b:=Mc x h
  have l:=J x h
  rw[E _ h] at a b l
  exact⟨w x h,keep x h,a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2.1,b.2.2.2,by rw[hA,l]⟩
end
section
open ucb ucZ ucK ubw
open ukA (uep)
def utM:Prop:=
 TD.ueG S 84 f.a/\TD.ueG S 84 (fun z=>f.H*f.b z) /\
 ∃ r:f.abH,∃ wt:ℕ,∃ orders:I->ℕ,∀z∈S,∃D:kA,∃s:pX D,
  ui1 s/\D.W_F=wt/\D.k=orders/\f.a z=D.gj 2/\f.H*f.b z=D.gj 1/\f.c z=D.gj 0 /\
   r.M1 z=Mi D 1/\r.l.natDegree=D.n0+D.n1 /\
   r.M0 z=Mi D 0/\r.M2 z=Mi D 2/\r.P z=D.P/\f.H=loc (ugY D)
lemma utM.restrict {f:ubr S q} (h:f.utM) {U:Finset K} (a:U⊆S):
  (f.restrict a).utM:=by
 obtain⟨pa,pb,r,wt,orders,h⟩:=h
 refine⟨?_,?_,r.restrict a,wt,orders,fun z b=>h z (a b)⟩
 ·intro n
  obtain⟨p,d,e⟩:=pa n
  exact⟨p,d,fun z b=>e z (a b)⟩
 ·intro n
  obtain⟨p,d,e⟩:=pb n
  exact⟨p,d,fun z b=>e z (a b)⟩
private lemma lZY {b c:I->K} {q:ℕ} {f:Model b c q}
  {z:K} {P:K[X]} {Az:Finset I} (n:Hz f z P Az):
  n.D.gj 2=((f.F.coeff 1).coeff 4).map (evalRingHom z):=by
 have a:n.D.f1.coeff 4=n.D.gj 2:=by simpa only[Fin.val_two] using n.D.ukh 2
 have d:n.D.f1=(ubu f.F z).coeff 1:=by
  rw[<-n.aed]
  unfold lY.kA.f1
  rfl
 rw[<-a,d]
 simp only[ubu,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
private lemma l24 {b c:I->K} {q:ℕ} {f:Model b c q}
  {z:K} {P:K[X]} {Az:Finset I} (n:Hz f z P Az):
  n.D.gj 1=((f.F.coeff 1).coeff 2).map (evalRingHom z):=by
 have a:n.D.f1.coeff 2=n.D.gj 1:=by simpa only[Fin.val_one] using n.D.ukh 1
 have d:n.D.f1=(ubu f.F z).coeff 1:=by
  rw[<-n.aed]
  unfold lY.kA.f1
  rfl
 rw[<-a,d]
 simp only[ubu,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
private lemma l67 {D:kA} {s:pX D} (h:ui1 s):u9c D:=by
 obtain⟨f,flat,jR,_⟩:=h
 apply f.l66 flat
 ·have b: ¬uwT D:=by
   intro a
   apply jR
   unfold ujH
   iterate 10 right
   right;left
   unfold uwT at a
   omega
  have d:=D.hWF_lo
  clear*-d b
  unfold uwT at b
  unfold cost
  unfold wY at d ⊢
  omega
 have c: ¬ 297478*1000000<=1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+
   1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ):=by
  intro a
  apply jR
  unfold ujH
  iterate 9 right
  left
  right
  left
  clear*-a
  omega
 have d:=D.hWF_lo
 clear*-d c
 unfold cost
 unfold wY at d ⊢
 omega
lemma l40 {E G:I->K} {g:Model E G q} {P:K->K[X]} {Az:K->Finset I}
  (hq:q=1\/q=2) (height:mixed q g.F<=42*q) (hs:S.Nonempty)
  (R:kA->Prop)
  (V: ∀z∈S,∃ d:Hz g z (P z) (Az z),∃ s:pX d.D,
   ui1 s/\R d.D):
  ∃ f:ubr S q,f.atD/\f.axo/\f.utM/\∃ r:f.abH,∀z∈S,∃d:Hz g z (P z) (Az z),
   R d.D/\f.a z=d.D.gj 2/\f.H*f.b z=d.D.gj 1/\f.c z=d.D.gj 0 /\
   r.M0 z=Mi d.D 0/\r.M1 z=Mi d.D 1/\r.M2 z=Mi d.D 2/\r.P z=d.D.P /\
   f.H=loc (ugY d.D):=by
 classical
 obtain⟨z,hz⟩:=hs
 choose w s giv keep using V
 have wf (x:K) (h:x∈S):
   cost (w x h).D+((w x h).D.n0+(w x h).D.n1)<=382597:=by
  have e:=(giv x h).bound
  have d:=e.1
  have n:=e.2.1
  unfold cost wY
  omega
 have M (x:K) (h:x∈S):
   (100*cost (w x h).D+200*((w x h).D.n0+(w x h).D.n1)<=40506382/\250*cost (w x h).D+493*((w x h).D.n0+(w x h).D.n1)<=100600818) /\
    (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)<=1150145+(denominator ((w x h).D.gj 2)).natDegree /\
     (4*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)<=1048577+(denominator ((w x h).D.gj 2)).natDegree \/
       16*(cost (w x h).D+((w x h).D.n0+(w x h).D.n1))+((w x h).D.n0+(w x h).D.n1)<=3555731+7*(denominator ((w x h).D.gj 2)).natDegree)) /\
    1000*cost (w x h).D+1278*(2*(w x h).D.n0+(w x h).D.n1)<=319555000+1210*(w x h).D.n3/\
    cost (w x h).D+((w x h).D.n0+(w x h).D.n1)<=122083+(denominator ((w x h).D.gj 2)).natDegree /\
    u9c (w x h).D:=by
  have wp:=(giv x h).bRU
  have b:=(giv x h).uu3
  have wm:=wp.2.2.2.2.2.2.2.2.2.2
  have W:=l67 (giv x h)
  obtain⟨_,_,_,_,_,_,tail⟩:=giv x h
  exact⟨b.1,⟨b.2.1,Or.inr b.2.2⟩,tail.1,by clear*-wm;omega,W⟩
 have U:=fun x h=>(giv x h).bound.2.1
 have wj:=fun x h=>(giv x h).bound.2.2.2
 have wn:=fun x h=>(giv x h).nonzero
 let d:=w z hz
 let D:=fun x=>if h:x∈S then (w x h).D else d.D
 have p (x:K) (h:x∈S):D x=(w x h).D:=dite_eq_left h
 have wa (x:K) (h:x∈S):(D x).k=d.D.k:=by rw[p _ h,(w x h).orders,d.orders]
 let A:=ugY d.D
 have hd:1975069<=A.card:=by
  have m:d.D.n0+d.D.n1<=122083:=U z hz
  have:=d.D.asJ
  unfold A
  rw[uk0]
  unfold N at *
  omega
 have t (x:K) (h:x∈S):A=ugY (D x):=by
  unfold A ugY
  rw[wa _ h]
 let Y0:=Lagrange.interpolate A BinaryIRSProfile.domain E
 let Y1:=Lagrange.interpolate A BinaryIRSProfile.domain G
 have wl (x:K) (h:x∈S) (i:I) (hi:i∈A):
   (Y0+C (x^q)*Y1).eval (BinaryIRSProfile.domain i)=(D x).y i:=by
  have e0:Y0.eval (BinaryIRSProfile.domain i)=E i:=
   Lagrange.eval_interpolate_at_node E BinaryIRSProfile.domain.injective.injOn hi
  have e1:Y1.eval (BinaryIRSProfile.domain i)=G i:=
   Lagrange.eval_interpolate_at_node G BinaryIRSProfile.domain.injective.injOn hi
  rw[eval_add,eval_mul,eval_C,e0,e1,p _ h,(w x h).received]
 have bd (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)<=382597:=by
  rw[p _ h];exact wf x h
 let B:=Finset.univ.filter (fun j:I=>3<=d.D.k j)
 have bt (x:K) (h:x∈S):B=Finset.univ.filter (fun j:I=>3<=(D x).k j):=by rw[wa x h]
 have sh (x:K) (h:x∈S):cost (D x)+((D x).n0+(D x).n1)<=(min 329778 (319555+21*(D x).n3/100))+(D x).n3:=by
  rw[p x h]
  have o:=(giv x h).bRU
  have wg:=o.2.2.2.2.1
  have v:=o.2.2.1
  obtain⟨fr72,_,_,_,short,_,cheap,_⟩:=giv x h
  have wr:=cheap
  clear*-v wg wr
  omega
 have wk (x:K) (h:x∈S):0<=(D x).n0+(D x).n1->cost (D x)+((D x).n0+(D x).n1)<=min ((686392-((D x).n0+(D x).n1))/2) ((319555000-278*((D x).n0+(D x).n1)+210*(D x).n3)/1000)+(D x).n3:=by
  rw[p x h]
  have o:=(giv x h).bRU
  have wg:=o.2.2.2.2.1
  have v:=o.2.2.1
  obtain⟨_,_,_,_,short,_,cheap,_⟩:=giv x h
  have wr:=cheap
  intro _
  clear*-v short o wr
  omega
 have we:∀x∈S,94000+(denominator ((D x).gj 2)).natDegree <
    cost (D x)+((D x).n0+(D x).n1) -> ∀z∈S,cost (D z)+((D z).n0+(D z).n1)<=342071:=by
  intro x hx O y Q
  rw[p x hx] at O
  have wi:=(giv x hx).bRU
  have J:cost (D y)+((D y).n0+(D y).n1)=
      cost (w x hx).D+((w x hx).D.n0+(w x hx).D.n1):=by
   rw[p y Q]
   unfold cost kA.n0 kA.n1
   rw[(w y Q).weight,(w x hx).weight,(w y Q).orders,(w x hx).orders]
  rw[J]
  clear*-wi O
  omega
 obtain⟨f,r,hA,hB,Mc,rp⟩:=hA7 S q D A Y0 Y1 hd t wl bd B bt sh wk we
 have wb:f.axo:=by
  intro x h
  rw[(rp x h).1,p _ h]
  exact le_trans (by decide) (wj x h)
 have pa:TD.ueG S 84 f.a:=by
  intro k
  refine⟨((g.F.coeff 1).coeff 4).coeff k,?_,?_⟩
  ·by_cases zero:((g.F.coeff 1).coeff 4).coeff k=0
   ·rw[zero,natDegree_zero];omega
   have u:=(ujW q (42*q) g.F).mp height 1 4 k zero
   omega
  ·intro x h
   rw[(rp x h).1,p _ h,lZY (w x h),Polynomial.coeff_map]
   rfl
 have pb:TD.ueG S 84 (fun z=>f.H*f.b z):=by
  intro k
  refine⟨((g.F.coeff 1).coeff 2).coeff k,?_,?_⟩
  ·by_cases zero:((g.F.coeff 1).coeff 2).coeff k=0
   ·rw[zero,natDegree_zero];omega
   have u:=(ujW q (42*q) g.F).mp height 1 2 k zero
   omega
  ·intro x h
   dsimp only
   rw[(rp x h).2.1,p _ h,l24 (w x h),Polynomial.coeff_map]
   rfl
 refine⟨f,⟨fun x h=>le_trans (by decide:160072<=160072) (wb x h),?_,r,?_⟩,wb,⟨pa,pb,r,g.WF,g.k,?_⟩,r,?_⟩
 ·intro T wo wq B wh x h
  rw[pa.interpolate wo (by omega) x h]
  exact Finset.dvd_sum fun y Q=>dvd_mul_of_dvd_right (wh y Q) _
 ·intro x h
  have a:=rp x h
  have b:=Mc x h
  have l:=t x h
  rw[p _ h] at a b l
  obtain⟨cSpan,cFund,cShort,cGap,cSim⟩:=M x h
  have wc:f.roots52.natDegree=(w x h).D.n3:=by
   rw[hB,bt x h,p x h]
   unfold kA.n3
   exact ada _
  have wd:=fGD (by
   obtain⟨_,_,jR,_⟩:=giv x h
   exact jR)
  refine⟨?_,(w x h).D,s x h,a.1,a.2.1,a.2.2,by rw[hA,l],⟨wf x h,cSpan,cFund,cShort,cGap,cSim,wc,wd⟩,U x h,b.1,b.2.1,b.2.2.1,
   ucg.u7M (w x h) (fun i=>bg7.uv1
    (by decide) _ _ g.fc g.F g.eq g.irreducible g.slope g.degree (g.ord i)),?_⟩
  ·intro n
   exact wn x h (by rw[<-a.2.1,n,mul_zero])
  intro y Q
  rw[(rp y Q).2.2,p y Q]
  have L:cost (w y Q).D=cost (w x h).D:=by
   unfold cost
   rw[(w y Q).weight,(w x h).weight]
  rw[<-L]
  exact(afM (w y Q).D).2.2
 ·intro x h
  have a:=rp x h
  have b:=Mc x h
  have l:=t x h
  rw[p _ h] at a b l
  refine⟨(w x h).D,s x h,giv x h,(w x h).weight,(w x h).orders,a.1,a.2.1,a.2.2,b.2.1,?_,b.1,b.2.2.1,b.2.2.2,by rw[hA,l]⟩
  have e:=congrArg natDegree r.hl
  have ln:r.l≠0:=by intro hl;exact aat (by rw[<-r.hl,hl,mul_zero])
  rw[natDegree_mul f.hn ln,UZ,hA,ada,l,uk0] at e
  have s:=(w x h).D.asJ
  unfold N at s
  omega
 ·intro x h
  have a:=rp x h
  have b:=Mc x h
  have l:=t x h
  rw[p _ h] at a b l
  exact⟨w x h,keep x h,a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2.1,b.2.2.2,by rw[hA,l]⟩
