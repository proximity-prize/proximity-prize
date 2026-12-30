import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.uAnk
open ubw
theorem SCX {K I J B:Type*} [Field K] [Fintype I] [Fintype J] [Fintype B]
  (source:(I->K)→ₗ[K](J->K)) (K2:(B->K)→ₗ[K](J->K))
  (injective:Function.Injective K2)
  (AN3:Fintype.card J<Fintype.card I+Fintype.card B):
  ∃ u:I->K,u≠0/\∃ v:B->K,source u=K2 v:=by
 let L:(I⊕B->K)→ₗ[K](J->K):=
  {toFun:=fun v=>source (fun i=>v (.inl i))-K2 (fun b=>v (.inr b))
   map_add':=by
    intro a b
    change source ((fun i=>a (.inl i))+(fun i=>b (.inl i)))-
      K2 ((fun j=>a (.inr j))+(fun j=>b (.inr j)))=_
    rw[map_add,map_add]
    abel
   map_smul':=by
    intro a v
    change source (a • fun i=>v (.inl i))-K2 (a • fun b=>v (.inr b))=_
    rw[map_smul,map_smul,smul_sub]
    rfl}
 have count:Fintype.card J<Fintype.card (I⊕B):=by simpa only [Fintype.card_sum] using AN3
 obtain ⟨w,hn,eq⟩:=F9j L count
 let u (i:I):=w (.inl i)
 let v (b:B):=w (.inr b)
 have e:source u=K2 v:=sub_eq_zero.mp eq
 refine ⟨u,?_,v,e⟩
 intro zero
 have ze:v=0:=injective (by rw[<-e,zero,map_zero,map_zero])
 apply hn
 funext i
 cases i with
 | inl j=>exact congrFun zero j
 | inr b=>exact congrFun ze b
end ProximityPrize.SubmissionBinaryLower.uAnk
namespace ProximityPrize.SubmissionBinaryLower.urL
open Polynomial
open scoped BigOperators
variable {K:Type*} [Field K]
def Buv (P:Polynomial K[X]) (D H:ℕ):Prop:=
 P.natDegree<=D/\∀ j,(P.coeff j).natDegree<=H
abbrev Box (D H:ℕ):=Fin (D+1) × Fin (H+1)
theorem HWn {P Q:Polynomial K[X]} {D H d h:ℕ}
  (p:Buv P D H) (q:Buv Q d h):Buv (P*Q) (D+d) (H+h):=by
 refine ⟨natDegree_mul_le.trans (Nat.add_le_add p.1 q.1),?_⟩
 intro j
 rw[coeff_mul]
 apply natDegree_sum_le_of_forall_le
 intro i _
 exact natDegree_mul_le.trans (Nat.add_le_add (p.2 i.1) (q.2 i.2))
theorem Ihz {P:Polynomial K[X]} {D H:ℕ} (p:Buv P D H) (e:ℕ):
  Buv (P^e) (e*D) (e*H):=by
 induction e with
 | zero=>
  simp only[pow_zero,zero_mul]
  refine ⟨by simp,?_⟩
  intro j
  by_cases zj:j=0<;>simp[coeff_one,zj]
 | succ e ih=>
  simpa only [pow_succ,Nat.succ_mul] using HWn ih p
noncomputable def decode {D H:ℕ} (v:Box D H->K):Polynomial K[X]:=
 ∑ j:Fin (D+1),monomial j.val (∑ a:Fin (H+1),monomial a.val (v (j,a)))
private theorem F9e {D H:ℕ} (v:Box D H->K) (j:Fin (D+1)) (a:Fin (H+1)):
  ((decode v).coeff j.val).coeff a.val=v (j,a):=by
 classical
 unfold decode
 rw[Polynomial.finsetSum_coeff,Finset.sum_eq_single j]
 .rw[coeff_monomial,Finsupp.single_eq_same,Polynomial.finsetSum_coeff,Finset.sum_eq_single a]
  .simp
  .intro i _ ne
   have h:i.val≠a.val:=fun e=>ne (Fin.ext e)
   simp[coeff_monomial,Finsupp.single_apply,h]
  .exact fun n=>(n (Finset.mem_univ _)).elim
 .intro i _ ne
  have h:i.val≠j.val:=fun e=>ne (Fin.ext e)
  simp[coeff_monomial,Finsupp.single_apply,h]
 .exact fun n=>(n (Finset.mem_univ _)).elim
theorem GSu {D H:ℕ} (v:Box D H->K):Buv (decode v) D H:=by
 constructor
 .unfold decode
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_monomial_le _).trans (by have:=j.isLt;omega)
 .intro n
  unfold decode
  rw[Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro j _
  rw[coeff_monomial,Finsupp.single_apply]
  split
  .apply natDegree_sum_le_of_forall_le
   intro a _
   exact (natDegree_monomial_le _).trans (by have:=a.isLt;omega)
  .simp
private theorem K5 {D H:ℕ} {P Q:Polynomial K[X]}
  (p:Buv P D H) (q:Buv Q D H)
  (oY:∀ j:Fin (D+1),∀ a:Fin (H+1),(P.coeff j.val).coeff a.val=(Q.coeff j.val).coeff a.val):
  P=Q:=by
 apply Polynomial.ext
 intro j
 by_cases high:D<j
 .rw[coeff_eq_zero_of_natDegree_lt (p.1.trans_lt high),coeff_eq_zero_of_natDegree_lt (q.1.trans_lt high)]
 apply Polynomial.ext
 intro a
 by_cases h:H<a
 .rw[coeff_eq_zero_of_natDegree_lt ((p.2 j).trans_lt h),coeff_eq_zero_of_natDegree_lt ((q.2 j).trans_lt h)]
 exact oY ⟨j,by omega⟩ ⟨a,by omega⟩
theorem Mwc (D H:ℕ):Function.Injective (decode (K:=K) (D:=D) (H:=H)):=by
 intro a b equal
 funext u
 rcases u with ⟨j,i⟩
 rw[<-F9e a j i,<-F9e b j i,equal]
noncomputable def FnU (T:Polynomial K[X]) (D H d h:ℕ):
  (Box D H->K)→ₗ[K](Box (D+d) (H+h)->K) where
 toFun v i:=((decode v*T).coeff i.1.val).coeff i.2.val
 map_add' a b:=by
  have eq:decode (a+b)=decode a+decode b:=by
   unfold decode
   simp only[Pi.add_apply,map_add,Finset.sum_add_distrib]
  funext i
  simp only[eq,add_mul,coeff_add,Pi.add_apply]
 map_smul' a b:=by
  have eq:decode (a•b)=a•decode b:=by
   unfold decode
   simp only[Pi.smul_apply,Finset.smul_sum,smul_monomial]
  funext i
  simp only[eq,smul_mul_assoc,Polynomial.coeff_smul,Pi.smul_apply,RingHom.id_apply]
theorem SRa (T:Polynomial K[X]) (D H d h:ℕ) (nz:T≠0) (Kw:Buv T d h):
  Function.Injective (FnU T D H d h):=by
 intro a b oY
 apply Mwc D H
 apply mul_right_cancel₀ nz
 apply K5 (HWn (GSu a) Kw) (HWn (GSu b) Kw)
 intro j i
 exact congrFun oY (j,i)
theorem M4C (D H d h:ℕ) (dd:d<=D) (hh:h<=H):
  (D+1)*(H+1)<=((D-d+1)*(H-h+1))+d*(H+1)+h*(D+1):=by
 obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le dd
 obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le hh
 rw[Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
 nlinarith only[Nat.zero_le (d*h)]
theorem Jlw {I J L:Type*} [Fintype I] [Fintype J] [Fintype L]
  (ord:(I->K)→ₗ[K](J->K)) (oI:L->(I->K)→ₗ[K]Polynomial K[X])
  (tail:L->Polynomial K[X]) (D H d h:L->ℕ)
  (ne:∀ j,tail j≠0) (Kw:∀ j,Buv (tail j) (d j) (h j))
  (Bkz:∀ j u,Buv (oI j u) (D j+d j) (H j+h j))
  (AN3:Fintype.card J+(∑ j,(D j+d j+1)*(H j+h j+1))<
   Fintype.card I+(∑ j,(D j+1)*(H j+1))):
  ∃ u:I->K,u≠0/\ord u=0/\∀ j,tail j∣oI j u:=by
 classical
 let Rows:=J ⊕ (Σ j:L,Box (D j+d j) (H j+h j))
 let K4:=Σ j:L,Box (D j) (H j)
 let left:(I->K)→ₗ[K](Rows->K):=
  {toFun:=fun u r=>match r with
    | .inl j=>ord u j
    | .inr ⟨j,a⟩=>((oI j u).coeff a.1.val).coeff a.2.val
   map_add':=fun u v=>by
    funext r
    cases r<;>simp[Polynomial.coeff_add]
   map_smul':=fun c u=>by
    funext r
    cases r<;>simp[Polynomial.coeff_smul]}
 let right:(K4->K)→ₗ[K](Rows->K):=
  {toFun:=fun u r=>match r with
    | .inl _=>0
    | .inr ⟨j,a⟩=>FnU (tail j) (D j) (H j) (d j) (h j) (fun b=>u ⟨j,b⟩) a
   map_add':=fun u v=>by
    funext r
    cases r with
    | inl j=>simp
    | inr j=>
     rcases j with ⟨j,b⟩
     change FnU (tail j) (D j) (H j) (d j) (h j)
      ((fun a=>u ⟨j,a⟩)+(fun a=>v ⟨j,a⟩)) b=_
     simp
   map_smul':=fun c u=>by
    funext r
    cases r with
    | inl j=>simp
    | inr j=>
     rcases j with ⟨j,b⟩
     change FnU (tail j) (D j) (H j) (d j) (h j) (c • fun a=>u ⟨j,a⟩) b=_
     simp}
 have inj:Function.Injective right:=by
  intro u v e
  funext ⟨j,a⟩
  have equal:FnU (tail j) (D j) (H j) (d j) (h j) (fun b=>u ⟨j,b⟩)=
    FnU (tail j) (D j) (H j) (d j) (h j) (fun b=>v ⟨j,b⟩):=by
   funext b
   exact congrFun e (.inr ⟨j,b⟩)
  exact congrFun ((SRa (tail j) (D j) (H j) (d j) (h j) (ne j) (Kw j)) equal) a
 have Kj:Fintype.card Rows<Fintype.card I+Fintype.card K4:=by
  simpa only [Rows,K4,Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin] using AN3
 obtain ⟨u,hu,v,eq⟩:=uAnk.SCX left right inj Kj
 refine ⟨u,hu,?_,?_⟩
 .funext j
  exact congrFun eq (.inl j)
 .intro j
  let b:Box (D j) (H j)->K:=fun a=>v ⟨j,a⟩
  have equal:oI j u=decode b*tail j:=by
   apply K5 (Bkz j u) (HWn (GSu b) (Kw j))
   intro k a
   exact congrFun eq (.inr ⟨j,k,a⟩)
  refine ⟨decode b,?_⟩
  rw[equal,mul_comm]
end ProximityPrize.SubmissionBinaryLower.urL
section
namespace ProximityPrize.SubmissionBinaryLower.ueK
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq ucZ ucK
open ujb ucV BCHKSSubstitutionVanish
open ubx (Tg udz)
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def yY {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):Prop:=
 yN (f.F.coeff 1) (BinaryIRSProfile.domain i)=0
noncomputable def leading {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):K[X]:=
 (yN (f.F.coeff 0) (BinaryIRSProfile.domain i)).leadingCoeff
private theorem lower {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I) (j:ℕ)
  (small:j<2*f.k i-1):
  (A3P (BinaryIRSProfile.domain i) (Tg Kc Kl q i) (f.F.coeff 0)).coeff j=0/\
   (A3P (BinaryIRSProfile.domain i) (Tg Kc Kl q i) (f.F.coeff 1)).coeff j=0:=by
 let x:=BinaryIRSProfile.domain i
 let y:=Tg Kc Kl q i
 have h:=G1f (by decide:0<wY) x y f.fc (f.ord i)
 rw[<-f.eq] at h
 rw[GAM,GAM]
 exact ⟨h.1 0 j (by simpa using small),h.2 0 j (by simpa using small)⟩
theorem uqz {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I)
  (three:f.k i=3):yY f i:=by
 let x:=BinaryIRSProfile.domain i
 let y:=Tg Kc Kl q i
 let g:=A3P x y (f.F.coeff 1)
 have degree:g.natDegree<=4:=by
  change (taylor y (yN (f.F.coeff 1) x)).natDegree<=4
  rw[natDegree_taylor]
  exact natDegree_map_le.trans f.Uu.le
 have zg:g=0:=by
  apply Polynomial.ext
  intro j
  rw[coeff_zero]
  by_cases small:j<5
  .exact (lower f i j (by simpa [three] using small)).2
  .exact coeff_eq_zero_of_natDegree_lt (degree.trans_lt (by omega))
 exact (taylor_eq_zero _ _).mp zg
theorem B4r {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I)
  (exception:yY f i):leading f i≠0:=by
 have h:=JpJ (BinaryIRSProfile.domain i) (Tg Kc Kl q i)
  f.F f.irreducible f.slope exception
 apply leadingCoeff_ne_zero.mpr
 exact fun z=>h ((taylor_eq_zero _ _).mpr z)
theorem usK {Kc Kl:I->K} {q H:ℕ} (f:Model Kc Kl q)
  (height:UT q f.F<=H) (i:I):(leading f i).natDegree<=H:=by
 let x:=BinaryIRSProfile.domain i
 let g:=yN (f.F.coeff 0) x
 let b:=(f.F.coeff 0).coeff g.natDegree
 change g.leadingCoeff.natDegree<=H
 rw[<-coeff_natDegree,show g.coeff g.natDegree=Polynomial.eval (C x) b by
  unfold g at ⊢
  simp only[yN,coeff_map,Polynomial.coe_evalRingHom]
  rfl]
 rw[b.eval_eq_sum_range' (Nat.lt_succ_self b.natDegree)]
 apply natDegree_sum_le_of_forall_le
 intro j _
 apply natDegree_mul_le.trans
 have hp:((C x:K[X])^j).natDegree=0:=by rw[<-map_pow,natDegree_C]
 rw[hp,add_zero]
 by_cases n:b.coeff j=0
 .simp[n]
 exact ((ujW q H f.F).mp height 0 g.natDegree j n).trans' (Nat.le_add_right _ _)
private theorem K7 {E:Type*} [Field E] (g:Nd (Polynomial E)) (x z:E):
  (yN g x).map (evalRingHom z)=(BFx g z).map (evalRingHom x):=by
 apply Polynomial.ext
 intro j
 simpa only [yN,BFx,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
  Polynomial.coe_evalRingHom,eval_C] using
  (Polynomial.eval_map_apply (p:=g.coeff j) (evalRingHom z) (C x)).symm
private theorem K8 (F:Wa (Polynomial K)) (z:K):
  (ZG F z).natDegree<=F.natDegree:=natDegree_map_le
private theorem K6 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I)
  (exception:yY f i) (z:K) (P:K[X])
  (van:ABm (ZG f.F z) P=0):
  (((A3P (BinaryIRSProfile.domain i) (Tg Kc Kl q i) (f.F.coeff 0)).map (evalRingHom z))).eval
   (P.eval (BinaryIRSProfile.domain i)-(Tg Kc Kl q i).eval z)=0:=by
 let x:=BinaryIRSProfile.domain i
 let y:=Tg Kc Kl q i
 let F:=ZG f.F z
 have deg:F.natDegree<=1:=(K8 f.F z).trans f.slope.le
 have h:=congrArg (Polynomial.eval x) ((uAnn.Mxm F deg P).symm.trans van)
 have coeff (j:ℕ):F.coeff j=BFx (f.F.coeff j) z:=by
  simp only[F,ZG,BFx,coeff_map,Polynomial.coe_mapRingHom]
 have ev (j:ℕ):((F.coeff j).eval P).eval x=
   ((yN (f.F.coeff j) x).map (evalRingHom z)).eval (P.eval x):=by
  rw[K7,<-coeff]
  exact (Polynomial.eval_map_apply (p:=F.coeff j) (evalRingHom x) P).symm
 rw[eval_add,eval_mul,eval_zero,ev 0,ev 1] at h
 have ex:yN (f.F.coeff 1) x=0:=exception
 rw[ex,Polynomial.map_zero,eval_zero,zero_mul,add_zero] at h
 change ((taylor y (yN (f.F.coeff 0) x)).map (evalRingHom z)).eval (P.eval x-y.eval z)=0
 simpa only [map_taylor,Polynomial.coe_evalRingHom,taylor_eval_sub] using h
theorem EWU {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I)
  (exception:yY f i):
  ∃ T:Polynomial K[X],T.natDegree<=5-(2*f.k i-1)/\T.leadingCoeff=leading f i/\
   A3P (BinaryIRSProfile.domain i) (Tg Kc Kl q i) (f.F.coeff 0)
    =X^(2*f.k i-1)*T:=by
 let x:=BinaryIRSProfile.domain i
 let y:=Tg Kc Kl q i
 let g:=A3P x y (f.F.coeff 0)
 let n:=2*f.k i-1
 have nz:g≠0:=JpJ x y f.F f.irreducible f.slope exception
 have gd:g.natDegree<=5:=by
  change (taylor y (yN (f.F.coeff 0) x)).natDegree<=5
  rw[natDegree_taylor]
  exact natDegree_map_le.trans (f.degree 0)
 have div:X^n∣g:=by
  rw[X_pow_dvd_iff]
  exact fun j small=>(lower f i j small).1
 obtain ⟨T,eq⟩:=div
 have nn:T≠0:=by intro e;exact nz (by rw[eq,e,mul_zero])
 have td:T.natDegree<=5-n:=by
  have d:=natDegree_mul (pow_ne_zero n Polynomial.X_ne_zero) nn
  rw[<-eq,natDegree_X_pow] at d
  omega
 have gl:g.leadingCoeff=leading f i:=leadingCoeff_taylor _ _
 have tL:T.leadingCoeff=leading f i:=by
  rw[eq,leadingCoeff_mul,leadingCoeff_X_pow,one_mul] at gl
  exact gl
 exact ⟨T,td,tL,eq⟩
theorem u1F {Kc Kl:I->K} {q H:ℕ} (f:Model Kc Kl q) (i:I)
  (height:UT q f.F<=H) (exception:yY f i) (T:Polynomial K[X])
  (tail:A3P (BinaryIRSProfile.domain i) (Tg Kc Kl q i) (f.F.coeff 0)
   =X^(2*f.k i-1)*T) (j:ℕ):(T.coeff j).natDegree<=H:=by
 let x:=BinaryIRSProfile.domain i
 let y:=Tg Kc Kl q i
 let g:=A3P x y (f.F.coeff 0)
 let n:=2*f.k i-1
 have eq:g=X^n*T:=tail
 have zero:A3P x y (f.F.coeff 1)=0:=by
  change taylor y (yN (f.F.coeff 1) x)=0
  have hz:yN (f.F.coeff 1) x=0:=exception
  rw[hz,map_zero]
 have ep:(ucz.localized x y f.fc).coeff 0=g.map Polynomial.C:=by
  rw[u2N,<-f.eq,u2M x y f.F f.slope.le,zero,Polynomial.map_zero,zero_mul,add_zero]
 have support:=umH.Jmz (by decide:0<wY) x y
  (ubx.ugF Kc Kl q i) f.fc f.F f.eq height f.degree 0
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro a high
 by_contra hn
 have h3:ufW.c3 ((ucz.localized x y f.fc).coeff 0) 0 (j+n) a≠0:=by
  rw[ep,ufW.c3,coeff_map,coeff_C_zero,eq,coeff_X_pow_mul',
   if_pos (by omega:n<=j+n),Nat.add_sub_cancel]
  exact hn
 have sz:=support.AAq 0 (j+n) a h3
 simp only[one_mul,zero_mul,zero_add] at sz
 omega
theorem Jp9 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I)
  (exception:yY f i):
  ∃ T:Polynomial K[X],T.natDegree<=5-(2*f.k i-1)/\T.leadingCoeff=leading f i/\
   A3P (BinaryIRSProfile.domain i) (Tg Kc Kl q i) (f.F.coeff 0)=X^(2*f.k i-1)*T/\
   ∀ z:K,(leading f i).eval z≠0 ->
    (T.map (evalRingHom z))≠0/\
    ∀ P:K[X],ABm (ZG f.F z) P=0 ->
     P.eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i \/
     (T.map (evalRingHom z)).eval (P.eval (BinaryIRSProfile.domain i)-(Kc i+z^q*Kl i))=0:=by
 let x:=BinaryIRSProfile.domain i
 let y:=Tg Kc Kl q i
 let g:=A3P x y (f.F.coeff 0)
 obtain ⟨T,td,tL,eq⟩:=EWU f i exception
 refine ⟨T,td,tL,eq,?_⟩
 intro z zne
 have tz:T.map (evalRingHom z)≠0:=by
  intro e
  have h:=congrArg (fun p:K[X]=>p.coeff T.natDegree) e
  rw[coeff_map,coeff_natDegree,coeff_zero,Polynomial.coe_evalRingHom,tL] at h
  exact zne h
 refine ⟨tz,?_⟩
 intro P hp
 by_cases SP:P.eval x=y.eval z
 .exact Or.inl (by simpa only [y,udz] using SP)
 .right
  have root:=K6 f i exception z P hp
  change (g.map (evalRingHom z)).eval (P.eval x-y.eval z)=0 at root
  rw[show g=X^(2*f.k i-1)*T from eq,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,eval_mul,eval_pow,eval_X] at root
  exact (by
   simpa only [y,udz] using
    (mul_eq_zero.mp root).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr SP)))
theorem ura {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I)
  (three:f.k i=3) (z:K) (good:(leading f i).eval z≠0)
  (P:K[X]) (root:ABm (ZG f.F z) P=0):
  P.eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i:=by
 obtain ⟨T,td,_,_,LW⟩:=Jp9 f i (uqz f i three)
 obtain ⟨nz,alt⟩:=LW z good
 rcases alt P root with ok|KG
 .exact ok
 have d:(T.map (evalRingHom z)).natDegree=0:=Nat.eq_zero_of_le_zero
  (natDegree_map_le.trans (by simpa [three] using td))
 have identity:=eq_C_of_natDegree_eq_zero d
 rw[identity,eval_C] at KG
 exact False.elim (nz (by rw[identity,KG,Polynomial.C_0]))
theorem M45 {Kc Kl:I->K} {q H:ℕ} (f:Model Kc Kl q)
  (height:UT q f.F<=H) (ON:Finset I) (ex:∀ i∈ON,yY f i)
  (ABT:Finset K):
  (ON.biUnion fun i=>ABT.filter fun z=>(leading f i).eval z=0).card<=ON.card*H:=by
 classical
 calc
  _<=∑ i∈ON,(ABT.filter fun z=>(leading f i).eval z=0).card:=Finset.card_biUnion_le
  _<=∑ _i∈ON,H:=by
   apply Finset.sum_le_sum
   intro i hi
   have sub:(ABT.filter fun z=>(leading f i).eval z=0)⊆(leading f i).roots.toFinset:=by
    intro z hz
    exact Multiset.mem_toFinset.mpr ((mem_roots (B4r f i (ex i hi))).mpr (Finset.mem_filter.mp hz).2)
   exact (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (usK f height i)))
  _=_:=by simp
end ProximityPrize.SubmissionBinaryLower.ueK
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAQS
open Polynomial ubi BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1000000
local notation (priority := high) "X" => Polynomial.X
theorem MrD {A R:Type*} [CommSemiring A] [CommSemiring R]
  (Q:Polynomial A) (phi:A→+*R) (x:R) (tail:A) (s:ℕ)
  (root:x∣phi tail) (oI:∀ l<s,tail^(s-l)∣Q.coeff l):
  x^s∣Q.eval₂ phi x:=by
 rw[Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self Q.natDegree)]
 apply Finset.dvd_sum
 intro l _
 by_cases low:l<s
 .have c:x^(s-l)∣phi (Q.coeff l):=by
   apply (pow_dvd_pow_of_dvd root _).trans
   simpa only [map_pow] using _root_.map_dvd phi (oI l low)
  have m:=mul_dvd_mul c (dvd_refl (x^l))
  rw[<-pow_add,show s-l+l=s by omega] at m
  exact m
 .exact dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.le_of_not_gt low)) _
private theorem L8 {K:Type*} [Field K] (G:Nd (Polynomial K))
  (z:K) (P:K[X]):
  (Polynomial.Bivariate.swap G).eval₂
    (eval₂RingHom (Polynomial.C.comp (evalRingHom z)) P) X=triEval G z P:=by
 induction G using Polynomial.induction_on' with
 | add p q pih qih=>
  rw[map_add,eval₂_add,pih,qih]
  simp[triEval]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add a b ah bh=>
   rw[map_add,map_add,eval₂_add,ah,bh]
   simp[triEval]
  | monomial i a=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[triEval,BFx,Polynomial.map_monomial,Polynomial.coe_mapRingHom,
    Polynomial.eval_monomial,Polynomial.eval₂_monomial,Polynomial.coe_eval₂RingHom,RingHom.comp_apply]
   rw[<-C_mul_X_pow_eq_monomial]
   ac_rfl
theorem M3k {K:Type*} [Field K] (G:Nd (Polynomial K)) (x z:K)
  (y P:K[X]) (T:Polynomial K[X]) (s:ℕ)
  (root:(T.map (evalRingHom z)).eval (P.eval x-y.eval z)=0)
  (oI:∀ l<s,T^(s-l)∣(Polynomial.Bivariate.swap (ucV.AaO G x y)).coeff l):
  (X-C x)^s∣triEval G z P:=by
 let V:=P.comp (X+C x)-C (y.eval z)
 let phi:Polynomial K[X]→+*K[X]:=eval₂RingHom (Polynomial.C.comp (evalRingHom z)) V
 have rt:(X:K[X])∣phi T:=by
  apply Polynomial.X_dvd_iff.mpr
  have ep:phi T=((T.map (evalRingHom z)).map Polynomial.C).eval V:=by
   dsimp only[phi]
   rw[Polynomial.coe_eval₂RingHom,eval₂_eq_eval_map,map_map]
  rw[ep,coeff_zero_eq_eval_zero]
  have ev:=Polynomial.eval_map_apply (p:=(T.map (evalRingHom z)).map
   (Polynomial.C:K→+*K[X])) (evalRingHom (0:K)) V
  have mm:(((T.map (evalRingHom z)).map (Polynomial.C:K→+*K[X])).map (evalRingHom 0))=
    (T.map (evalRingHom z)):=by
   have e:(evalRingHom (0:K)).comp (Polynomial.C:K→+*K[X])=RingHom.id K:=by ext a;simp
   rw[map_map,e,Polynomial.map_id]
  rw[mm,Polynomial.coe_evalRingHom] at ev
  rw[<-ev]
  simpa only [V,eval_sub,eval_comp,eval_add,eval_X,eval_C,zero_add] using root
 have h:=MrD (Polynomial.Bivariate.swap (ucV.AaO G x y)) phi X T s rt oI
 have hs:(X:K[X])^s∣triEval (ucV.AaO G x y) z V:=
  (L8 (ucV.AaO G x y) z V) ▸ h
 have eq:=Jr1 G (C x) y z
 rw[eval_C] at eq
 have comp_eq:=Mv4 (BFx G z) P x (y.eval z)
 rw[<-eq] at comp_eq
 have comp:(triEval G z P).comp (X+C x)=triEval (ucV.AaO G x y) z V:=comp_eq
 rw[<-comp] at hs
 let ψ:K[X]→+*K[X]:=compRingHom (X-C x)
 have d:=_root_.map_dvd ψ hs
 change (X^s).comp (X-C x)∣((triEval G z P).comp (X+C x)).comp (X-C x) at d
 simpa only [pow_comp,X_comp,comp_assoc,add_comp,C_comp,sub_add_cancel,comp_X] using d
private theorem K9 {I:Type*} [Fintype I] [DecidableEq I] (S:Finset I) (a:ℕ):
  (∑ i:I,if i∈S then a else 0)=S.card*a:=by
 rw[<-Finset.sum_filter,show Finset.univ.filter (·∈S)=S by ext i;simp,Finset.sum_const]
 simp
theorem Bx1 {K I:Type*} [Field K] [Fintype I] [DecidableEq I]
  (x:I↪K) (y:I->K[X]) (G:Nd (Polynomial K)) (z:K) (P:K[X])
  (m s W:ℕ) (SP tailSites forcedSites:Finset I) (ACC:forcedSites⊆SP)
  (tails:I->Polynomial K[X])
  (BAu:∀ i∈SP,P.eval (x i)=(y i).eval z)
  (ord:∀ i,ucV.Asn G (x i) (y i)
   (m+(if i∈tailSites then s else 0)+(if i∈forcedSites then 3*s else 0)))
  (Bkz:∀ i∈tailSites,∀ l<s,(tails i)^(s-l)∣
   (Polynomial.Bivariate.swap (ucV.AaO G (x i) (y i))).coeff l)
  (AUr:∀ i∈tailSites,i∉SP ->
   ((tails i).map (evalRingHom z)).eval (P.eval (x i)-(y i).eval z)=0)
  (degree:(triEval G z P).natDegree<=W)
  (load:W<m*SP.card+s*(tailSites.card+3*forcedSites.card)):
  triEval G z P=0:=by
 classical
 by_contra ne
 let AEK (i:I):=(if i∈SP then m else 0)+(if i∈tailSites then s else 0)+
  (if i∈forcedSites then 3*s else 0)
 have div (i:I) (_:i∈(Finset.univ:Finset I)):(X-C (x i))^(AEK i)∣triEval G z P:=by
  by_cases h:i∈SP
  .have r:=ucV.G2V G (x i) z (y i) P _
    (ord i) (BAu i h) ne
   apply (le_rootMultiplicity_iff (p:=triEval G z P) ne).mp
   change AEK i<=(triEval G z P).rootMultiplicity (x i)
   rw[show AEK i=m+(if i∈tailSites then s else 0)+(if i∈forcedSites then 3*s else 0) by
    simp only[AEK,ite_eq_left h]]
   exact r
  have hf:i∉forcedSites:=fun f=>h (ACC f)
  by_cases t:i∈tailSites
  .simpa only [AEK,ite_eq_right h,ite_eq_right hf,ite_eq_left t,zero_add,add_zero] using
    M3k G (x i) z (y i) P (tails i) s (AUr i t h) (Bkz i t)
  .simp only[AEK,ite_eq_right h,ite_eq_right hf,ite_eq_right t,zero_add,pow_zero,one_dvd]
 have Kw:=(ubY.utE Finset.univ x x.injective
  (triEval G z P) ne AEK div).trans degree
 have Avx:(∑ i:I,AEK i)=m*SP.card+s*(tailSites.card+3*forcedSites.card):=by
  simp only[AEK,Finset.sum_add_distrib,K9]
  ring
 rw[Avx] at Kw
 exact (not_le_of_gt load) Kw
end ProximityPrize.SubmissionBinaryLower.uAQS
end
section
namespace ProximityPrize.SubmissionBinaryLower.utQ
open Polynomial ubi ucq BCHKSSubstitutionVanish
open urL (Box Buv)
open scoped BigOperators
set_option maxHeartbeats 1000000
local notation (priority := high) "X" => Polynomial.X
abbrev B41 (w q W T d:ℕ):=
 Σ j:Fin (d+1),Box (W-w*j.val) (T-q*j.val)
theorem MvB (w q W T d:ℕ):
  Fintype.card (B41 w q W T d)=
   ∑ j∈Finset.range (d+1),(W-w*j+1)*(T-q*j+1):=by
 simp only[B41,Fintype.card_sigma,Box,Fintype.card_prod,Fintype.card_fin]
 exact Fin.sum_univ_eq_sum_range (fun j=>(W-w*j+1)*(T-q*j+1)) (d+1)
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def poly {w q W T d:ℕ} (v:B41 w q W T d->K):Nd (Polynomial K):=
 ∑ j:Fin (d+1),monomial j.val (urL.decode
  (D:=W-w*j.val) (H:=T-q*j.val) (fun i=>v ⟨j,i⟩))
private theorem K3 {w q W T d:ℕ} (v:B41 w q W T d->K) (j:Fin (d+1)):
  (poly v).coeff j.val=urL.decode (fun i=>v ⟨j,i⟩):=by
 classical
 unfold poly
 rw[Polynomial.finsetSum_coeff,Finset.sum_eq_single j]
 .simp
 .intro i _ ne
  have n:i.val≠j.val:=fun e=>ne (Fin.ext e)
  simp[coeff_monomial,Finsupp.single_apply,n]
 .exact fun h=>(h (Finset.mem_univ _)).elim
theorem M2H (w q W T d:ℕ):Function.Injective (poly (K:=K) (w:=w) (q:=q) (W:=W) (T:=T) (d:=d)):=by
 intro a b eq
 funext ⟨j,i⟩
 have e:=congrArg (fun p:Nd (Polynomial K)=>p.coeff j.val) eq
 rw[K3,K3] at e
 exact congrFun (urL.Mwc _ _ e) i
theorem IDA {w q W T d:ℕ} (v:B41 w q W T d->K):(poly v).natDegree<=d:=by
 unfold poly
 apply natDegree_sum_le_of_forall_le
 intro j _
 exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp j.isLt)
theorem GAO {w q W T d:ℕ} (v:B41 w q W T d->K) (BfU:w*d<=W):
  (∀ y x,(((poly v).coeff y).coeff x).natDegree<=T)/\
   (∀ y x,((poly v).coeff y).coeff x≠0->x+w*y<=W):=by
 have small (y x:ℕ) (h:y<=d):
   ((poly v).coeff y).natDegree<=W-w*y/\(((poly v).coeff y).coeff x).natDegree<=T-q*y:=by
  let j:Fin (d+1):=⟨y,by omega⟩
  have Kw:=urL.GSu (D:=W-w*j.val) (H:=T-q*j.val) (fun i=>v ⟨j,i⟩)
  rw[<-K3 v j] at Kw
  exact ⟨Kw.1,Kw.2 x⟩
 have ZU (y:ℕ) (h:d<y):(poly v).coeff y=0:=
  coeff_eq_zero_of_natDegree_lt ((IDA v).trans_lt h)
 constructor
 .intro y x
  rcases le_or_gt y d with h | h
  .exact (small y x h).2.trans (Nat.sub_le ..)
  .simp[ZU y h]
 .intro y x ne
  have h:y<=d:=by by_contra r;exact ne (by simp[ZU y (by omega)])
  have weight:w*y<=W:=(Nat.mul_le_mul_left w h).trans BfU
  have hd:=(le_natDegree_of_ne_zero ne).trans (small y x h).1
  omega
noncomputable def FlH (w q W T d:ℕ):
  (B41 w q W T d->K)→ₗ[K]Nd (Polynomial K) where
 toFun:=poly
 map_add' a b:=by
  simp only[poly,urL.decode,Pi.add_apply,map_add,Finset.sum_add_distrib]
 map_smul' a b:=by
  simp only[poly,urL.decode,Pi.smul_apply,Finset.smul_sum,smul_monomial,RingHom.id_apply]
private theorem L5 {D H:ℕ} (p:Polynomial K[X]) (b:Buv p D H) (x:K) (i:ℕ):
  ((p.comp (X+C (C x))).coeff i).natDegree<=H:=by
 change ((taylor (C x) p).coeff i).natDegree<=H
 rw[p.as_sum_range,map_sum,Polynomial.finsetSum_coeff]
 apply natDegree_sum_le_of_forall_le
 intro j _
 rw[taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]
 rw[<-map_pow]
 have r:(C (x^(j-i))*(j.choose i:K[X])).natDegree=0:=by
  rw[<-map_natCast (Polynomial.C:K→+*K[X]),<-C_mul,natDegree_C]
 exact natDegree_mul_le.trans (by rw[r,add_zero];exact b.2 j)
private theorem L6 {w q W T d:ℕ} (v:B41 w q W T d->K)
  (x:K) (y:K[X]) (hy:y.natDegree<=q) (AAq:q*d<=T) (j:Fin (d+1)) (l i:ℕ):
  (((uiq x y) (monomial j.val (urL.decode
   (D:=W-w*j.val) (H:=T-q*j.val) (fun k=>v ⟨j,k⟩)))).coeff l |>.coeff i).natDegree<=T-q*l:=by
 let g:=urL.decode (D:=W-w*j.val) (H:=T-q*j.val) (fun k=>v ⟨j,k⟩)
 have h:Buv g (W-w*j.val) (T-q*j.val):=urL.GSu _
 rw[<-C_mul_X_pow_eq_monomial,map_mul,map_pow,Mpd,ICC,coeff_C_mul,coeff_X_add_C_pow]
 have cchoose (a:ℕ):(a:Polynomial K[X])=C (C (a:K)):=by
  rw[map_natCast,map_natCast]
 rw[cchoose,<-map_pow,<-C_mul,coeff_mul_C]
 by_cases high:j.val<l
 .rw[Nat.choose_eq_zero_of_lt high]
  simp
 have le:=L5 g h x i
 have ye:(y^(j.val-l)*(C (j.val.choose l:K))).natDegree<=(j.val-l)*q:=by
  apply natDegree_mul_le.trans
  rw[natDegree_C,add_zero]
  exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ hy)
 apply natDegree_mul_le.trans
 have C2T:q*j.val<=T:=(Nat.mul_le_mul_left q (Nat.lt_succ_iff.mp j.isLt)).trans AAq
 have sub:=Nat.add_le_add le ye
 have eq:(T-q*j.val)+(j.val-l)*q=T-q*l:=by
  rw[mul_comm (j.val-l),Nat.mul_sub_left_distrib]
  have h:=Nat.mul_le_mul_left q (Nat.le_of_not_gt high)
  omega
 exact sub.trans eq.le
theorem Jro {w q W T d:ℕ} (v:B41 w q W T d->K)
  (x:K) (y:K[X]) (hy:y.natDegree<=q) (AAq:q*d<=T) (l i:ℕ):
  ((((ucV.AaO (poly v) x y).coeff l).coeff i)).natDegree<=T-q*l:=by
 rw[<-u0S,poly,map_sum,Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff]
 exact natDegree_sum_le_of_forall_le _ _ (fun j _=>L6 v x y hy AAq j l i)
end ProximityPrize.SubmissionBinaryLower.utQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwO
open Polynomial ubi utQ
open urL (Buv Ihz Jlw M4C)
open scoped BigOperators
set_option maxHeartbeats 1000000
local notation (priority := high) "X" => Polynomial.X
abbrev EHD {I:Type*} (r:I->ℕ) (q T:ℕ):=
 Σ i:I,Σ j:Fin (r i),Fin (r i-j.val) × Fin (T-q*j.val+1)
theorem M1t {I:Type*} [Fintype I] (r:I->ℕ) (q T:ℕ):
  Fintype.card (EHD r q T)=∑ i,∑ j∈Finset.range (r i),(r i-j)*(T-q*j+1):=by
 simp only[EHD,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 apply Finset.sum_congr rfl
 intro i _
 exact Fin.sum_univ_eq_sum_range (fun j=>(r i-j)*(T-q*j+1)) (r i)
private theorem GSt {R:Type*} [CommRing R] (P:Polynomial R[X]) (a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=>simp only[map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]
variable {K:Type*} [Field K] [CharP K 2]
private theorem L7 {w q W T d:ℕ} (v:B41 w q W T d->K)
  (x:K) (y:K[X]):(ucV.AaO (poly v) x y).natDegree<=d:=by
 change (((taylor (C y) (poly v)).map (Polynomial.compRingHom (X+C (C x))))).natDegree<=d
 apply natDegree_map_le.trans
 rw[natDegree_taylor]
 exact IDA v
theorem LRo {w q W T d:ℕ} (v:B41 w q W T d->K)
  (x:K) (y:K[X]) (hy:y.natDegree<=q) (AYG:q*d<=T) (l:ℕ):
  Buv ((Polynomial.Bivariate.swap (ucV.AaO (poly v) x y)).coeff l) d T:=by
 constructor
 .apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw[GSt,coeff_eq_zero_of_natDegree_lt ((L7 v x y).trans_lt hj),coeff_zero]
 .intro j
  rw[GSt]
  exact (Jro v x y hy AYG j l).trans (Nat.sub_le _ _)
noncomputable def LFt (x:K) (y:K[X]):
  Nd (Polynomial K)→ₗ[K]Nd (Polynomial K):=
 ((Polynomial.Bivariate.swap (R:=Polynomial K)).toLinearMap.restrictScalars K).comp
  (u9i.G2Z x y)
theorem Jp6 {w q W T d r:ℕ} (v:B41 w q W T d->K)
  (x:K) (y:K[X]) (hy:y.natDegree<=q) (AAq:q*d<=T)
  (zero:∀ (j:Fin r) (i:Fin (r-j.val)) (a:Fin (T-q*j.val+1)),
   (((ucV.AaO (poly v) x y).coeff j.val).coeff i.val).coeff a.val=0):
  ucV.Asn (poly v) x y r:=by
 intro i j hj
 apply Polynomial.ext
 intro a
 rw[coeff_zero]
 by_cases ZU:T-q*j<a
 .exact coeff_eq_zero_of_natDegree_lt ((Jro v x y hy AAq j i).trans_lt ZU)
 .have jn:j<r:=by omega
  have L9:i<r-j:=by omega
  have an:a<T-q*j+1:=by omega
  exact zero ⟨j,jn⟩ ⟨i,L9⟩ ⟨a,an⟩
theorem interpolate {I:Type*} [Fintype I] {w q W T d s H:ℕ}
  (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q) (r:I->ℕ)
  (E:Finset I) (tail:I->Polynomial K[X])
  (nonzero:∀ i∈E,tail i≠0)
  (bounded:∀ i∈E,Buv (tail i) 2 H)
  (span:w*d<=W) (AAq:q*d<=T)
  (width:2*s<=d) (height:H*s<=T)
  (MO:Fintype.card (EHD r q T)+E.card*(∑ l:Fin s,(s-l.val))*(2*(T+1)+H*(d+1))<
   Fintype.card (B41 w q W T d)):
  ∃ G:Nd (Polynomial K),G≠0/\G.natDegree<=d/\
   (∀ j i,((G.coeff j).coeff i).natDegree<=T)/\
   (∀ z (P:K[X]),P.natDegree<=w->(triEval G z P).natDegree<=W)/\
   ucT.Weighted.Vi G w<=W/\
   (∀ i,ucV.Asn G (x i) (y i) (r i))/\
   ∀ i∈E,∀ l<s,(tail i)^(s-l)∣(Polynomial.Bivariate.swap (ucV.AaO G (x i) (y i))).coeff l:=by
 classical
 let XP:=B41 w q W T d
 let AIv:=EHD r q T
 let L:=E × Fin s
 let b (j:L):=s-j.2.val
 let dh (j:L):=2*b j
 let sh (j:L):=H*b j
 let D (j:L):=d-dh j
 let ZH (j:L):=T-sh j
 have bd (j:L):dh j<=d:=(Nat.mul_le_mul_left 2 (Nat.sub_le ..)).trans width
 have bs (j:L):sh j<=T:=(Nat.mul_le_mul_left H (Nat.sub_le ..)).trans height
 have completeD (j:L):D j+dh j=d:=Nat.sub_add_cancel (bd j)
 have completeH (j:L):ZH j+sh j=T:=Nat.sub_add_cancel (bs j)
 let AHX (i:I):(XP->K)→ₗ[K]Nd (Polynomial K):=
  (u9i.G2Z (x i) (y i)).comp (FlH w q W T d)
 let O:(XP->K)→ₗ[K](AIv->K):=
  {toFun:=fun v ⟨i,j,k,a⟩=>(((AHX i v).coeff j.val).coeff k.val).coeff a.val
   map_add':=fun u v=>by funext ⟨i,j,k,a⟩;simp[coeff_add]
   map_smul':=fun a v=>by funext ⟨i,j,k,l⟩;simp[Polynomial.coeff_smul]}
 let J (j:L):(XP->K)→ₗ[K]Polynomial K[X]:=
  ((Polynomial.lcoeff (Polynomial K[X]) j.2.val).restrictScalars K).comp
   ((LFt (x j.1) (y j.1)).comp (FlH w q W T d))
 let Q (j:L):=(tail j.1)^(b j)
 have AjB (j:L):Buv (Q j) (dh j) (sh j):=by
  simpa only [Q,dh,sh,Nat.mul_comm 2,Nat.mul_comm H] using Ihz (bounded j.1 j.1.property) (b j)
 have jq (j:L) (v:XP->K):Buv (J j v) (D j+dh j) (ZH j+sh j):=by
  rw[completeD,completeH]
  exact LRo v (x j.1) (y j.1) (hy j.1) AAq j.2.val
 have Dnu (j:L):
   (D j+dh j+1)*(ZH j+sh j+1)<=(D j+1)*(ZH j+1)+b j*(2*(T+1)+H*(d+1)):=by
  rw[completeD,completeH]
  calc
   _<=(D j+1)*(ZH j+1)+dh j*(T+1)+sh j*(d+1):=
    M4C d T (dh j) (sh j) (bd j) (bs j)
   _=_:=by dsimp only[dh,sh];ring
 have all:=Finset.sum_le_sum (fun j (_:j∈Finset.univ)=>Dnu j)
 simp only[Finset.sum_add_distrib,<-Finset.sum_mul] at all
 have ON:(∑ j:L,b j)=E.card*(∑ l:Fin s,(s-l.val)):=by
  rw[Fintype.sum_prod_type]
  simp[L,b,nsmul_eq_mul]
 rw[ON] at all
 have sc:Fintype.card AIv+(∑ j:L,(D j+dh j+1)*(ZH j+sh j+1))<
   Fintype.card XP+(∑ j:L,(D j+1)*(ZH j+1)):=by
  have Pjh:Fintype.card AIv+E.card*(∑ l:Fin s,(s-l.val))*(2*(T+1)+H*(d+1))<
    Fintype.card XP:=MO
  omega
 obtain ⟨v,vne,Dgs,vjets⟩:=Jlw O J Q D ZH dh sh
  (fun j=>pow_ne_zero _ (nonzero _ j.1.property)) AjB jq sc
 have BLD:poly (0:XP->K)=0:=(FlH w q W T d).map_zero
 refine ⟨poly v,fun h=>vne (M2H w q W T d (h.trans BLD.symm)),IDA v,
  (GAO v span).1,?_,?_,?_,?_⟩
 .intro z P hp
  exact BCHKSSubstitutionVanish.Jrs (poly v) z P w W hp (GAO v span).2
 .unfold ucT.Weighted.Vi
  apply Finset.sup_le
  intro j hj
  have UA:(poly v).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have hd:=(GAO v span).2 j ((poly v).coeff j).natDegree
   (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr UA)
  omega
 .intro i
  apply Jp6 v _ _ (hy i) AAq
  intro j k l
  exact congrFun Dgs ⟨i,j,k,l⟩
 .intro i hi l ls
  exact vjets (⟨i,hi⟩,⟨l,ls⟩)
