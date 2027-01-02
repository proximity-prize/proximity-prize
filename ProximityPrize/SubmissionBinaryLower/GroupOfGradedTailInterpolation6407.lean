import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.hDH
open ubw
lemma lNx{K I J B:Type*} [Field K] [Fintype I] [Fintype J] [Fintype B]
  (source:(I->K)→ₗ[K](J->K))(c:(B->K)→ₗ[K](J->K))
  (d:Function.Injective c)
  (f:Fintype.card J<Fintype.card I+Fintype.card B):
  ∃ u:I->K,u≠0/\∃ v:B->K,source u=c v:=by
 let L:(I⊕B->K)→ₗ[K](J->K):=
  {toFun:=fun v=>source (fun i=>v (.inl i))-c (fun b=>v (.inr b))
   map_add':=by
    intro a b
    change source ((fun i=>a (.inl i))+(fun i=>b (.inl i)))-
      c ((fun j=>a (.inr j))+(fun j=>b (.inr j)))=_
    rw[map_add,map_add]
    abel
   map_smul':=by
    intro a v
    change source (a • fun i=>v (.inl i))-c (a • fun b=>v (.inr b))=_
    rw[map_smul,map_smul,smul_sub]
    rfl}
 have g:Fintype.card J< Fintype.card (I⊕B):=by simpa only[Fintype.card_sum] using f
 obtain⟨w,hn,eq⟩:=cLo L g
 let u (i:I):=w (.inl i)
 let v (b:B):=w (.inr b)
 have e:source u=c v:=sub_eq_zero.mp eq
 refine⟨u,?_,v,e⟩
 intro zero
 have h:v=0:=d (by rw[<-e,zero,map_zero,map_zero])
 apply hn
 funext i
 cases i with
 | inl j=>exact congrFun zero j
 | inr b=>exact congrFun h b
end ProximityPrize.SubmissionBinaryLower.hDH
namespace ProximityPrize.SubmissionBinaryLower.urL
open Polynomial
open scoped BigOperators
variable {K:Type*} [Field K]
def aGo(P:Polynomial K[X])(D H:ℕ):Prop:=
 P.natDegree<=D/\∀ j,(P.coeff j).natDegree<=H
abbrev Box(D H:ℕ):=Fin (D+1)×Fin (H+1)
lemma dCT{P Q:Polynomial K[X]}{D H d h:ℕ}
  (p:aGo P D H)(q:aGo Q d h):aGo (P*Q) (D+d) (H+h):=by
 refine⟨natDegree_mul_le.trans (Nat.add_le_add p.1 q.1),?_⟩
 intro j
 rw[coeff_mul]
 apply natDegree_sum_le_of_forall_le
 intro i _
 exact natDegree_mul_le.trans (Nat.add_le_add (p.2 i.1) (q.2 i.2))
lemma exU{P:Polynomial K[X]}{D H:ℕ}(p:aGo P D H)(e:ℕ):
  aGo (P^e) (e*D) (e*H):=by
 induction e with
 | zero=>
  simp only[pow_zero,zero_mul]
  refine⟨by simp,?_⟩
  intro j
  by_cases a:j=0<;>simp[coeff_one,a]
 | succ e ih=>
  simpa only[pow_succ,Nat.succ_mul] using dCT ih p
noncomputable def decode {D H:ℕ}(v:Box D H->K):Polynomial K[X]:=
 ∑ j:Fin (D+1),monomial j.val (∑ a:Fin (H+1),monomial a.val (v (j,a)))
private lemma cLk{D H:ℕ}(v:Box D H->K)(j:Fin (D+1))(a:Fin (H+1)):
  ((decode v).coeff j.val).coeff a.val=v (j,a):=by
 classical
 unfold decode
 rw[Polynomial.finsetSum_coeff,Finset.sum_eq_single j]
 ·rw[coeff_monomial,Finsupp.single_eq_same,Polynomial.finsetSum_coeff,Finset.sum_eq_single a]
  ·simp
  ·intro i _ b
   have h:i.val≠a.val:=fun e=>b (Fin.ext e)
   simp[coeff_monomial,Finsupp.single_apply,h]
  ·exact fun n=>(n (Finset.mem_univ _)).elim
 ·intro i _ b
  have h:i.val≠j.val:=fun e=>b (Fin.ext e)
  simp[coeff_monomial,Finsupp.single_apply,h]
 ·exact fun n=>(n (Finset.mem_univ _)).elim
lemma cP4{D H:ℕ}(v:Box D H->K):aGo (decode v) D H:=by
 constructor
 ·unfold decode
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact(natDegree_monomial_le _).trans (by have:=j.isLt;omega)
 ·intro n
  unfold decode
  rw[Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro j _
  rw[coeff_monomial,Finsupp.single_apply]
  split
  ·apply natDegree_sum_le_of_forall_le
   intro a _
   exact(natDegree_monomial_le _).trans (by have:=a.isLt;omega)
  ·simp
private lemma fQf{D H:ℕ}{P Q:Polynomial K[X]}
  (p:aGo P D H)(q:aGo Q D H)
  (c: ∀ j:Fin (D+1),∀ a:Fin (H+1),(P.coeff j.val).coeff a.val=(Q.coeff j.val).coeff a.val):
  P=Q:=by
 apply Polynomial.ext
 intro j
 by_cases b:D< j
 ·rw[coeff_eq_zero_of_natDegree_lt (p.1.trans_lt b),coeff_eq_zero_of_natDegree_lt (q.1.trans_lt b)]
 apply Polynomial.ext
 intro a
 by_cases h:H< a
 ·rw[coeff_eq_zero_of_natDegree_lt ((p.2 j).trans_lt h),coeff_eq_zero_of_natDegree_lt ((q.2 j).trans_lt h)]
 exact c ⟨j,by omega⟩ ⟨a,by omega⟩
lemma hIg(D H:ℕ):Function.Injective (decode (K:=K) (D:=D) (H:=H)):=by
 intro a b c
 funext u
 rcases u with ⟨j,i⟩
 rw[<-cLk a j i,<-cLk b j i,c]
noncomputable def cvL (T:Polynomial K[X])(D H d h:ℕ):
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
lemma l4u(T:Polynomial K[X])(D H d h:ℕ)(e:T≠0)(cap:aGo T d h):
  Function.Injective (cvL T D H d h):=by
 intro a b c
 apply hIg D H
 apply mul_right_cancel₀ e
 apply fQf (dCT (cP4 a) cap) (dCT (cP4 b) cap)
 intro j i
 exact congrFun c (j,i)
lemma hQS(D H d h:ℕ)(c:d<=D)(e:h<=H):
  (D+1)*(H+1)<=((D-d+1)*(H-h+1))+d*(H+1)+h*(D+1):=by
 obtain⟨a,rfl⟩:=Nat.exists_eq_add_of_le c
 obtain⟨b,rfl⟩:=Nat.exists_eq_add_of_le e
 rw[Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
 nlinarith only[Nat.zero_le (d*h)]
lemma fpZ{I J L:Type*} [Fintype I] [Fintype J] [Fintype L]
  (s:(I->K)→ₗ[K](J->K))(o:L->(I->K)→ₗ[K]Polynomial K[X])
  (f:L->Polynomial K[X])(D H d h:L->ℕ)
  (w: ∀ j,f j≠0)(cap: ∀ j,aGo (f j) (d j) (h j))
  (q: ∀ j u,aGo (o j u) (D j+d j) (H j+h j))
  (n:Fintype.card J+(∑ j,(D j+d j+1)*(H j+h j+1)) <
   Fintype.card I+(∑ j,(D j+1)*(H j+1))):
  ∃ u:I->K,u≠0/\s u=0/\∀ j,f j∣o j u:=by
 classical
 let m:=J ⊕ (Σ j:L,Box (D j+d j) (H j+h j))
 let g:=Σ j:L,Box (D j) (H j)
 let left:(I->K)→ₗ[K](m->K):=
  {toFun:=fun u r=>match r with
    | .inl j=>s u j
    | .inr ⟨j,a⟩=> ((o j u).coeff a.1.val).coeff a.2.val
   map_add':=fun u v=>by
    funext r
    cases r<;>simp[Polynomial.coeff_add]
   map_smul':=fun c u=>by
    funext r
    cases r<;>simp[Polynomial.coeff_smul]}
 let right:(g->K)→ₗ[K](m->K):=
  {toFun:=fun u r=>match r with
    | .inl _=>0
    | .inr ⟨j,a⟩=> cvL (f j) (D j) (H j) (d j) (h j) (fun b=>u ⟨j,b⟩) a
   map_add':=fun u v=>by
    funext r
    cases r with
    | inl j=>simp
    | inr j=>
     rcases j with ⟨j,b⟩
     change cvL (f j) (D j) (H j) (d j) (h j)
      ((fun a=>u ⟨j,a⟩)+(fun a=>v ⟨j,a⟩)) b=_
     simp
   map_smul':=fun c u=>by
    funext r
    cases r with
    | inl j=>simp
    | inr j=>
     rcases j with ⟨j,b⟩
     change cvL (f j) (D j) (H j) (d j) (h j) (c • fun a=>u ⟨j,a⟩) b=_
     simp}
 have t:Function.Injective right:=by
  intro u v e
  funext ⟨j,a⟩
  have l:cvL (f j) (D j) (H j) (d j) (h j) (fun b=>u ⟨j,b⟩)=
    cvL (f j) (D j) (H j) (d j) (h j) (fun b=>v ⟨j,b⟩):=by
   funext b
   exact congrFun e (.inr ⟨j,b⟩)
  exact congrFun ((l4u (f j) (D j) (H j) (d j) (h j) (w j) (cap j)) l) a
 have p:Fintype.card m< Fintype.card I+Fintype.card g:=by
  simpa only[m,g,Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin] using n
 obtain⟨u,hu,v,eq⟩:=hDH.lNx left right t p
 refine⟨u,hu,?_,?_⟩
 ·funext j
  exact congrFun eq (.inl j)
 ·intro j
  let b:Box (D j) (H j)->K:=fun a=>v ⟨j,a⟩
  have l:o j u=decode b*f j:=by
   apply fQf (q j u) (dCT (cP4 b) (cap j))
   intro k a
   exact congrFun eq (.inr ⟨j,k,a⟩)
  refine⟨decode b,?_⟩
  rw[l,mul_comm]
end ProximityPrize.SubmissionBinaryLower.urL
section
namespace ProximityPrize.SubmissionBinaryLower.ueK
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq ucZ ucK
open ujb Fa BCHKSSubstitutionVanish
open ubx (linePow udz)
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
noncomputable def exceptional {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):Prop:=
 GU (f.F.coeff 1) (BinaryIRSProfile.domain i)=0
noncomputable def leading {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):K[X]:=
 (GU (f.F.coeff 0) (BinaryIRSProfile.domain i)).leadingCoeff
private lemma lower{a b:I->K}{q:ℕ}(f:Model a b q)(i:I)(j:ℕ)
  (c:j<2*f.k i-1):
  (al1 (BinaryIRSProfile.domain i) (linePow a b q i) (f.F.coeff 0)).coeff j=0 /\
   (al1 (BinaryIRSProfile.domain i) (linePow a b q i) (f.F.coeff 1)).coeff j=0:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow a b q i
 have h:=dhC (by decide:0< wY) x y f.fc (f.ord i)
 rw[<-f.eq] at h
 rw[cLT,cLT]
 exact⟨h.1 0 j (by simpa using c),h.2 0 j (by simpa using c)⟩
lemma uqz{b c:I->K}{q:ℕ}(f:Model b c q)(i:I)
  (e:f.k i=3):exceptional f i:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow b c q i
 let g:=al1 x y (f.F.coeff 1)
 have a:g.natDegree<=4:=by
  change (taylor y (GU (f.F.coeff 1) x)).natDegree<=4
  rw[natDegree_taylor]
  exact natDegree_map_le.trans f.quartic.le
 have h:g=0:=by
  apply Polynomial.ext
  intro j
  rw[coeff_zero]
  by_cases d:j<5
  ·exact(lower f i j (by simpa [e] using d)).2
  ·exact coeff_eq_zero_of_natDegree_lt (a.trans_lt (by omega))
 exact(taylor_eq_zero _ _).mp h
lemma leading_ne{b c:I->K}{q:ℕ}(f:Model b c q)(i:I)
  (a:exceptional f i):leading f i≠0:=by
 have h:=ftM (BinaryIRSProfile.domain i) (linePow b c q i)
  f.F f.irreducible f.slope a
 apply leadingCoeff_ne_zero.mpr
 exact fun z=>h ((taylor_eq_zero _ _).mpr z)
lemma usK{a c:I->K}{q H:ℕ}(f:Model a c q)
  (height:mixed q f.F<=H)(i:I):(leading f i).natDegree<=H:=by
 let x:=BinaryIRSProfile.domain i
 let g:=GU (f.F.coeff 0) x
 let b:=(f.F.coeff 0).coeff g.natDegree
 change g.leadingCoeff.natDegree<=H
 rw[<-coeff_natDegree,show g.coeff g.natDegree=Polynomial.eval (C x) b by
  unfold g at ⊢
  simp only[GU,coeff_map,Polynomial.coe_evalRingHom]
  rfl]
 rw[b.eval_eq_sum_range' (Nat.lt_succ_self b.natDegree)]
 apply natDegree_sum_le_of_forall_le
 intro j _
 apply natDegree_mul_le.trans
 have d:((C x:K[X])^j).natDegree=0:=by rw[<-map_pow,natDegree_C]
 rw[d,add_zero]
 by_cases n:b.coeff j=0
 ·simp[n]
 exact((ujW q H f.F).mp height 0 g.natDegree j n).trans' (Nat.le_add_right _ _)
private lemma iGJ{E:Type*} [Field E](g:BiPoly (Polynomial E))(x z:E):
  (GU g x).map (evalRingHom z)=(aqI g z).map (evalRingHom x):=by
 apply Polynomial.ext
 intro j
 simpa only[GU,aqI,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
  Polynomial.coe_evalRingHom,eval_C] using
  (Polynomial.eval_map_apply (p:=g.coeff j) (evalRingHom z) (C x)).symm
private lemma iH8(F:ContactPoly (Polynomial K))(z:K):
 (ubu F z).natDegree<=F.natDegree:=natDegree_map_le
private lemma iBi{b c:I->K}{q:ℕ}(f:Model b c q)(i:I)
  (a:exceptional f i)(z:K)(P:K[X])
  (e:evalContact (ubu f.F z) P=0):
  (((al1 (BinaryIRSProfile.domain i) (linePow b c q i) (f.F.coeff 0)).map (evalRingHom z))).eval
   (P.eval (BinaryIRSProfile.domain i)-(linePow b c q i).eval z)=0:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow b c q i
 let F:=ubu f.F z
 have d:F.natDegree<=1:=(iH8 f.F z).trans f.slope.le
 have h:=congrArg (Polynomial.eval x) ((hDK.hJC F d P).symm.trans e)
 have coeff (j:ℕ):F.coeff j=aqI (f.F.coeff j) z:=by
  simp only[F,ubu,aqI,coeff_map,Polynomial.coe_mapRingHom]
 have g (j:ℕ):((F.coeff j).eval P).eval x=
   ((GU (f.F.coeff j) x).map (evalRingHom z)).eval (P.eval x):=by
  rw[iGJ,<-coeff]
  exact(Polynomial.eval_map_apply (p:=F.coeff j) (evalRingHom x) P).symm
 rw[eval_add,eval_mul,eval_zero,g 0,g 1] at h
 have k:GU (f.F.coeff 1) x=0:=a
 rw[k,Polynomial.map_zero,eval_zero,zero_mul,add_zero] at h
 change ((taylor y (GU (f.F.coeff 0) x)).map (evalRingHom z)).eval (P.eval x-y.eval z)=0
 simpa only[map_taylor,Polynomial.coe_evalRingHom,taylor_eval_sub] using h
lemma bOM{b c:I->K}{q:ℕ}(f:Model b c q)(i:I)
  (a:exceptional f i):
  ∃ T:Polynomial K[X],T.natDegree<=5-(2*f.k i-1)/\T.leadingCoeff=leading f i /\
   al1 (BinaryIRSProfile.domain i) (linePow b c q i) (f.F.coeff 0)
    =X^(2*f.k i-1)*T:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow b c q i
 let g:=al1 x y (f.F.coeff 0)
 let n:=2*f.k i-1
 have p:g≠0:=ftM x y f.F f.irreducible f.slope a
 have t:g.natDegree<=5:=by
  change (taylor y (GU (f.F.coeff 0) x)).natDegree<=5
  rw[natDegree_taylor]
  exact natDegree_map_le.trans (f.degree 0)
 have l:X^n∣g:=by
  rw[X_pow_dvd_iff]
  exact fun j h=>(lower f i j h).1
 obtain⟨T,eq⟩:=l
 have o:T≠0:=by intro e;exact p (by rw[eq,e,mul_zero])
 have s:T.natDegree<=5-n:=by
  have d:=natDegree_mul (pow_ne_zero n Polynomial.X_ne_zero) o
  rw[<-eq,natDegree_X_pow] at d
  omega
 have m:g.leadingCoeff=leading f i:=leadingCoeff_taylor _ _
 have r:T.leadingCoeff=leading f i:=by
  rw[eq,leadingCoeff_mul,leadingCoeff_X_pow,one_mul] at m
  exact m
 exact⟨T,s,r,eq⟩
lemma u1F{c d:I->K}{q H:ℕ}(f:Model c d q)(i:I)
  (height:mixed q f.F<=H)(b:exceptional f i)(T:Polynomial K[X])
  (h:al1 (BinaryIRSProfile.domain i) (linePow c d q i) (f.F.coeff 0)
   =X^(2*f.k i-1)*T)(j:ℕ):(T.coeff j).natDegree<=H:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow c d q i
 let g:=al1 x y (f.F.coeff 0)
 let n:=2*f.k i-1
 have eq:g=X^n*T:=h
 have zero:al1 x y (f.F.coeff 1)=0:=by
  change taylor y (GU (f.F.coeff 1) x)=0
  have r:GU (f.F.coeff 1) x=0:=b
  rw[r,map_zero]
 have m:(ucz.localized x y f.fc).coeff 0=g.map Polynomial.C:=by
  rw[u2N,<-f.eq,u2M x y f.F f.slope.le,zero,Polynomial.map_zero,zero_mul,add_zero]
 have e:=umH.fq1 (by decide:0< wY) x y
  (ubx.ugF c d q i) f.fc f.F f.eq height f.degree 0
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro a l
 by_contra p
 have o:ufW.c3 ((ucz.localized x y f.fc).coeff 0) 0 (j+n) a≠0:=by
  rw[m,ufW.c3,coeff_map,coeff_C_zero,eq,coeff_X_pow_mul',
   if_pos (by omega:n<=j+n),Nat.add_sub_cancel]
  exact p
 have s:=e.seed 0 (j+n) a o
 simp only[one_mul,zero_mul,zero_add] at s
 omega
lemma fuq{b c:I->K}{q:ℕ}(f:Model b c q)(i:I)
  (a:exceptional f i):
  ∃ T:Polynomial K[X],T.natDegree<=5-(2*f.k i-1)/\T.leadingCoeff=leading f i /\
   al1 (BinaryIRSProfile.domain i) (linePow b c q i) (f.F.coeff 0)=X^(2*f.k i-1)*T /\
   ∀ z:K,(leading f i).eval z≠0 ->
    (T.map (evalRingHom z))≠0 /\
    ∀ P:K[X],evalContact (ubu f.F z) P=0 ->
     P.eval (BinaryIRSProfile.domain i)=b i+z^q*c i \/
     (T.map (evalRingHom z)).eval (P.eval (BinaryIRSProfile.domain i)-(b i+z^q*c i))=0:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow b c q i
 let g:=al1 x y (f.F.coeff 0)
 obtain⟨T,td,tL,eq⟩:=bOM f i a
 refine⟨T,td,tL,eq,?_⟩
 intro z l
 have n:T.map (evalRingHom z)≠0:=by
  intro e
  have h:=congrArg (fun p:K[X]=>p.coeff T.natDegree) e
  rw[coeff_map,coeff_natDegree,coeff_zero,Polynomial.coe_evalRingHom,tL] at h
  exact l h
 refine⟨n,?_⟩
 intro P m
 by_cases j:P.eval x=y.eval z
 ·exact Or.inl (by simpa only[y,udz] using j)
 ·right
  have d:=iBi f i a z P m
  change (g.map (evalRingHom z)).eval (P.eval x-y.eval z)=0 at d
  rw[show g=X^(2*f.k i-1)*T from eq,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,eval_mul,eval_pow,eval_X] at d
  exact(by
   simpa only[y,udz] using
    (mul_eq_zero.mp d).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr j)))
lemma ura{c e:I->K}{q:ℕ}(f:Model c e q)(i:I)
  (b:f.k i=3)(z:K)(h:(leading f i).eval z≠0)
  (P:K[X])(j:evalContact (ubu f.F z) P=0):
  P.eval (BinaryIRSProfile.domain i)=c i+z^q*e i:=by
 obtain⟨T,td,_,_,iV⟩:=fuq f i (uqz f i b)
 obtain⟨nz,alt⟩:=iV z h
 rcases alt P j with l|g
 ·exact l
 have d:(T.map (evalRingHom z)).natDegree=0:=Nat.eq_zero_of_le_zero
  (natDegree_map_le.trans (by simpa [b] using td))
 have a:=eq_C_of_natDegree_eq_zero d
 rw[a,eval_C] at g
 exact False.elim (nz (by rw[a,g,Polynomial.C_0]))
lemma hSd{c d:I->K}{q H:ℕ}(f:Model c d q)
  (height:mixed q f.F<=H)(a:Finset I)(g: ∀ i∈a,exceptional f i)
  (b:Finset K):
  (a.biUnion fun i=>b.filter fun z=>(leading f i).eval z=0).card<=a.card*H:=by
 classical
 calc
  _ <= ∑ i∈a,(b.filter fun z=>(leading f i).eval z=0).card:=Finset.card_biUnion_le
  _ <= ∑ _i∈a,H:=by
   apply Finset.sum_le_sum
   intro i h
   have e:(b.filter fun z=>(leading f i).eval z=0)⊆(leading f i).roots.toFinset:=by
    intro z j
    exact Multiset.mem_toFinset.mpr ((mem_roots (leading_ne f i (g i h))).mpr (Finset.mem_filter.mp j).2)
   exact(Finset.card_le_card e).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (usK f height i)))
  _=_:=by simp
end ProximityPrize.SubmissionBinaryLower.ueK
end
section
namespace ProximityPrize.SubmissionBinaryLower.ecL
open Polynomial ubi BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1000000
local notation (priority:=high) "X" => Polynomial.X
lemma hAR{A R:Type*} [CommSemiring A] [CommSemiring R]
  (Q:Polynomial A)(a:A→+*R)(x:R)(b:A)(s:ℕ)
  (e:x∣a b)(f: ∀ l< s,b^(s-l)∣Q.coeff l):
  x^s∣Q.eval₂ a x:=by
 rw[Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self Q.natDegree)]
 apply Finset.dvd_sum
 intro l _
 by_cases d:l< s
 ·have c:x^(s-l)∣a (Q.coeff l):=by
   apply(pow_dvd_pow_of_dvd e _).trans
   simpa only[map_pow] using _root_.map_dvd a (f l d)
  have m:=mul_dvd_mul c (dvd_refl (x^l))
  rw[<-pow_add,show s-l+l=s by omega] at m
  exact m
 ·exact dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.le_of_not_gt d)) _
private lemma mKv{K:Type*} [Field K](G:BiPoly (Polynomial K))
  (z:K)(P:K[X]):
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
   simp only[triEval,aqI,Polynomial.map_monomial,Polynomial.coe_mapRingHom,
    Polynomial.eval_monomial,Polynomial.eval₂_monomial,Polynomial.coe_eval₂RingHom,RingHom.comp_apply]
   rw[<-C_mul_X_pow_eq_monomial]
   ac_rfl
lemma hQo{K:Type*} [Field K](G:BiPoly (Polynomial K))(x z:K)
  (y P:K[X])(T:Polynomial K[X])(s:ℕ)
  (f:(T.map (evalRingHom z)).eval (P.eval x-y.eval z)=0)
  (g: ∀ l< s,T^(s-l)∣(Polynomial.Bivariate.swap (Fa.ad8 G x y)).coeff l):
  (X-C x)^s∣triEval G z P:=by
 let V:=P.comp (X+C x)-C (y.eval z)
 let c:Polynomial K[X]→+*K[X]:=eval₂RingHom (Polynomial.C.comp (evalRingHom z)) V
 have q:(X:K[X])∣c T:=by
  apply Polynomial.X_dvd_iff.mpr
  have n:c T=((T.map (evalRingHom z)).map Polynomial.C).eval V:=by
   dsimp only[c]
   rw[Polynomial.coe_eval₂RingHom,eval₂_eq_eval_map,map_map]
  rw[n,coeff_zero_eq_eval_zero]
  have k:=Polynomial.eval_map_apply (p:=(T.map (evalRingHom z)).map
   (Polynomial.C:K→+*K[X])) (evalRingHom (0:K)) V
  have o:(((T.map (evalRingHom z)).map (Polynomial.C:K→+*K[X])).map (evalRingHom 0))=
    (T.map (evalRingHom z)):=by
   have e:(evalRingHom (0:K)).comp (Polynomial.C:K→+*K[X])=RingHom.id K:=by ext a;simp
   rw[map_map,e,Polynomial.map_id]
  rw[o,Polynomial.coe_evalRingHom] at k
  rw[<-k]
  simpa only[V,eval_sub,eval_comp,eval_add,eval_X,eval_C,zero_add] using f
 have h:=hAR (Polynomial.Bivariate.swap (Fa.ad8 G x y)) c X T s q g
 have m:(X:K[X])^s∣triEval (Fa.ad8 G x y) z V:=
  (mKv (Fa.ad8 G x y) z V) ▸ h
 have j:=fv4 G (C x) y z
 rw[eval_C] at j
 have b:=hHy (aqI G z) P x (y.eval z)
 rw[<-j] at b
 have comp:(triEval G z P).comp (X+C x)=triEval (Fa.ad8 G x y) z V:=b
 rw[<-comp] at m
 let ψ:K[X]→+*K[X]:=compRingHom (X-C x)
 have d:=_root_.map_dvd ψ m
 change (X^s).comp (X-C x)∣((triEval G z P).comp (X+C x)).comp (X-C x) at d
 simpa only[pow_comp,X_comp,comp_assoc,add_comp,C_comp,sub_add_cancel,comp_X] using d
private lemma jcX{I:Type*} [Fintype I] [DecidableEq I](S:Finset I)(a:ℕ):
  (∑ i:I,if i∈S then a else 0)=S.card*a:=by
 rw[<-Finset.sum_filter,show Finset.univ.filter (·∈S)=S by ext i;simp,Finset.sum_const]
 simp
lemma capture{K I:Type*} [Field K] [Fintype I] [DecidableEq I]
  (x:I↪K)(y:I->K[X])(G:BiPoly (Polynomial K))(z:K)(P:K[X])
  (m s W:ℕ)(e b a:Finset I)(k:a⊆e)
  (g:I->Polynomial K[X])
  (d: ∀ i∈e,P.eval (x i)=(y i).eval z)
  (B: ∀ i,Fa.ahY G (x i) (y i)
   (m+(if i∈b then s else 0)+(if i∈a then 3*s else 0)))
  (o: ∀ i∈b,∀ l< s,(g i)^(s-l)∣
   (Polynomial.Bivariate.swap (Fa.ad8 G (x i) (y i))).coeff l)
  (u: ∀ i∈b,i∉e ->
   ((g i).map (evalRingHom z)).eval (P.eval (x i)-(y i).eval z)=0)
  (j:(triEval G z P).natDegree<=W)
  (q:W< m*e.card+s*(b.card+3*a.card)):
  triEval G z P=0:=by
 classical
 by_contra A
 let c (i:I):=(if i∈e then m else 0)+(if i∈b then s else 0)+
  (if i∈a then 3*s else 0)
 have w (i:I)(_:i∈(Finset.univ:Finset I)):(X-C (x i))^(c i)∣triEval G z P:=by
  by_cases h:i∈e
  ·have r:=Fa.dh9 G (x i) z (y i) P _
    (B i) (d i h) A
   apply(le_rootMultiplicity_iff (p:=triEval G z P) A).mp
   change c i<=(triEval G z P).rootMultiplicity (x i)
   rw[show c i=m+(if i∈b then s else 0)+(if i∈a then 3*s else 0) by
    simp only[c,ite_eq_left h]]
   exact r
  have D:i∉a:=fun f=>h (k f)
  by_cases t:i∈b
  ·simpa only[c,ite_eq_right h,ite_eq_right D,ite_eq_left t,zero_add,add_zero] using
    hQo G (x i) z (y i) P (g i) s (u i t h) (o i t)
  ·simp only[c,ite_eq_right h,ite_eq_right D,ite_eq_right t,zero_add,pow_zero,one_dvd]
 have n:=(lY.utE Finset.univ x x.injective
  (triEval G z P) A c w).trans j
 have v:(∑ i:I,c i)=m*e.card+s*(b.card+3*a.card):=by
  simp only[c,Finset.sum_add_distrib,jcX]
  ring
 rw[v] at n
 exact(not_le_of_gt q) n
end ProximityPrize.SubmissionBinaryLower.ecL
end
section
namespace ProximityPrize.SubmissionBinaryLower.utQ
open Polynomial ubi ucq BCHKSSubstitutionVanish
open urL (Box aGo)
open scoped BigOperators
set_option maxHeartbeats 1000000
local notation (priority:=high) "X" => Polynomial.X
abbrev aJR(w q W T d:ℕ):=
 Σ j:Fin (d+1),Box (W-w*j.val) (T-q*j.val)
lemma hGx(w q W T d:ℕ):
  Fintype.card (aJR w q W T d)=
   ∑ j∈Finset.range (d+1),(W-w*j+1)*(T-q*j+1):=by
 simp only[aJR,Fintype.card_sigma,Box,Fintype.card_prod,Fintype.card_fin]
 exact Fin.sum_univ_eq_sum_range (fun j=>(W-w*j+1)*(T-q*j+1)) (d+1)
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def poly {w q W T d:ℕ}(v:aJR w q W T d->K):BiPoly (Polynomial K):=
 ∑ j:Fin (d+1),monomial j.val (urL.decode
  (D:=W-w*j.val) (H:=T-q*j.val) (fun i=>v ⟨j,i⟩))
private lemma epJ{w q W T d:ℕ}(v:aJR w q W T d->K)(j:Fin (d+1)):
  (poly v).coeff j.val=urL.decode (fun i=>v ⟨j,i⟩):=by
 classical
 unfold poly
 rw[Polynomial.finsetSum_coeff,Finset.sum_eq_single j]
 ·simp
 ·intro i _ a
  have n:i.val≠j.val:=fun e=>a (Fin.ext e)
  simp[coeff_monomial,Finsupp.single_apply,n]
 ·exact fun h=>(h (Finset.mem_univ _)).elim
lemma hOF(w q W T d:ℕ):Function.Injective (poly (K:=K) (w:=w) (q:=q) (W:=W) (T:=T) (d:=d)):=by
 intro a b c
 funext ⟨j,i⟩
 have e:=congrArg (fun p:BiPoly (Polynomial K)=>p.coeff j.val) c
 rw[epJ,epJ] at e
 exact congrFun (urL.hIg _ _ e) i
lemma ehh{w q W T d:ℕ}(v:aJR w q W T d->K):(poly v).natDegree<=d:=by
 unfold poly
 apply natDegree_sum_le_of_forall_le
 intro j _
 exact(natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp j.isLt)
lemma cLU{w q W T d:ℕ}(v:aJR w q W T d->K)(c:w*d<=W):
  (∀ y x,(((poly v).coeff y).coeff x).natDegree<=T) /\
   (∀ y x,((poly v).coeff y).coeff x≠0->x+w*y<=W):=by
 have b (y x:ℕ)(h:y<=d):
   ((poly v).coeff y).natDegree<=W-w*y/\(((poly v).coeff y).coeff x).natDegree<=T-q*y:=by
  let j:Fin (d+1):=⟨y,by omega⟩
  have e:=urL.cP4 (D:=W-w*j.val) (H:=T-q*j.val) (fun i=>v ⟨j,i⟩)
  rw[<-epJ v j] at e
  exact⟨e.1,e.2 x⟩
 have a (y:ℕ)(h:d< y):(poly v).coeff y=0:=
  coeff_eq_zero_of_natDegree_lt ((ehh v).trans_lt h)
 constructor
 ·intro y x
  rcases le_or_gt y d with h | h
  ·exact(b y x h).2.trans (Nat.sub_le ..)
  ·simp[a y h]
 ·intro y x g
  have h:y<=d:=by by_contra r;exact g (by simp[a y (by omega)])
  have f:w*y<=W:=(Nat.mul_le_mul_left w h).trans c
  have k:=(le_natDegree_of_ne_zero g).trans (b y x h).1
  omega
noncomputable def ctO (w q W T d:ℕ):
  (aJR w q W T d->K)→ₗ[K]BiPoly (Polynomial K) where
 toFun:=poly
 map_add' a b:=by
  simp only[poly,urL.decode,Pi.add_apply,map_add,Finset.sum_add_distrib]
 map_smul' a b:=by
  simp only[poly,urL.decode,Pi.smul_apply,Finset.smul_sum,smul_monomial,RingHom.id_apply]
private lemma mmW{D H:ℕ}(p:Polynomial K[X])(b:aGo p D H)(x:K)(i:ℕ):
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
private lemma mmX{w q W T d:ℕ}(v:aJR w q W T d->K)
  (x:K)(y:K[X])(o:y.natDegree<=q)(e:q*d<=T)(j:Fin (d+1))(l i:ℕ):
  (((uiq x y) (monomial j.val (urL.decode
   (D:=W-w*j.val) (H:=T-q*j.val) (fun k=>v ⟨j,k⟩)))).coeff l |>.coeff i).natDegree<=T-q*l:=by
 let g:=urL.decode (D:=W-w*j.val) (H:=T-q*j.val) (fun k=>v ⟨j,k⟩)
 have h:aGo g (W-w*j.val) (T-q*j.val):=urL.cP4 _
 rw[<-C_mul_X_pow_eq_monomial,map_mul,map_pow,hy4,egj,coeff_C_mul,coeff_X_add_C_pow]
 have b (a:ℕ):(a:Polynomial K[X])=C (C (a:K)):=by
  rw[map_natCast,map_natCast]
 rw[b,<-map_pow,<-C_mul,coeff_mul_C]
 by_cases c:j.val< l
 ·rw[Nat.choose_eq_zero_of_lt c]
  simp
 have le:=mmW g h x i
 have p:(y^(j.val-l)*(C (j.val.choose l:K))).natDegree<=(j.val-l)*q:=by
  apply natDegree_mul_le.trans
  rw[natDegree_C,add_zero]
  exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ o)
 apply natDegree_mul_le.trans
 have m:q*j.val<=T:=(Nat.mul_le_mul_left q (Nat.lt_succ_iff.mp j.isLt)).trans e
 have f:=Nat.add_le_add le p
 have n:(T-q*j.val)+(j.val-l)*q=T-q*l:=by
  rw[mul_comm (j.val-l),Nat.mul_sub_left_distrib]
  have h:=Nat.mul_le_mul_left q (Nat.le_of_not_gt c)
  omega
 exact f.trans n.le
lemma fvR{w q W T d:ℕ}(v:aJR w q W T d->K)
  (x:K)(y:K[X])(b:y.natDegree<=q)(a:q*d<=T)(l i:ℕ):
  ((((Fa.ad8 (poly v) x y).coeff l).coeff i)).natDegree<=T-q*l:=by
 rw[<-u0S,poly,map_sum,Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff]
 exact natDegree_sum_le_of_forall_le _ _ (fun j _=>mmX v x y b a j l i)
end ProximityPrize.SubmissionBinaryLower.utQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwO
open Polynomial ubi utQ
open urL (aGo exU fpZ hQS)
open scoped BigOperators
set_option maxHeartbeats 1000000
local notation (priority:=high) "X" => Polynomial.X
abbrev bGO{I:Type*}(r:I->ℕ)(q T:ℕ):=
 Σ i:I,Σ j:Fin (r i),Fin (r i-j.val)×Fin (T-q*j.val+1)
lemma hOf{I:Type*} [Fintype I](r:I->ℕ)(q T:ℕ):
  Fintype.card (bGO r q T)=∑ i,∑ j∈Finset.range (r i),(r i-j)*(T-q*j+1):=by
 simp only[bGO,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 apply Finset.sum_congr rfl
 intro i _
 exact Fin.sum_univ_eq_sum_range (fun j=>(r i-j)*(T-q*j+1)) (r i)
private lemma cP3{R:Type*} [CommRing R](P:Polynomial R[X])(a b:ℕ):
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
private lemma mm4{w q W T d:ℕ}(v:aJR w q W T d->K)
  (x:K)(y:K[X]):(Fa.ad8 (poly v) x y).natDegree<=d:=by
 change (((taylor (C y) (poly v)).map (Polynomial.compRingHom (X+C (C x))))).natDegree<=d
 apply natDegree_map_le.trans
 rw[natDegree_taylor]
 exact ehh v
lemma f2g{w q W T d:ℕ}(v:aJR w q W T d->K)
  (x:K)(y:K[X])(c:y.natDegree<=q)(a:q*d<=T)(l:ℕ):
  aGo ((Polynomial.Bivariate.swap (Fa.ad8 (poly v) x y)).coeff l) d T:=by
 constructor
 ·apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j b
  rw[cP3,coeff_eq_zero_of_natDegree_lt ((mm4 v x y).trans_lt b),coeff_zero]
 ·intro j
  rw[cP3]
  exact(fvR v x y c a j l).trans (Nat.sub_le _ _)
noncomputable def fIv (x:K)(y:K[X]):
  BiPoly (Polynomial K)→ₗ[K]BiPoly (Polynomial K):=
 ((Polynomial.Bivariate.swap (R:=Polynomial K)).toLinearMap.restrictScalars K).comp
  (u9i.dih x y)
lemma fum{w q W T d r:ℕ}(v:aJR w q W T d->K)
  (x:K)(y:K[X])(g:y.natDegree<=q)(c:q*d<=T)
  (zero: ∀ (j:Fin r)(i:Fin (r-j.val))(a:Fin (T-q*j.val+1)),
   (((Fa.ad8 (poly v) x y).coeff j.val).coeff i.val).coeff a.val=0):
  Fa.ahY (poly v) x y r:=by
 intro i j k
 apply Polynomial.ext
 intro a
 rw[coeff_zero]
 by_cases b:T-q*j< a
 ·exact coeff_eq_zero_of_natDegree_lt ((fvR v x y g c j i).trans_lt b)
 ·have h:j< r:=by omega
  have e:i< r-j:=by omega
  have f:a< T-q*j+1:=by omega
  exact zero ⟨j,h⟩ ⟨i,e⟩ ⟨a,f⟩
lemma interpolate{I:Type*} [Fintype I]{w q W T d s H:ℕ}
  (x:I->K)(y:I->K[X])(hy: ∀ i,(y i).natDegree<=q)(r:I->ℕ)
  (E:Finset I)(g:I->Polynomial K[X])
  (t: ∀ i∈E,g i≠0)
  (p: ∀ i∈E,aGo (g i) 2 H)
  (B:w*d<=W)(N:q*d<=T)
  (U:2*s<=d)(height:H*s<=T)
  (kO:Fintype.card (bGO r q T)+E.card*(∑ l:Fin s,(s-l.val))*(2*(T+1)+H*(d+1)) <
   Fintype.card (aJR w q W T d)):
  ∃ G:BiPoly (Polynomial K),G≠0/\G.natDegree<=d /\
   (∀ j i,((G.coeff j).coeff i).natDegree<=T) /\
   (∀ z (P:K[X]),P.natDegree<=w->(triEval G z P).natDegree<=W) /\
   Fe.Gl.tG G w<=W /\
   (∀ i,Fa.ahY G (x i) (y i) (r i)) /\
   ∀ i∈E,∀ l< s,(g i)^(s-l)∣(Polynomial.Bivariate.swap (Fa.ad8 G (x i) (y i))).coeff l:=by
 classical
 let c:=aJR w q W T d
 let o:=bGO r q T
 let L:=E×Fin s
 let b (j:L):=s-j.2.val
 let m (j:L):=2*b j
 let n (j:L):=H*b j
 let D (j:L):=d-m j
 let M (j:L):=T-n j
 have bd (j:L):m j<=d:=(Nat.mul_le_mul_left 2 (Nat.sub_le ..)).trans U
 have bs (j:L):n j<=T:=(Nat.mul_le_mul_left H (Nat.sub_le ..)).trans height
 have e (j:L):D j+m j=d:=Nat.sub_add_cancel (bd j)
 have f (j:L):M j+n j=T:=Nat.sub_add_cancel (bs j)
 let A (i:I):(c->K)→ₗ[K]BiPoly (Polynomial K):=
  (u9i.dih (x i) (y i)).comp (ctO w q W T d)
 let O:(c->K)→ₗ[K](o->K):=
  {toFun:=fun v ⟨i,j,k,a⟩=> (((A i v).coeff j.val).coeff k.val).coeff a.val
   map_add':=fun u v=>by funext ⟨i,j,k,a⟩;simp[coeff_add]
   map_smul':=fun a v=>by funext ⟨i,j,k,l⟩;simp[Polynomial.coeff_smul]}
 let J (j:L):(c->K)→ₗ[K]Polynomial K[X]:=
  ((Polynomial.lcoeff (Polynomial K[X]) j.2.val).restrictScalars K).comp
   ((fIv (x j.1) (y j.1)).comp (ctO w q W T d))
 let Q (j:L):=(g j.1)^(b j)
 have F (j:L):aGo (Q j) (m j) (n j):=by
  simpa only[Q,m,n,Nat.mul_comm 2,Nat.mul_comm H] using exU (p j.1 j.1.property) (b j)
 have jq (j:L)(v:c->K):aGo (J j v) (D j+m j) (M j+n j):=by
  rw[e,f]
  exact f2g v (x j.1) (y j.1) (hy j.1) N j.2.val
 have C (j:L):
   (D j+m j+1)*(M j+n j+1)<=(D j+1)*(M j+1)+b j*(2*(T+1)+H*(d+1)):=by
  rw[e,f]
  calc
   _<=(D j+1)*(M j+1)+m j*(T+1)+n j*(d+1):=
    hQS d T (m j) (n j) (bd j) (bs j)
   _=_:=by dsimp only[m,n];ring
 have V:=Finset.sum_le_sum (fun j (_:j∈Finset.univ)=>C j)
 simp only[Finset.sum_add_distrib,<-Finset.sum_mul] at V
 have S:(∑ j:L,b j)=E.card*(∑ l:Fin s,(s-l.val)):=by
  rw[Fintype.sum_prod_type]
  simp[L,b,nsmul_eq_mul]
 rw[S] at V
 have sc:Fintype.card o+(∑ j:L,(D j+m j+1)*(M j+n j+1)) <
   Fintype.card c+(∑ j:L,(D j+1)*(M j+1)):=by
  have wb:Fintype.card o+E.card*(∑ l:Fin s,(s-l.val))*(2*(T+1)+H*(d+1))<
    Fintype.card c:=kO
  omega
 obtain⟨v,vne,vord,vjets⟩:=fpZ O J Q D M m n
  (fun j=>pow_ne_zero _ (t _ j.1.property)) F jq sc
 have R:poly (0:c->K)=0:=(ctO w q W T d).map_zero
 refine⟨poly v,fun h=>vne (hOF w q W T d (h.trans R.symm)),ehh v,
  (cLU v B).1, ?_, ?_, ?_, ?_⟩
 ·intro z P hp
  exact BCHKSSubstitutionVanish.fvU (poly v) z P w W hp (cLU v B).2
 ·unfold Fe.Gl.tG
  apply Finset.sup_le
  intro j hj
  have wa:(poly v).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have hd:=(cLU v B).2 j ((poly v).coeff j).natDegree
   (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr wa)
  omega
 ·intro i
  apply fum v _ _ (hy i) N
  intro j k l
  exact congrFun vord ⟨i,j,k,l⟩
 ·intro i hi l ls
  exact vjets (⟨i,hi⟩,⟨l,ls⟩)
