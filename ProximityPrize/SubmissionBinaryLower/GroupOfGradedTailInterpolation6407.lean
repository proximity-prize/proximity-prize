import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.uAnk
open ubw
theorem uCBo {K I J B:Type*} [Field K] [Fintype I] [Fintype J] [Fintype B]
  (source:(I-> K)→ₗ[K](J-> K)) (multipliers:(B-> K)→ₗ[K](J-> K))
  (injective:Function.Injective multipliers)
  (surplus:Fintype.card J<Fintype.card I+Fintype.card B):
  ∃ u:I-> K,u≠0/\∃ v:B-> K,source u=multipliers v:=by
 let L:(I⊕B-> K)→ₗ[K](J-> K):=
  {toFun:=fun v=> source (fun i=> v (.inl i))-multipliers (fun b=> v (.inr b))
   map_add':=by
    intro a b
    change source ((fun i=> a (.inl i))+(fun i=> b (.inl i)))-
      multipliers ((fun j=> a (.inr j))+(fun j=> b (.inr j)))=_
    rw[map_add,map_add]
    abel
   map_smul':=by
    intro a v
    change source (a • fun i=> v (.inl i))-multipliers (a • fun b=> v (.inr b))=_
    rw[map_smul,map_smul,smul_sub]
    rfl }
 have count:Fintype.card J< Fintype.card (I⊕B):=by simpa only [Fintype.card_sum] using surplus
 obtain ⟨w,hn,eq⟩:=uAAg L count
 let u (i:I):=w (.inl i)
 let v (b:B):=w (.inr b)
 have e:source u=multipliers v:=sub_eq_zero.mp eq
 refine ⟨u,?_ ,v,e⟩
 intro zero
 have ze:v=0:=injective (by rw[<-e,zero,map_zero,map_zero])
 apply hn
 funext i
 cases i with
 | inl j=> exact congrFun zero j
 | inr b=> exact congrFun ze b
end ProximityPrize.SubmissionBinaryLower.uAnk
namespace ProximityPrize.SubmissionBinaryLower.urL
open Polynomial
open scoped BigOperators
variable {K:Type*} [Field K]
def InBox (P:Polynomial K[X]) (D H:ℕ):Prop:=
 P.natDegree<= D/\∀ j,(P.coeff j).natDegree<= H
abbrev Box (D H:ℕ):=Fin (D+1) × Fin (H+1)
theorem box_mul {P Q:Polynomial K[X]} {D H d h:ℕ}
  (p:InBox P D H) (q:InBox Q d h):InBox (P*Q) (D+d) (H+h):=by
 refine ⟨natDegree_mul_le.trans (Nat.add_le_add p.1 q.1),?_⟩
 intro j
 rw[coeff_mul]
 apply natDegree_sum_le_of_forall_le
 intro i _
 exact natDegree_mul_le.trans (Nat.add_le_add (p.2 i.1) (q.2 i.2))
theorem box_pow {P:Polynomial K[X]} {D H:ℕ} (p:InBox P D H) (e:ℕ):
  InBox (P^e) (e*D) (e*H):=by
 induction e with
 | zero=>
  simp only[pow_zero,zero_mul]
  refine ⟨by simp,?_⟩
  intro j
  by_cases zj:j=0<;>simp[coeff_one,zj]
 | succ e ih=>
  simpa only [pow_succ,Nat.succ_mul] using box_mul ih p
noncomputable def decode {D H:ℕ} (v:Box D H-> K):Polynomial K[X]:=
 ∑ j:Fin (D+1),monomial j.val (∑ a:Fin (H+1),monomial a.val (v (j,a)))
private theorem uAAY {D H:ℕ} (v:Box D H-> K) (j:Fin (D+1)) (a:Fin (H+1)):
  ((decode v).coeff j.val).coeff a.val=v (j,a):=by
 classical
 unfold decode
 rw[Polynomial.finsetSum_coeff,Finset.sum_eq_single j]
 .rw[coeff_monomial,Finsupp.single_eq_same,Polynomial.finsetSum_coeff,Finset.sum_eq_single a]
  .simp
  .intro i _ ne
   have h:i.val≠a.val:=fun e=> ne (Fin.ext e)
   simp[coeff_monomial,Finsupp.single_apply,h]
  .exact fun n=> (n (Finset.mem_univ _)).elim
 .intro i _ ne
  have h:i.val≠j.val:=fun e=> ne (Fin.ext e)
  simp[coeff_monomial,Finsupp.single_apply,h]
 .exact fun n=> (n (Finset.mem_univ _)).elim
theorem decode_box {D H:ℕ} (v:Box D H-> K):InBox (decode v) D H:=by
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
private theorem boxed_ext {D H:ℕ} {P Q:Polynomial K[X]}
  (p:InBox P D H) (q:InBox Q D H)
  (same: ∀ j:Fin (D+1),∀ a:Fin (H+1),(P.coeff j.val).coeff a.val=(Q.coeff j.val).coeff a.val):
  P=Q:=by
 apply Polynomial.ext
 intro j
 by_cases high:D< j
 .rw[coeff_eq_zero_of_natDegree_lt (p.1.trans_lt high),coeff_eq_zero_of_natDegree_lt (q.1.trans_lt high)]
 apply Polynomial.ext
 intro a
 by_cases h:H< a
 .rw[coeff_eq_zero_of_natDegree_lt ((p.2 j).trans_lt h),coeff_eq_zero_of_natDegree_lt ((q.2 j).trans_lt h)]
 exact same ⟨j,by omega⟩ ⟨a,by omega⟩
theorem uAsu (D H:ℕ):Function.Injective (decode (K:=K) (D:=D) (H:=H)):=by
 intro a b equal
 funext u
 rcases u with ⟨j,i⟩
 rw[<-uAAY a j i,<-uAAY b j i,equal]
noncomputable def mulRows (T:Polynomial K[X]) (D H d h:ℕ):
  (Box D H-> K)→ₗ[K](Box (D+d) (H+h)-> K) where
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
theorem uCYy (T:Polynomial K[X]) (D H d h:ℕ) (nz:T≠0) (cap:InBox T d h):
  Function.Injective (mulRows T D H d h):=by
 intro a b same
 apply uAsu D H
 apply mul_right_cancel₀ nz
 apply boxed_ext (box_mul (decode_box a) cap) (box_mul (decode_box b) cap)
 intro j i
 exact congrFun same (j,i)
theorem uBEb (D H d h:ℕ) (dd:d<= D) (hh:h<= H):
  (D+1)*(H+1)<=((D-d+1)*(H-h+1))+d*(H+1)+h*(D+1):=by
 obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le dd
 obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le hh
 rw[Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
 nlinarith only[Nat.zero_le (d*h)]
theorem uAd9 {I J L:Type*} [Fintype I] [Fintype J] [Fintype L]
  (ord:(I-> K)→ₗ[K](J-> K)) (jet:L->(I-> K)→ₗ[K]Polynomial K[X])
  (tail:L-> Polynomial K[X]) (D H d h:L->ℕ)
  (ne: ∀ j,tail j≠0) (cap: ∀ j,InBox (tail j) (d j) (h j))
  (jets: ∀ j u,InBox (jet j u) (D j+d j) (H j+h j))
  (surplus:Fintype.card J+(∑ j,(D j+d j+1)*(H j+h j+1)) <
   Fintype.card I+(∑ j,(D j+1)*(H j+1))):
  ∃ u:I-> K,u≠0/\ord u=0/\∀ j,tail j∣jet j u:=by
 classical
 let Rows:=J ⊕ (Σ j:L,Box (D j+d j) (H j+h j))
 let Extras:=Σ j:L,Box (D j) (H j)
 let left:(I-> K)→ₗ[K](Rows-> K):=
  {toFun:=fun u r=> match r with
    | .inl j=> ord u j
    | .inr ⟨j,a⟩=> ((jet j u).coeff a.1.val).coeff a.2.val
   map_add':=fun u v=> by
    funext r
    cases r<;>simp[Polynomial.coeff_add]
   map_smul':=fun c u=> by
    funext r
    cases r<;>simp[Polynomial.coeff_smul] }
 let right:(Extras-> K)→ₗ[K](Rows-> K):=
  {toFun:=fun u r=> match r with
    | .inl _=> 0
    | .inr ⟨j,a⟩=> mulRows (tail j) (D j) (H j) (d j) (h j) (fun b=> u ⟨j,b⟩) a
   map_add':=fun u v=> by
    funext r
    cases r with
    | inl j=> simp
    | inr j=>
     rcases j with ⟨j,b⟩
     change mulRows (tail j) (D j) (H j) (d j) (h j)
      ((fun a=> u ⟨j,a⟩)+(fun a=> v ⟨j,a⟩)) b=_
     simp
   map_smul':=fun c u=> by
    funext r
    cases r with
    | inl j=> simp
    | inr j=>
     rcases j with ⟨j,b⟩
     change mulRows (tail j) (D j) (H j) (d j) (h j) (c • fun a=> u ⟨j,a⟩) b=_
     simp }
 have inj:Function.Injective right:=by
  intro u v e
  funext ⟨j,a⟩
  have equal:mulRows (tail j) (D j) (H j) (d j) (h j) (fun b=> u ⟨j,b⟩) =
    mulRows (tail j) (D j) (H j) (d j) (h j) (fun b=> v ⟨j,b⟩):=by
   funext b
   exact congrFun e (.inr ⟨j,b⟩)
  exact congrFun ((uCYy (tail j) (D j) (H j) (d j) (h j) (ne j) (cap j)) equal) a
 have cards:Fintype.card Rows< Fintype.card I+Fintype.card Extras:=by
  simpa only [Rows,Extras,Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin] using surplus
 obtain ⟨u,hu,v,eq⟩:=uAnk.uCBo left right inj cards
 refine ⟨u,hu,?_,?_⟩
 .funext j
  exact congrFun eq (.inl j)
 .intro j
  let b:Box (D j) (H j)-> K:=fun a=> v ⟨j,a⟩
  have equal:jet j u=decode b*tail j:=by
   apply boxed_ext (jets j u) (box_mul (decode_box b) (cap j))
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
open ubx (linePow udz)
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def exceptional {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):Prop:=
 evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)=0
noncomputable def leading {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):K[X]:=
 (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).leadingCoeff
private theorem lower {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (j:ℕ)
  (small:j<2*f.k i-1):
  (ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 0)).coeff j=0 /\
   (ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 1)).coeff j=0:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 have h:=uADv (by decide:0< wY) x y f.fc (f.ord i)
 rw[<-f.eq] at h
 rw[uABU,uABU]
 exact ⟨h.1 0 j (by simpa using small),h.2 0 j (by simpa using small)⟩
theorem uqz {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q) (i:I)
  (three:f.k i=3):exceptional f i:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 1)
 have degree:g.natDegree<=4:=by
  change (taylor y (evalXAt (f.F.coeff 1) x)).natDegree<=4
  rw[natDegree_taylor]
  exact natDegree_map_le.trans f.quartic.le
 have zg:g=0:=by
  apply Polynomial.ext
  intro j
  rw[coeff_zero]
  by_cases small:j<5
  .exact (lower f i j (by simpa [three] using small)).2
  .exact coeff_eq_zero_of_natDegree_lt (degree.trans_lt (by omega))
 exact (taylor_eq_zero _ _).mp zg
theorem leading_ne {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q) (i:I)
  (exception:exceptional f i):leading f i≠0:=by
 have h:=uAi6 (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
  f.F f.irreducible f.slope exception
 apply leadingCoeff_ne_zero.mpr
 exact fun z=> h ((taylor_eq_zero _ _).mpr z)
theorem usK {u₀ u₁:I-> K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<= H) (i:I):(leading f i).natDegree<= H:=by
 let x:=BinaryIRSProfile.domain i
 let g:=evalXAt (f.F.coeff 0) x
 let b:=(f.F.coeff 0).coeff g.natDegree
 change g.leadingCoeff.natDegree<= H
 rw[<-coeff_natDegree,show g.coeff g.natDegree=Polynomial.eval (C x) b by
  unfold g at ⊢
  simp only[evalXAt,coeff_map,Polynomial.coe_evalRingHom]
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
private theorem map_fibre {E:Type*} [Field E] (g:BiPoly (Polynomial E)) (x z:E):
  (evalXAt g x).map (evalRingHom z)=(specializeZ g z).map (evalRingHom x):=by
 apply Polynomial.ext
 intro j
 simpa only [evalXAt,specializeZ,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
  Polynomial.coe_evalRingHom,eval_C] using
  (Polynomial.eval_map_apply (p:=g.coeff j) (evalRingHom z) (C x)).symm
private theorem slope_cap (F:ContactPoly (Polynomial K)) (z:K):
  (ubu F z).natDegree<= F.natDegree:=natDegree_map_le
private theorem root_shift {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q) (i:I)
  (exception:exceptional f i) (z:K) (P:K[X])
  (van:evalContact (ubu f.F z) P=0):
  (((ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 0)).map (evalRingHom z))).eval
   (P.eval (BinaryIRSProfile.domain i)-(linePow u₀ u₁ q i).eval z)=0:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let F:=ubu f.F z
 have deg:F.natDegree<=1:=(slope_cap f.F z).trans f.slope.le
 have h:=congrArg (Polynomial.eval x) ((uAnn.uAuP F deg P).symm.trans van)
 have coeff (j:ℕ):F.coeff j=specializeZ (f.F.coeff j) z:=by
  simp only[F,ubu,specializeZ,coeff_map,Polynomial.coe_mapRingHom]
 have ev (j:ℕ):((F.coeff j).eval P).eval x=
   ((evalXAt (f.F.coeff j) x).map (evalRingHom z)).eval (P.eval x):=by
  rw[map_fibre,<-coeff]
  exact (Polynomial.eval_map_apply (p:=F.coeff j) (evalRingHom x) P).symm
 rw[eval_add,eval_mul,eval_zero,ev 0,ev 1] at h
 have ex:evalXAt (f.F.coeff 1) x=0:=exception
 rw[ex,Polynomial.map_zero,eval_zero,zero_mul,add_zero] at h
 change ((taylor y (evalXAt (f.F.coeff 0) x)).map (evalRingHom z)).eval (P.eval x-y.eval z)=0
 simpa only [map_taylor,Polynomial.coe_evalRingHom,taylor_eval_sub] using h
theorem tail_data {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q) (i:I)
  (exception:exceptional f i):
  ∃ T:Polynomial K[X],T.natDegree<=5-(2*f.k i-1)/\T.leadingCoeff=leading f i /\
   ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 0)
    =X^(2*f.k i-1)*T:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let n:=2*f.k i-1
 have nz:g≠0:=uAi6 x y f.F f.irreducible f.slope exception
 have gd:g.natDegree<=5:=by
  change (taylor y (evalXAt (f.F.coeff 0) x)).natDegree<=5
  rw[natDegree_taylor]
  exact natDegree_map_le.trans (f.degree 0)
 have div:X^n∣g:=by
  rw[X_pow_dvd_iff]
  exact fun j small=> (lower f i j small).1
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
theorem u1F {u₀ u₁:I-> K} {q H:ℕ} (f:Model u₀ u₁ q) (i:I)
  (height:mixed q f.F<= H) (exception:exceptional f i) (T:Polynomial K[X])
  (tail:ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 0)
   =X^(2*f.k i-1)*T) (j:ℕ):(T.coeff j).natDegree<= H:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let n:=2*f.k i-1
 have eq:g=X^n*T:=tail
 have zero:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  have hz:evalXAt (f.F.coeff 1) x=0:=exception
  rw[hz,map_zero]
 have ep:(ucz.localized x y f.fc).coeff 0=g.map Polynomial.C:=by
  rw[u2N,<-f.eq,u2M x y f.F f.slope.le,zero,Polynomial.map_zero,zero_mul,add_zero]
 have support:=umH.uAeL (by decide:0< wY) x y
  (ubx.ugF u₀ u₁ q i) f.fc f.F f.eq height f.degree 0
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro a high
 by_contra hn
 have h3:ufW.c3 ((ucz.localized x y f.fc).coeff 0) 0 (j+n) a≠0:=by
  rw[ep,ufW.c3,coeff_map,coeff_C_zero,eq,coeff_X_pow_mul',
   if_pos (by omega:n<= j+n),Nat.add_sub_cancel]
  exact hn
 have sz:=support.seed 0 (j+n) a h3
 simp only[one_mul,zero_mul,zero_add] at sz
 omega
theorem uAjO {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q) (i:I)
  (exception:exceptional f i):
  ∃ T:Polynomial K[X],T.natDegree<=5-(2*f.k i-1)/\T.leadingCoeff=leading f i /\
   ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 0)=X^(2*f.k i-1)*T /\
   ∀ z:K,(leading f i).eval z≠0 ->
    (T.map (evalRingHom z))≠0 /\
    ∀ P:K[X],evalContact (ubu f.F z) P=0 ->
     P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i \/
     (T.map (evalRingHom z)).eval (P.eval (BinaryIRSProfile.domain i)-(u₀ i+z^q*u₁ i))=0:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 obtain ⟨T,td,tL,eq⟩:=tail_data f i exception
 refine ⟨T,td,tL,eq,?_⟩
 intro z zne
 have tz:T.map (evalRingHom z)≠0:=by
  intro e
  have h:=congrArg (fun p:K[X]=> p.coeff T.natDegree) e
  rw[coeff_map,coeff_natDegree,coeff_zero,Polynomial.coe_evalRingHom,tL] at h
  exact zne h
 refine ⟨tz,?_⟩
 intro P hp
 by_cases fit:P.eval x=y.eval z
 .exact Or.inl (by simpa only [y,udz] using fit)
 .right
  have root:=root_shift f i exception z P hp
  change (g.map (evalRingHom z)).eval (P.eval x-y.eval z)=0 at root
  rw[show g=X^(2*f.k i-1)*T from eq,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,eval_mul,eval_pow,eval_X] at root
  exact (by
   simpa only [y,udz] using
    (mul_eq_zero.mp root).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr fit)))
theorem ura {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q) (i:I)
  (three:f.k i=3) (z:K) (good:(leading f i).eval z≠0)
  (P:K[X]) (root:evalContact (ubu f.F z) P=0):
  P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
 obtain ⟨T,td,_,_,holds⟩:=uAjO f i (uqz f i three)
 obtain ⟨nz,alt⟩:=holds z good
 rcases alt P root with ok|bad
 .exact ok
 have d:(T.map (evalRingHom z)).natDegree=0:=Nat.eq_zero_of_le_zero
  (natDegree_map_le.trans (by simpa [three] using td))
 have identity:=eq_C_of_natDegree_eq_zero d
 rw[identity,eval_C] at bad
 exact False.elim (nz (by rw[identity,bad,Polynomial.C_0]))
theorem uBFo {u₀ u₁:I-> K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<= H) (sites:Finset I) (ex: ∀ i∈sites,exceptional f i)
  (labels:Finset K):
  (sites.biUnion fun i=> labels.filter fun z=> (leading f i).eval z=0).card<= sites.card*H:=by
 classical
 calc
  _ <= ∑ i∈sites,(labels.filter fun z=> (leading f i).eval z=0).card:=Finset.card_biUnion_le
  _ <= ∑ _i∈sites,H:=by
   apply Finset.sum_le_sum
   intro i hi
   have sub:(labels.filter fun z=> (leading f i).eval z=0)⊆(leading f i).roots.toFinset:=by
    intro z hz
    exact Multiset.mem_toFinset.mpr ((mem_roots (leading_ne f i (ex i hi))).mpr (Finset.mem_filter.mp hz).2)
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
theorem uA8M {A R:Type*} [CommSemiring A] [CommSemiring R]
  (Q:Polynomial A) (phi:A→+*R) (x:R) (tail:A) (s:ℕ)
  (root:x∣phi tail) (jet: ∀ l< s,tail^(s-l)∣Q.coeff l):
  x^s∣Q.eval₂ phi x:=by
 rw[Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self Q.natDegree)]
 apply Finset.dvd_sum
 intro l _
 by_cases low:l< s
 .have c:x^(s-l)∣phi (Q.coeff l):=by
   apply (pow_dvd_pow_of_dvd root _).trans
   simpa only [map_pow] using _root_.map_dvd phi (jet l low)
  have m:=mul_dvd_mul c (dvd_refl (x^l))
  rw[<-pow_add,show s-l+l=s by omega] at m
  exact m
 .exact dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.le_of_not_gt low)) _
private theorem uDhH {K:Type*} [Field K] (G:BiPoly (Polynomial K))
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
   simp only[triEval,specializeZ,Polynomial.map_monomial,Polynomial.coe_mapRingHom,
    Polynomial.eval_monomial,Polynomial.eval₂_monomial,Polynomial.coe_eval₂RingHom,RingHom.comp_apply]
   rw[<-C_mul_X_pow_eq_monomial]
   ac_rfl
theorem uBE8 {K:Type*} [Field K] (G:BiPoly (Polynomial K)) (x z:K)
  (y P:K[X]) (T:Polynomial K[X]) (s:ℕ)
  (root:(T.map (evalRingHom z)).eval (P.eval x-y.eval z)=0)
  (jet: ∀ l< s,T^(s-l)∣(Polynomial.Bivariate.swap (ucV.lineShift G x y)).coeff l):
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
  have mm:(((T.map (evalRingHom z)).map (Polynomial.C:K→+*K[X])).map (evalRingHom 0)) =
    (T.map (evalRingHom z)):=by
   have e:(evalRingHom (0:K)).comp (Polynomial.C:K→+*K[X])=RingHom.id K:=by ext a;simp
   rw[map_map,e,Polynomial.map_id]
  rw[mm,Polynomial.coe_evalRingHom] at ev
  rw[<-ev]
  simpa only [V,eval_sub,eval_comp,eval_add,eval_X,eval_C,zero_add] using root
 have h:=uA8M (Polynomial.Bivariate.swap (ucV.lineShift G x y)) phi X T s rt jet
 have hs:(X:K[X])^s∣triEval (ucV.lineShift G x y) z V:=
  (uDhH (ucV.lineShift G x y) z V) ▸ h
 have eq:=uAmL G (C x) y z
 rw[eval_C] at eq
 have comp_eq:=uAsB (specializeZ G z) P x (y.eval z)
 rw[<-eq] at comp_eq
 have comp:(triEval G z P).comp (X+C x)=triEval (ucV.lineShift G x y) z V:=comp_eq
 rw[<-comp] at hs
 let ψ:K[X]→+*K[X]:=compRingHom (X-C x)
 have d:=_root_.map_dvd ψ hs
 change (X^s).comp (X-C x)∣((triEval G z P).comp (X+C x)).comp (X-C x) at d
 simpa only [pow_comp,X_comp,comp_assoc,add_comp,C_comp,sub_add_cancel,comp_X] using d
private theorem sum_on {I:Type*} [Fintype I] [DecidableEq I] (S:Finset I) (a:ℕ):
  (∑ i:I,if i∈S then a else 0)=S.card*a:=by
 rw[<-Finset.sum_filter,show Finset.univ.filter (·∈S)=S by ext i;simp,Finset.sum_const]
 simp
theorem capture {K I:Type*} [Field K] [Fintype I] [DecidableEq I]
  (x:I↪K) (y:I-> K[X]) (G:BiPoly (Polynomial K)) (z:K) (P:K[X])
  (m s W:ℕ) (fit tailSites forcedSites:Finset I) (forced:forcedSites⊆fit)
  (tails:I-> Polynomial K[X])
  (agreement: ∀ i∈fit,P.eval (x i)=(y i).eval z)
  (ord: ∀ i,ucV.OrdGE G (x i) (y i)
   (m+(if i∈tailSites then s else 0)+(if i∈forcedSites then 3*s else 0)))
  (jets: ∀ i∈tailSites,∀ l< s,(tails i)^(s-l)∣
   (Polynomial.Bivariate.swap (ucV.lineShift G (x i) (y i))).coeff l)
  (miss: ∀ i∈tailSites,i∉fit ->
   ((tails i).map (evalRingHom z)).eval (P.eval (x i)-(y i).eval z)=0)
  (degree:(triEval G z P).natDegree<= W)
  (load:W< m*fit.card+s*(tailSites.card+3*forcedSites.card)):
  triEval G z P=0:=by
 classical
 by_contra ne
 let power (i:I):=(if i∈fit then m else 0)+(if i∈tailSites then s else 0)+
  (if i∈forcedSites then 3*s else 0)
 have div (i:I) (_:i∈(Finset.univ:Finset I)):(X-C (x i))^(power i)∣triEval G z P:=by
  by_cases h:i∈fit
  .have r:=ucV.uAF2 G (x i) z (y i) P _
    (ord i) (agreement i h) ne
   apply (le_rootMultiplicity_iff (p:=triEval G z P) ne).mp
   change power i<=(triEval G z P).rootMultiplicity (x i)
   rw[show power i=m+(if i∈tailSites then s else 0)+(if i∈forcedSites then 3*s else 0) by
    simp only[power,ite_eq_left h]]
   exact r
  have hf:i∉forcedSites:=fun f=> h (forced f)
  by_cases t:i∈tailSites
  .simpa only [power,ite_eq_right h,ite_eq_right hf,ite_eq_left t,zero_add,add_zero] using
    uBE8 G (x i) z (y i) P (tails i) s (miss i t h) (jets i t)
  .simp only[power,ite_eq_right h,ite_eq_right hf,ite_eq_right t,zero_add,pow_zero,one_dvd]
 have cap:=(ubY.utE Finset.univ x x.injective
  (triEval G z P) ne power div).trans degree
 have tall:(∑ i:I,power i)=m*fit.card+s*(tailSites.card+3*forcedSites.card):=by
  simp only[power,Finset.sum_add_distrib,sum_on]
  ring
 rw[tall] at cap
 exact (not_le_of_gt load) cap
end ProximityPrize.SubmissionBinaryLower.uAQS
end
section
namespace ProximityPrize.SubmissionBinaryLower.utQ
open Polynomial ubi ucq BCHKSSubstitutionVanish
open urL (Box InBox)
open scoped BigOperators
set_option maxHeartbeats 1000000
local notation (priority := high) "X" => Polynomial.X
abbrev Columns (w q W T d:ℕ):=
 Σ j:Fin (d+1),Box (W-w*j.val) (T-q*j.val)
theorem uAr7 (w q W T d:ℕ):
  Fintype.card (Columns w q W T d)=
   ∑ j∈Finset.range (d+1),(W-w*j+1)*(T-q*j+1):=by
 simp only[Columns,Fintype.card_sigma,Box,Fintype.card_prod,Fintype.card_fin]
 exact Fin.sum_univ_eq_sum_range (fun j=> (W-w*j+1)*(T-q*j+1)) (d+1)
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def poly {w q W T d:ℕ} (v:Columns w q W T d-> K):BiPoly (Polynomial K):=
 ∑ j:Fin (d+1),monomial j.val (urL.decode
  (D:=W-w*j.val) (H:=T-q*j.val) (fun i=> v ⟨j,i⟩))
private theorem poly_coeff {w q W T d:ℕ} (v:Columns w q W T d-> K) (j:Fin (d+1)):
  (poly v).coeff j.val=urL.decode (fun i=> v ⟨j,i⟩):=by
 classical
 unfold poly
 rw[Polynomial.finsetSum_coeff,Finset.sum_eq_single j]
 .simp
 .intro i _ ne
  have n:i.val≠j.val:=fun e=> ne (Fin.ext e)
  simp[coeff_monomial,Finsupp.single_apply,n]
 .exact fun h=> (h (Finset.mem_univ _)).elim
theorem uBB1 (w q W T d:ℕ):Function.Injective (poly (K:=K) (w:=w) (q:=q) (W:=W) (T:=T) (d:=d)):=by
 intro a b eq
 funext ⟨j,i⟩
 have e:=congrArg (fun p:BiPoly (Polynomial K)=> p.coeff j.val) eq
 rw[poly_coeff,poly_coeff] at e
 exact congrFun (urL.uAsu _ _ e) i
theorem uAWL {w q W T d:ℕ} (v:Columns w q W T d-> K):(poly v).natDegree<= d:=by
 unfold poly
 apply natDegree_sum_le_of_forall_le
 intro j _
 exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp j.isLt)
theorem uABb {w q W T d:ℕ} (v:Columns w q W T d-> K) (spatial:w*d<= W):
  (∀ y x,(((poly v).coeff y).coeff x).natDegree<= T) /\
   (∀ y x,((poly v).coeff y).coeff x≠0->x+w*y<= W):=by
 have small (y x:ℕ) (h:y<= d):
   ((poly v).coeff y).natDegree<= W-w*y/\(((poly v).coeff y).coeff x).natDegree<= T-q*y:=by
  let j:Fin (d+1):=⟨y,by omega⟩
  have cap:=urL.decode_box (D:=W-w*j.val) (H:=T-q*j.val) (fun i=> v ⟨j,i⟩)
  rw[<-poly_coeff v j] at cap
  exact ⟨cap.1,cap.2 x⟩
 have large (y:ℕ) (h:d< y):(poly v).coeff y=0:=
  coeff_eq_zero_of_natDegree_lt ((uAWL v).trans_lt h)
 constructor
 .intro y x
  rcases le_or_gt y d with h | h
  .exact (small y x h).2.trans (Nat.sub_le ..)
  .simp[large y h]
 .intro y x ne
  have h:y<= d:=by by_contra r;exact ne (by simp[large y (by omega)])
  have weight:w*y<= W:=(Nat.mul_le_mul_left w h).trans spatial
  have hd:=(le_natDegree_of_ne_zero ne).trans (small y x h).1
  omega
noncomputable def polyLinear (w q W T d:ℕ):
  (Columns w q W T d-> K)→ₗ[K]BiPoly (Polynomial K) where
 toFun:=poly
 map_add' a b:=by
  simp only[poly,urL.decode,Pi.add_apply,map_add,Finset.sum_add_distrib]
 map_smul' a b:=by
  simp only[poly,urL.decode,Pi.smul_apply,Finset.smul_sum,smul_monomial,RingHom.id_apply]
private theorem uDLa {D H:ℕ} (p:Polynomial K[X]) (b:InBox p D H) (x:K) (i:ℕ):
  ((p.comp (X+C (C x))).coeff i).natDegree<= H:=by
 change ((taylor (C x) p).coeff i).natDegree<= H
 rw[p.as_sum_range,map_sum,Polynomial.finsetSum_coeff]
 apply natDegree_sum_le_of_forall_le
 intro j _
 rw[taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]
 rw[<-map_pow]
 have r:(C (x^(j-i))*(j.choose i:K[X])).natDegree=0:=by
  rw[<-map_natCast (Polynomial.C:K→+*K[X]),<-C_mul,natDegree_C]
 exact natDegree_mul_le.trans (by rw[r,add_zero];exact b.2 j)
private theorem uDLb {w q W T d:ℕ} (v:Columns w q W T d-> K)
  (x:K) (y:K[X]) (hy:y.natDegree<= q) (seed:q*d<= T) (j:Fin (d+1)) (l i:ℕ):
  (((uiq x y) (monomial j.val (urL.decode
   (D:=W-w*j.val) (H:=T-q*j.val) (fun k=> v ⟨j,k⟩)))).coeff l |>.coeff i).natDegree<= T-q*l:=by
 let g:=urL.decode (D:=W-w*j.val) (H:=T-q*j.val) (fun k=> v ⟨j,k⟩)
 have h:InBox g (W-w*j.val) (T-q*j.val):=urL.decode_box _
 rw[<-C_mul_X_pow_eq_monomial,map_mul,map_pow,uA28,uAUi,coeff_C_mul,coeff_X_add_C_pow]
 have cchoose (a:ℕ):(a:Polynomial K[X])=C (C (a:K)):=by
  rw[map_natCast,map_natCast]
 rw[cchoose,<-map_pow,<-C_mul,coeff_mul_C]
 by_cases high:j.val< l
 .rw[Nat.choose_eq_zero_of_lt high]
  simp
 have le:=uDLa g h x i
 have ye:(y^(j.val-l)*(C (j.val.choose l:K))).natDegree<=(j.val-l)*q:=by
  apply natDegree_mul_le.trans
  rw[natDegree_C,add_zero]
  exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ hy)
 apply natDegree_mul_le.trans
 have jcap:q*j.val<= T:=(Nat.mul_le_mul_left q (Nat.lt_succ_iff.mp j.isLt)).trans seed
 have sub:=Nat.add_le_add le ye
 have eq:(T-q*j.val)+(j.val-l)*q=T-q*l:=by
  rw[mul_comm (j.val-l),Nat.mul_sub_left_distrib]
  have h:=Nat.mul_le_mul_left q (Nat.le_of_not_gt high)
  omega
 exact sub.trans eq.le
theorem uAlx {w q W T d:ℕ} (v:Columns w q W T d-> K)
  (x:K) (y:K[X]) (hy:y.natDegree<= q) (seed:q*d<= T) (l i:ℕ):
  ((((ucV.lineShift (poly v) x y).coeff l).coeff i)).natDegree<= T-q*l:=by
 rw[<-u0S,poly,map_sum,Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff]
 exact natDegree_sum_le_of_forall_le _ _ (fun j _=> uDLb v x y hy seed j l i)
end ProximityPrize.SubmissionBinaryLower.utQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwO
open Polynomial ubi utQ
open urL (InBox box_pow uAd9 uBEb)
open scoped BigOperators
set_option maxHeartbeats 1000000
local notation (priority := high) "X" => Polynomial.X
abbrev OrdRows {I:Type*} (r:I->ℕ) (q T:ℕ):=
 Σ i:I,Σ j:Fin (r i),Fin (r i-j.val) × Fin (T-q*j.val+1)
theorem uBAR {I:Type*} [Fintype I] (r:I->ℕ) (q T:ℕ):
  Fintype.card (OrdRows r q T)=∑ i,∑ j∈Finset.range (r i),(r i-j)*(T-q*j+1):=by
 simp only[OrdRows,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 apply Finset.sum_congr rfl
 intro i _
 exact Fin.sum_univ_eq_sum_range (fun j=> (r i-j)*(T-q*j+1)) (r i)
private theorem coeff_swap {R:Type*} [CommRing R] (P:Polynomial R[X]) (a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=> simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=> simp only[map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]
variable {K:Type*} [Field K] [CharP K 2]
private theorem uDLi {w q W T d:ℕ} (v:Columns w q W T d-> K)
  (x:K) (y:K[X]):(ucV.lineShift (poly v) x y).natDegree<= d:=by
 change (((taylor (C y) (poly v)).map (Polynomial.compRingHom (X+C (C x))))).natDegree<= d
 apply natDegree_map_le.trans
 rw[natDegree_taylor]
 exact uAWL v
theorem jet_box {w q W T d:ℕ} (v:Columns w q W T d-> K)
  (x:K) (y:K[X]) (hy:y.natDegree<= q) (hseed:q*d<= T) (l:ℕ):
  InBox ((Polynomial.Bivariate.swap (ucV.lineShift (poly v) x y)).coeff l) d T:=by
 constructor
 .apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw[coeff_swap,coeff_eq_zero_of_natDegree_lt ((uDLi v x y).trans_lt hj),coeff_zero]
 .intro j
  rw[coeff_swap]
  exact (uAlx v x y hy hseed j l).trans (Nat.sub_le _ _)
noncomputable def swappedShift (x:K) (y:K[X]):
  BiPoly (Polynomial K)→ₗ[K]BiPoly (Polynomial K):=
 ((Polynomial.Bivariate.swap (R:=Polynomial K)).toLinearMap.restrictScalars K).comp
  (u9i.uAF8 x y)
theorem uAjK {w q W T d r:ℕ} (v:Columns w q W T d-> K)
  (x:K) (y:K[X]) (hy:y.natDegree<= q) (seed:q*d<= T)
  (zero: ∀ (j:Fin r) (i:Fin (r-j.val)) (a:Fin (T-q*j.val+1)),
   (((ucV.lineShift (poly v) x y).coeff j.val).coeff i.val).coeff a.val=0):
  ucV.OrdGE (poly v) x y r:=by
 intro i j hj
 apply Polynomial.ext
 intro a
 rw[coeff_zero]
 by_cases large:T-q*j< a
 .exact coeff_eq_zero_of_natDegree_lt ((uAlx v x y hy seed j i).trans_lt large)
 .have jn:j< r:=by omega
  have in':i< r-j:=by omega
  have an:a< T-q*j+1:=by omega
  exact zero ⟨j,jn⟩ ⟨i,in'⟩ ⟨a,an⟩
theorem interpolate {I:Type*} [Fintype I] {w q W T d s H:ℕ}
  (x:I-> K) (y:I-> K[X]) (hy: ∀ i,(y i).natDegree<= q) (r:I->ℕ)
  (E:Finset I) (tail:I-> Polynomial K[X])
  (nonzero: ∀ i∈E,tail i≠0)
  (bounded: ∀ i∈E,InBox (tail i) 2 H)
  (span:w*d<= W) (seed:q*d<= T)
  (width:2*s<= d) (height:H*s<= T)
  (fee:Fintype.card (OrdRows r q T)+E.card*(∑ l:Fin s,(s-l.val))*(2*(T+1)+H*(d+1)) <
   Fintype.card (Columns w q W T d)):
  ∃ G:BiPoly (Polynomial K),G≠0/\G.natDegree<= d /\
   (∀ j i,((G.coeff j).coeff i).natDegree<= T) /\
   (∀ z (P:K[X]),P.natDegree<= w->(triEval G z P).natDegree<= W) /\
   ucT.Weighted.ubm G w<= W /\
   (∀ i,ucV.OrdGE G (x i) (y i) (r i)) /\
   ∀ i∈E,∀ l< s,(tail i)^(s-l)∣(Polynomial.Bivariate.swap (ucV.lineShift G (x i) (y i))).coeff l:=by
 classical
 let C₀:=Columns w q W T d
 let R₀:=OrdRows r q T
 let L:=E × Fin s
 let b (j:L):=s-j.2.val
 let dh (j:L):=2*b j
 let sh (j:L):=H*b j
 let D (j:L):=d-dh j
 let ZH (j:L):=T-sh j
 have bd (j:L):dh j<= d:=(Nat.mul_le_mul_left 2 (Nat.sub_le ..)).trans width
 have bs (j:L):sh j<= T:=(Nat.mul_le_mul_left H (Nat.sub_le ..)).trans height
 have completeD (j:L):D j+dh j=d:=Nat.sub_add_cancel (bd j)
 have completeH (j:L):ZH j+sh j=T:=Nat.sub_add_cancel (bs j)
 let shifted (i:I):(C₀-> K)→ₗ[K]BiPoly (Polynomial K):=
  (u9i.uAF8 (x i) (y i)).comp (polyLinear w q W T d)
 let O:(C₀-> K)→ₗ[K](R₀-> K):=
  {toFun:=fun v ⟨i,j,k,a⟩=> (((shifted i v).coeff j.val).coeff k.val).coeff a.val
   map_add':=fun u v=> by funext ⟨i,j,k,a⟩;simp[coeff_add]
   map_smul':=fun a v=> by funext ⟨i,j,k,l⟩;simp[Polynomial.coeff_smul] }
 let J (j:L):(C₀-> K)→ₗ[K]Polynomial K[X]:=
  ((Polynomial.lcoeff (Polynomial K[X]) j.2.val).restrictScalars K).comp
   ((swappedShift (x j.1) (y j.1)).comp (polyLinear w q W T d))
 let Q (j:L):=(tail j.1)^(b j)
 have qcap (j:L):InBox (Q j) (dh j) (sh j):=by
  simpa only [Q,dh,sh,Nat.mul_comm 2,Nat.mul_comm H] using box_pow (bounded j.1 j.1.property) (b j)
 have jq (j:L) (v:C₀-> K):InBox (J j v) (D j+dh j) (ZH j+sh j):=by
  rw[completeD,completeH]
  exact jet_box v (x j.1) (y j.1) (hy j.1) seed j.2.val
 have growth (j:L):
   (D j+dh j+1)*(ZH j+sh j+1)<=(D j+1)*(ZH j+1)+b j*(2*(T+1)+H*(d+1)):=by
  rw[completeD,completeH]
  calc
   _<=(D j+1)*(ZH j+1)+dh j*(T+1)+sh j*(d+1):=
    uBEb d T (dh j) (sh j) (bd j) (bs j)
   _=_:=by dsimp only[dh,sh];ring
 have all:=Finset.sum_le_sum (fun j (_:j∈Finset.univ)=> growth j)
 simp only[Finset.sum_add_distrib,<-Finset.sum_mul] at all
 have sites:(∑ j:L,b j)=E.card*(∑ l:Fin s,(s-l.val)):=by
  rw[Fintype.sum_prod_type]
  simp[L,b,nsmul_eq_mul]
 rw[sites] at all
 have sc:Fintype.card R₀+(∑ j:L,(D j+dh j+1)*(ZH j+sh j+1)) <
   Fintype.card C₀+(∑ j:L,(D j+1)*(ZH j+1)):=by
  have fee':Fintype.card R₀+E.card*(∑ l:Fin s,(s-l.val))*(2*(T+1)+H*(d+1))<
    Fintype.card C₀:=fee
  omega
 obtain ⟨v,vne,vord,vjets⟩:=uAd9 O J Q D ZH dh sh
  (fun j=> pow_ne_zero _ (nonzero _ j.1.property)) qcap jq sc
 have pzero:poly (0:C₀-> K)=0:=(polyLinear w q W T d).map_zero
 refine ⟨poly v,fun h=> vne (uBB1 w q W T d (h.trans pzero.symm)),uAWL v,
  (uABb v span).1, ?_, ?_, ?_, ?_⟩
 .intro z P hp
  exact BCHKSSubstitutionVanish.uAm3 (poly v) z P w W hp (uABb v span).2
 .unfold ucT.Weighted.ubm
  apply Finset.sup_le
  intro j hj
  have hne:(poly v).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have hd:=(uABb v span).2 j ((poly v).coeff j).natDegree
   (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hne)
  omega
 .intro i
  apply uAjK v _ _ (hy i) seed
  intro j k l
  exact congrFun vord ⟨i,j,k,l⟩
 .intro i hi l ls
  exact vjets (⟨i,hi⟩,⟨l,ls⟩)
