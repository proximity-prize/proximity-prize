import ProximityPrize.SubmissionBinaryLower.Degree74
import ProximityPrize.SubmissionBinaryLower.NoSmall74
import ProximityPrize.SubmissionBinaryLower.CubeLayer71
import ProximityPrize.SubmissionBinaryLower.GradedShearResultant6407
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.ucG.H74
open Polynomial ukp u3V ucw A67
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2] {l y:F[X]}
local notation "φ" => (iterateFrobenius F[X] 2 6)
local notation "ι" => (algebraMap F[X] (RatFunc F))
open uoI
private theorem BQi (i:ℕ) (p q:F[X]):
  residue 64 i (p*q^64)=residue 64 i p*q^64:=by
 ext n
 rw[AVl,coeff_mul,coeff_mul]
 split_ifs with h
 .apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem
  have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^64).coeff v=0
  .rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=uiL q 6 v z
  norm_num at hk
  rw[AVl,ite_eq_left (show u%64=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro ⟨u,v⟩ mem
 have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^64).coeff v=0
 .rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=uiL q 6 v z
 norm_num at hk
 rw[AVl,ite_eq_right (show u%64≠i by omega),zero_mul]
private theorem Cxq (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>
  obtain ⟨a,ea⟩:=hp
  obtain ⟨b,eb⟩:=hq
  exact ⟨a+b,by rw[BGy,ea,eb,show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c=>
  by_cases eq:n%64=i
  .have h:residue 64 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    .subst j;simp[AVl,eq]
    simp[AVl,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[6]) c
   have d:z^64=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 6
   refine ⟨C z*Polynomial.X^(n/64),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/64*64=n by omega]
  refine ⟨0,?_⟩
  rw[zero_pow (by decide:(64:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  .subst j;simp[AVl,eq]
  simp[AVl,coeff_monomial,k]
private theorem root (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64/\64*q.natDegree<=p.natDegree:=by
 obtain ⟨q,e⟩:=Cxq i p
 refine ⟨q,e,?_⟩
 by_cases zero:q=0
 .simp[zero]
 have bound:(residue 64 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp[AVl,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at bound
 omega
private theorem recover (p:F[X]):(∑i∈Finset.range 64,residue 64 i p)=p:=by
 ext k
 rw[finsetSum_coeff]
 simp only[AVl]
 rw[Finset.sum_ite_eq]
 exact if_pos (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
def assemble (n:ℕ) (a:ℕ->F[X]):F[X][X]:=∑j∈Finset.range (n+1),monomial j (a j)
theorem EqH (n:ℕ) (a:ℕ->F[X]) (j:ℕ):
 (assemble n a).coeff j=if j<=n then a j else 0:=by
 unfold assemble
 rw[finsetSum_coeff]
 simp only[coeff_monomial,Finsupp.single_apply,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_range,Nat.lt_succ_iff]
theorem Ids {n m:ℕ} {a:ℕ->F[X]} (h:∀j,j<=n->(a j).natDegree<=m):
 (assemble n a).natDegree<=n/\ AiB 0 (assemble n a)<=m:=by
 constructor
 .rw[natDegree_le_iff_coeff_eq_zero]
  intro j hj;rw[EqH,if_neg (by omega)]
 rw[urH]
 intro j i nz
 rw[EqH] at nz;split at nz
 .rename_i jt;simpa using (le_natDegree_of_ne_zero nz).trans (h j jt)
 simp at nz
def Slice (i:ℕ) (A P:F[X][X]):Prop:=
 ∀j:ℕ,residue 64 i (A.coeff j)=Polynomial.X^i*(P.coeff j)^64
theorem LYb {n m:ℕ} {A:F[X][X]} (i:ℕ)
 (da:A.natDegree<=n) (wa:AiB 0 A<=m):
 ∃P:F[X][X],P.natDegree<=n/\ AiB 0 P<=m/64/\ Slice i A P:=by
 choose a ha hd using (fun j=>root i (A.coeff j))
 have sm (j:ℕ) (_:j<=n):(a j).natDegree<=m/64:=by
  have h:=(hd j).trans (D2L wa j);omega
 obtain ⟨d,w⟩:=Ids sm
 refine ⟨_,d,w,?_⟩
 intro j;rw[EqH];split
 .exact ha j
 rename_i u
 rw[coeff_eq_zero_of_natDegree_lt (by omega),zero_pow (by decide),mul_zero]
 ext;simp[AVl]
theorem O3x {ι':Type*} (i:ℕ) (s:Finset ι') (f:ι'->F[X]):
 residue 64 i (∑j∈s,f j)=∑j∈s,residue 64 i (f j):=by
 ext k
 rw[AVl,finsetSum_coeff,finsetSum_coeff]
 split<;>rename_i h<;>simp [AVl,h]
theorem Oih {n m:ℕ} {A:F[X][X]} {l:F[X]} (da:A.natDegree<=n) (wa:AiB 0 A<=m)
 (ne:A.eval l≠0):
 ∃i:ℕ,∃P:F[X][X],P.natDegree<=n/\ AiB 0 P<=m/64/\ Slice i A P/\ eval₂ φ l P≠0:=by
 by_contra! KG
 have all (i:ℕ):∃P:F[X][X],P.natDegree<=n/\ Slice i A P/\ eval₂ φ l P=0:=by
  obtain ⟨P,hp,wp,sp⟩:=LYb i da wa
  exact ⟨P,hp,sp,KG i P hp wp sp⟩
 choose P hp hsp hz using all
 have K2:A=∑i∈Finset.range 64,C (Polynomial.X^i)*(P i).map φ:=by
  apply Polynomial.ext;intro j
  rw[finsetSum_coeff]
  have rv (i:ℕ):residue 64 i (A.coeff j)=Polynomial.X^i*((P i).coeff j)^64:=hsp i j
  simp only[coeff_C_mul,coeff_map,iterateFrobenius_def,show (2:ℕ)^6=64 by decide,<-rv,recover]
 apply ne
 rw[K2,eval_finsetSum]
 apply Finset.sum_eq_zero
 intro i _
 rw[eval_mul,eval_map,hz,mul_zero]
def DoV (A:F[X][X]) (n:ℕ) (p e:F[X]):F[X]:=
 ∑j∈Finset.range (n+1),A.coeff j*p^j*e^(n-j)
theorem Flo {A:F[X][X]} {n:ℕ} {p e:F[X]} (da:A.natDegree<=n) (en:e≠0):
 ι (DoV A n p e)=eval₂ ι (ι p/ι e) A*ι e^n:=by
 have en':ι e≠0:=fun z=>en ((IsFractionRing.injective F[X] (RatFunc F)) (z.trans (map_zero ι).symm))
 unfold DoV
 rw[map_sum,eval₂_eq_sum_range' ι (show A.natDegree<n+1 by omega),Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro j hj
 have jn:j<=n:=by simpa using Finset.mem_range.mp hj
 rw[map_mul,map_mul,map_pow,map_pow,div_pow,div_eq_mul_inv,pow_sub₀ _ en' jn];ring
theorem Mt3 {A P:F[X][X]} {i:ℕ} (s:Slice i A P) (n:ℕ) (p e:F[X]):
 residue 64 i (DoV A n (p^64) (e^64))=Polynomial.X^i*(DoV P n p e)^64:=by
 unfold DoV
 rw[O3x,show (64:ℕ)=2^6 by decide,sum_pow_char_pow,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw[show (2:ℕ)^6=64 by decide,pow_right_comm p 64,pow_right_comm e 64,BQi,BQi,s,mul_pow,mul_pow]
 ring
theorem OY1 {A B P Q:F[X][X]} {n i:ℕ} {p e h:F[X]} (en:e≠0)
 (da:A.natDegree<=n) (db:B.natDegree<=n) (dp:P.natDegree<=n) (dq:Q.natDegree<=n)
 (sp:Slice i A P) (sq:Slice i B Q)
 (eq:eval₂ ι (ι (p^64)/ι (e^64)) A*ι (h^64)=eval₂ ι (ι (p^64)/ι (e^64)) B):
 eval₂ ι (ι p/ι e) P*ι h=eval₂ ι (ι p/ι e) Q:=by
 have ee:DoV A n (p^64) (e^64)*h^64=DoV B n (p^64) (e^64):=by
  apply IsFractionRing.injective F[X] (RatFunc F)
  rw[map_mul,Flo da (pow_ne_zero _ en),Flo db (pow_ne_zero _ en),mul_right_comm,eq]
 have hp:=congrArg (residue 64 i) ee
 rw[BQi,Mt3 sp,Mt3 sq,mul_assoc,<-mul_pow] at hp
 have step:DoV P n p e*h=DoV Q n p e:=by
  apply sub_eq_zero.mp;apply eq_zero_of_pow_eq_zero (n:=2^6)
  rw[sub_pow_char_pow,show (2:ℕ)^6=64 by decide,sub_eq_zero]
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hp
 have en':ι e≠0:=fun z=>en ((IsFractionRing.injective F[X] (RatFunc F)) (z.trans (map_zero ι).symm))
 apply mul_right_cancel₀ (pow_ne_zero n en')
 rw[mul_right_comm,<-Flo dp en,<-Flo dq en,<-map_mul,step]
theorem Gff {A B:F[X][X]} {m n:ℕ} (wa:AiB 0 A<=m) (wb:AiB 0 B<=n):
 AiB 0 (A*B)<=m+n:=by
 by_cases a:A=0
 .simp [a,AiB]
 by_cases b:B=0
 .simp [b,AiB]
 rw[GA3 0 a b];exact Nat.add_le_add wa wb
theorem M87 {A:F[X][X]} {m:ℕ} (wa:AiB 0 A<=m/64):
 AiB 0 (A.map φ)<=m:=by
 rw[urH];intro j i nz
 rw[coeff_map,iterateFrobenius_def,show (2:ℕ)^6=64 by decide] at nz
 have u:=le_natDegree_of_ne_zero nz;rw[natDegree_pow] at u
 have:=D2L wa j;omega
theorem LR5 (A:F[X][X]) (p e:F[X]):
 eval₂ ι (ι (p^64)/ι (e^64)) (A.map φ)=(eval₂ ι (ι p/ι e) A)^64:=by
 rw[eval₂_eq_sum_range' ι (show (A.map φ).natDegree<A.natDegree+1 by have:=(natDegree_map_le (p:=A) (f:=φ));omega),
    eval₂_eq_sum_range,show (64:ℕ)=2^6 by decide,sum_pow_char_pow]
 apply Finset.sum_congr rfl
 intro j _
 rw[coeff_map,iterateFrobenius_def,map_pow,map_pow,map_pow,<-div_pow,mul_pow,pow_right_comm]
theorem SVz {A B P Q:F[X][X]} {p e h:F[X]} {m:ℕ}
 (en:e≠0) (cp:IsCoprime e p) (ZU:2*m<64*max p.natDegree e.natDegree)
 (wa:AiB 0 A<=m) (wb:AiB 0 B<=m)
 (wp:AiB 0 P<=m/64) (wq:AiB 0 Q<=m/64)
 (eq:eval₂ ι (ι (p^64)/ι (e^64)) A*ι (h^64)=eval₂ ι (ι (p^64)/ι (e^64)) B)
 (rel:eval₂ ι (ι p/ι e) P*ι h=eval₂ ι (ι p/ι e) Q):
 A.eval l*eval₂ φ l Q=B.eval l*eval₂ φ l P:=by
 have f:A*Q.map φ-B*P.map φ=0:=by
  by_contra ne
  have d:=S8K (Gff wa (M87 wq)) (Gff wb (M87 wp))
  have ee:IsCoprime (e^64) (p^64):=cp.pow
  apply AMp (pow_ne_zero _ en) ee (d.trans_lt (by rw[natDegree_pow,natDegree_pow];omega)) ne
  rw[eval₂_sub,eval₂_mul,eval₂_mul,LR5,LR5,<-rel,mul_pow,<-eq,map_pow ι h]
  ring
 have u:=congrArg (eval l) (sub_eq_zero.mp f)
 rwa[eval_mul,eval_mul,eval_map,eval_map] at u
set_option maxHeartbeats 500000
theorem PfS {d:ℕ} {ι':Type*} (s:Finset ι') (b:ι'->F[X][X])
  (hb:∀j∈s,AiB 0 (b j)<=d):AiB 0 (∑j∈s,b j)<=d:=by
  rw[urH]
  intro j i nz
  rw[finsetSum_coeff,finsetSum_coeff] at nz
  obtain ⟨v,hv,w⟩:=Finset.exists_ne_zero_of_sum_ne_zero nz
  exact (urH 0 d (b v)).mp (hb v hv) j i w
theorem LTA {A:F[X][X]} {n k:ℕ} (dl:l.natDegree=32)
 (da:A.natDegree<=n) (ha:AiB 0 A<=k):
 AiB 0 (taylor l A)<=k+32*n:=by
 have lx:AiB 0 (Polynomial.X+C l)<=32:=
  M84 (by unfold AiB;simp) (by rw[IDf,dl])
 have pw (j:ℕ):AiB 0 ((Polynomial.X+C l)^j)<=32*j:=by
  induction j with
  | zero=>rw[pow_zero,<-map_one (C:F[X]→+*F[X][X]),IDf,natDegree_one]
  | succ j ih=>rw[pow_succ];exact (Gff ih lx).trans (by omega)
 have de:A=∑j∈Finset.range (n+1),C (A.coeff j)*Polynomial.X^j:=by
  exact A.as_sum_range_C_mul_X_pow' (by omega)
 rw[de,map_sum]
 simp only[taylor_mul,taylor_C,taylor_X_pow]
 refine PfS _ _ ?_
 intro j hj
 have le:=Finset.mem_range.mp hj
 exact (Gff (show AiB 0 (C (A.coeff j))<=k by rw[IDf];exact D2L ha j)
  (pw j)).trans (by omega)
def Step (η:BF64→+*F) (p e:F[X]) (n:ℕ):Prop:=
 ∀ {A B:F[X][X]},A.natDegree<=n->B.natDegree<=n->eval₂ ι (ι p/ι e) A≠0->
 eval₂ φ (linear η ueg) A≠0->
 eval₂ ι (ι p/ι e) A*ι (linear η BHh)=eval₂ ι (ι p/ι e) B->
 p*eval₂ φ (linear η ueg) A=e*(linear η A5z*eval₂ φ (linear η ueg) A+eval₂ φ (linear η ueg) B)->False
theorem OkB (η:BF64→+*F) {A B:F[X][X]} {n m:ℕ} {e p:F[X]}
 (step:Step η p e n) (en:e≠0) (cp:IsCoprime e p)
 (ZU:2*m<64*max p.natDegree e.natDegree)
 (da:A.natDegree<=n) (db:B.natDegree<=n) (wa:AiB 0 A<=m) (wb:AiB 0 B<=m)
 (av:A.eval (linear η ueg)≠0)
 (eq:eval₂ ι (ι (p^64)/ι (e^64)) A*ι ((linear η BHh)^64)=eval₂ ι (ι (p^64)/ι (e^64)) B)
 (mix:p*A.eval (linear η ueg)=e*(linear η A5z*A.eval (linear η ueg)+B.eval (linear η ueg))):False:=by
 obtain ⟨i,P,dp,wp,sp,pl⟩:=Oih da wa av
 obtain ⟨Q,dq,wq,sq⟩:=LYb i db wb
 have rel:=OY1 en da db dp dq sp sq eq
 have ps:P≠0:=by intro z;rw[z,eval₂_zero] at pl;exact pl rfl
 have pq:=SVz (l:=linear η ueg) en cp ZU wa wb wp wq eq rel
 apply step dp dq (AMp en cp (wp.trans_lt (by omega)) ps) pl rel
 apply mul_left_cancel₀ av
 linear_combination (eval₂ φ (linear η ueg) P)*mix-e*pq
theorem S25 (η:BF64→+*F) {A B:F[X][X]} {n k:ℕ} {e p:F[X]}
 (step:Step η p e n) (en:e≠0) (cp:IsCoprime e p)
 (ZU:2*(k+32*(n+1))<64*max p.natDegree e.natDegree)
 (da:A.natDegree<=n) (db:B.natDegree<=n) (wa:AiB 0 A<=k) (wb:AiB 0 B<=k)
 (av:A.coeff 0≠0)
 (eq:ι (linear η ujv)*eval₂ ι (ι (linear η ueg*e^64+p^64)/ι (e^64)) A+
    eval₂ ι (ι (linear η ueg*e^64+p^64)/ι (e^64)) B=0)
 (mix:p*A.coeff 0=e*B.coeff 0):False:=by
 let l:=linear η ueg
 let y:=linear η A5z
 let P:=taylor l A
 let Q:=taylor l B+C y*P
 have ap:P.eval l=A.coeff 0:=by
  unfold P;rw[taylor_eval,CharTwo.add_self_eq_zero,<-coeff_zero_eq_eval_zero]
 have bp:(taylor l B).eval l=B.coeff 0:=by rw[taylor_eval,CharTwo.add_self_eq_zero,<-coeff_zero_eq_eval_zero]
 have dp:P.natDegree<=n:=by unfold P;rw[natDegree_taylor];exact da
 have dq:Q.natDegree<=n:=by
  apply (natDegree_add_le _ _).trans
  exact max_le (by rw[natDegree_taylor];exact db) (natDegree_mul_le.trans (by rw[natDegree_C];omega))
 have dl:l.natDegree=32:=(unt η).dl
 have dy:y.natDegree=32:=(unt η).dy
 have wp:=LTA dl da wa
 have wq:AiB 0 Q<=k+32*(n+1):=M84 ((LTA dl db wb).trans (by omega))
    ((Gff (show AiB 0 (C y)<=32 by rw[IDf,dy]) wp).trans (by omega))
 apply OkB η step en cp ZU dp dq (wp.trans (by omega)) wq (by change P.eval l≠0;rwa[ap])
 .have ev:ι (l*e^64+p^64)/ι (e^64)=ι (p^64)/ι (e^64)+ι l:=by
   have vn:ι (e^64)≠0:=fun z=>pow_ne_zero 64 en ((IsFractionRing.injective F[X] (RatFunc F)) (z.trans (map_zero ι).symm))
   rw[map_add,map_mul,add_div,mul_div_cancel_right₀ _ vn,add_comm]
  unfold Q P
  simp only[taylor_apply,eval₂_comp,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,<-ev]
  rw[Da6,map_add] at eq
  apply eq_of_sub_eq_zero
  rw[CharTwo.sub_eq_add]
  unfold l y
  linear_combination eq
 change p*P.eval l=e*(y*P.eval l+Q.eval l)
 unfold Q
 rw[eval_add,eval_mul,eval_C,ap,bp,add_comm _ (y*A.coeff 0),<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 exact mix
set_option maxHeartbeats 900000
def D81 (n:ℕ) (w:ℕ->Bool->F[X]) (h u v:F[X]):F[X]:=
 ∑j∈Finset.range (n+1),(w j true+h*w j false)*u^j*v^(n-j)
theorem O3t (n:ℕ) (w:ℕ->Bool->F[X]) (h u v:F[X]):
 D81 n w h u v=h*DoV (assemble n (fun j=>w j false)) n u v+DoV (assemble n (fun j=>w j true)) n u v:=by
 unfold D81 DoV
 rw[Finset.mul_sum,<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro j hj
 have le:=Finset.mem_range.mp hj
 rw[EqH,EqH,if_pos (by omega),if_pos (by omega)]
 ring
theorem Si7 (η:BF64→+*F) {w:ℕ->Bool->F[X]} {n m k:ℕ} {e p:F[X]}
 (step:Step η p e n) (en:e≠0) (cp:IsCoprime e p)
 (ZU:2*(k+32*(n+1))<64*max p.natDegree e.natDegree)
 (mn:m<=n) (dw:∀j,j<=m->∀i,(w j i).natDegree<=k)
 (av:w 0 false≠0)
 (eq:D81 m w (linear η ujv) (linear η ueg*e^64+p^64) (e^64)=0)
 (mix:p*w 0 false=e*w 0 true):False:=by
 obtain ⟨da,wa⟩:=Ids (fun j hj=>dw j hj false)
 obtain ⟨db,wb⟩:=Ids (fun j hj=>dw j hj true)
 apply S25 η step en cp ZU (da.trans mn) (db.trans mn) wa wb
 .rw[EqH,if_pos (Nat.zero_le _)];exact av
 .rw[O3t] at eq
  have en':ι (e^64)≠0:=fun z=>pow_ne_zero 64 en ((IsFractionRing.injective F[X] (RatFunc F)) (z.trans (map_zero ι).symm))
  apply mul_right_cancel₀ (pow_ne_zero m en')
  rw[zero_mul,add_mul,mul_assoc,<-Flo da (pow_ne_zero _ en),<-Flo db (pow_ne_zero _ en),<-map_mul,<-map_add,eq,map_zero]
 rw[EqH,EqH,if_pos (Nat.zero_le _),if_pos (Nat.zero_le _)]
 exact mix
set_option maxHeartbeats 1800000
end
end ProximityPrize.SubmissionBinaryLower.ucG.H74
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K} {p:K[X]}
open ucw H74
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK ujv
local notation "loK" => linear ηK ueg
local notation "ψ" => (Polynomial.mapRingHom jK)
local notation "μ" => (RingHom.comp jK ηK)
private theorem K5 (f:Frame S 64 32768 hiK loK p)
 {n k m:ℕ} (step:Step μ (ψ p) (ψ S.e) n)
 (ZU:2*(k+32*(n+1))<64*max p.natDegree S.e.natDegree)
 (mn:m<=n) (w:ℕ->Bool->K[X]) (dw:∀j,j<=m->∀i,(w j i).natDegree<=k)
 (av:w 0 false≠0)
 (eq:D81 m w hiK S.U (S.e^S.ℓ)=0)
 (mix:p*w 0 false=S.e*w 0 true):False:=by
 have nn {a:K[X]} (n:a≠0):ψ a≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr n
 have hd (a:K[X]):(ψ a).natDegree=a.natDegree:=natDegree_map jK
 have hl (hs:List BF64):ψ (linear ηK hs)=linear μ hs:=by
  unfold linear
  rw[Dzp]
  have cm:(ψ).comp (C.comp ηK)=C.comp μ:=by ext t;simp
  rw[cm];simp
 have cp:IsCoprime S.e p:=by
  have a:=f.AsZ.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact (IsCoprime.pow_iff (by decide:0<(64:ℕ)) (by decide:0<(64:ℕ))).mp a
 apply Si7 μ (w:=fun j i=>ψ (w j i)) step (nn f.en) (cp.map ψ)
  (by rwa[hd,hd]) mn (fun j hj i=>by rw[hd];exact dw j hj i) (nn av)
 .rw[f.eu,f.len] at eq
  simpa only[D81,map_sum,map_add,map_mul,map_pow,map_zero,hl] using congrArg ψ eq
 simpa only [map_mul] using congrArg ψ mix
private theorem K4 (f:Frame S 64 32768 hiK loK p)
 {n k c B:ℕ} (step:Step μ (ψ p) (ψ S.e) n)
 (ZU:2*(k+32*(n+1))<64*max p.natDegree S.e.natDegree)
 (cc:max S.e.natDegree p.natDegree<=c)
 (AQr:c+k<=B) (no:¬Witness S B)
 (m:ℕ) (mn:m<=n) (w:ℕ->Bool->K[X]) (dw:∀j,j<=m->∀i,(w j i).natDegree<=k)
 (eq:D81 m w hiK S.U (S.e^S.ℓ)=0):∀j,j<=m->∀i,w j i=0:=by
 induction m using Nat.strong_induction_on generalizing w with
 | ind m ih=>
  let v:=S.e^S.ℓ
  let w':ℕ->Bool->K[X]:=fun j i=>w (j+1) i
  let tail:=∑j∈Finset.range m,(w' j true+hiK*w' j false)*S.U^j*v^(m-1-j)
  have split:(w 0 true+hiK*w 0 false)*v^m+S.U*tail=0:=by
   unfold D81 at eq
   rw[Finset.sum_range_succ'] at eq
   simp only[pow_zero,mul_one,tsub_zero] at eq
   rw[<-eq,add_comm]
   apply congrArg (·+_)
   unfold tail
   rw[Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro j hj
   unfold w' v
   rw[pow_succ,show m-1-j=m-(j+1) by omega]
   ring
  have div:S.U∣w 0 true+hiK*w 0 false:=by
   apply (f.AsZ.pow_right (n:=m)).dvd_of_dvd_mul_right
   refine ⟨-tail,?_⟩
   change _*v^m=_
   linear_combination split
  have mix:p*w 0 false=S.e*w 0 true:=by
   let a:=w 0 true
   let b:=w 0 false
   have da:=dw 0 (Nat.zero_le _) true
   have db:=dw 0 (Nat.zero_le _) false
   change a.natDegree<=k at da
   change b.natDegree<=k at db
   change S.U∣a+hiK*b at div
   have eq:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
   have short:S.e*a-p*b=0:=by
    by_contra ne
    apply no
    apply f.witness
    refine ⟨1,by decide,_,ne,?_,?_⟩
    .rw[Nat.mul_one]
     exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
       (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans cc) da).trans AQr))
       (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans cc) db).trans AQr))))
    intro R _ _ σ x y nil hJ hU _
    rw[pow_one] at nil
    rw[nil,add_zero,eq]
    obtain ⟨z,hz⟩:=div
    rw[hz]
    change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
    rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,hJ,hU,zero_mul,zero_mul,mul_zero,sub_zero]
   exact (sub_eq_zero.mp short).symm
  have z:w 0 false=0:=by
   by_contra av
   exact K5 f step ZU mn w dw av eq mix
  have z':w 0 true=0:=by
   rw[z,mul_zero] at mix;exact (mul_eq_zero.mp mix.symm).resolve_left f.en
  have ADd:tail=0:=by
   rw[z,z',mul_zero,zero_add,zero_mul,zero_add] at split
   exact (mul_eq_zero.mp split).resolve_left f.un
  intro j hj i
  cases j with
  | zero=>cases i;exact z;exact z'
  | succ j=>
   have r:D81 (m-1) w' hiK S.U (S.e^S.ℓ)=0:=by
    unfold D81;rw[show m-1+1=m by omega];exact ADd
   exact ih (m-1) (by omega) (by omega) w' (fun j hj i=>dw (j+1) (by omega) i) r j (by omega) i
theorem Frame.uAUa (f:Frame S 64 32768 hiK loK p)
 (k n c r B:ℕ) (step:Step μ (ψ p) (ψ S.e) n)
 (ZU:2*(k+32*(n+1))<64*max p.natDegree S.e.natDegree)
 (cc:max S.e.natDegree p.natDegree<=c)
 (AQr:c+k<=B) (pos:0<r) (low:r<=64)
 (high:32768+k+n*S.U.natDegree<(B+1)*r)
 (count:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have hd:(hiK).natDegree=32768:=udv ηK ujv 15 (by decide) (by decide+kernel)
 by_contra no
 have e0:ABj S 1 0 c (1:K[X]):=by
  refine ⟨AFa S.e,(AiC S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,A5b,pow_one,pow_zero,mul_one,one_mul]
 have e1:ABj S 1 0 c hiK:=by
  refine ⟨AFa S.e*C hiK-AFa p,?_,?_⟩
  .apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (AiC p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (AiC S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,A5b,BYq]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool × Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1*Polynomial.X^i.2.val
 let R (z:Fin (n+1) × I):=H z.2*S.U^z.1.val*v^(n-z.1.val)
 have pk (z:Fin (n+1) × I):ABj S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:ABj S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact e0;exact e1
  have p1:ABj S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pu.pow z.1.val)).mul (pv.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree<=32768+k+n*S.U.natDegree:=by
  have d0:(pick (1:K[X]) hiK z.2.1).natDegree<=32768:=by unfold pick;split;simp;exact hd.le
  have d1:(H z.2).natDegree<=32768+k:=natDegree_mul_le.trans
    (Nat.add_le_add d0 (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (v^(n-z.1.val)).natDegree=(n-z.1.val)*v.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add d1 ((Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ dv)).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have inj (u:Fin (n+1) × I->K) (ne:u≠0):(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1)) (i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have eq (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool × Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_+·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have u0:(∑j:Fin (n+1),W j*S.U^j.val*v^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[eq] at u0
  let a (j:ℕ) (i:Bool):=if h:j<n+1 then w ⟨j,h⟩ i else 0
  have ta (j:Fin (n+1)) (i:Bool):a j.val i=w j i:=dif_pos j.isLt
  have ea:D81 n a hiK S.U v=0:=by
   unfold D81
   rw[<-Fin.sum_univ_eq_sum_range]
   simpa only[ta] using u0
  have z:=K4 f step ZU cc AQr no n le_rfl a
   (by intro j hj i;unfold a;rw[dif_pos (by omega)];exact BYu _) ea
  apply ne
  funext ⟨j,i,t⟩
  have q:=z j.val (by omega) i
  rw[ta] at q
  exact row_zero _ q t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using count
 obtain ⟨g,gn,dg,hg⟩:=BhN S R 1 (n*S.ℓ) (c+k) r _ pk top inj (by rwa[f.len]) nc
 exact no (f.witness ⟨r,pos,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.ucG
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] LY
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
open H74
local notation "ψ" => (Polynomial.mapRingHom (algebraMap K L))
local notation "μ" => (RingHom.comp (algebraMap K L) emb)
def up8 (n y:ℕ):ℕ:=(32768+(2*n+1)*(y/64)+n*y)/(2*n+1)
def ByI (y:ℕ):ℕ:=
 if y<4700 then y else if y<5200 then up8 7 y else if y<6500 then up8 6 y else
 if y<8300 then up8 5 y else if y<10900 then up8 4 y else up8 3 y
def A0N (y:ℕ):ℕ:=
 if y<4500 then y else (32768+19*(y/64)+33*y)/64
theorem LYs (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.WT B=J^(2^4)) (ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (ON:Finset L):
  let U:=ACN (C A.eta) B.num B.den
  17248<=(U.natDegree:ℤ) \/AM7 (A.WT B) U ON<=(A0N U.natDegree:ℤ):=by
 intro U
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 4 J e jn en gd ed num ON ueg ujv 32768
  (by decide) (udv emb ueg 5 (by decide) (by decide+kernel)) GBL
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->AM7 (A.WT B) U ON<=(M:ℤ) at bound
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top
 by_cases hi:17248<=S.U.natDegree
 .left;omega
 right
 let c:=S.U.natDegree/64
 have eq:c=max a.natDegree S.e.natDegree:=by unfold c;omega
 have cc:max S.e.natDegree a.natDegree<=c:=by omega
 have cp:IsCoprime S.e a:=by
  have d:=f.AsZ.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at d
  exact (IsCoprime.pow_iff (by decide:0<(64:ℕ)) (by decide:0<(64:ℕ))).mp d
 have st (n:ℕ) (rg:Range c n):Step μ (ψ a) (ψ S.e) n:=by
  have hd (a:K[X]):(ψ a).natDegree=a.natDegree:=natDegree_map _
  have rn:Range (max (ψ a).natDegree (ψ S.e).natDegree) n:=by rwa[hd,hd,<-eq]
  intro P Q dp dq av al low high
  exact cancelled μ (A74.STU μ) rn dp dq ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr f.en) (cp.map ψ) av al low high
 rw[<-dy]
 apply bound
 unfold A0N
 split
 .exact f.witness (f.direct _ le_rfl)
 have hd:(linear emb ujv).natDegree=32768:=udv emb ujv 15 (by decide) (by decide+kernel)
 have boot {M:ℕ} (init:Witness S M) (vK:M+2*c<S.U.natDegree):
    Witness S ((32768+19*c+33*S.U.natDegree)/64):=by
  let B:=(32768+2*c+47*S.U.natDegree)/64
  have mid:=f.ujm sep hd init c (2*c) 47 64 B cc vK
    (by unfold B c;omega) (by decide) (by decide) (by unfold B;omega) (by omega)
  let B2:=(32768+8*c+35*S.U.natDegree)/64
  have K3:=f.ujm sep hd mid c (8*c) 35 64 B2 cc
   (by unfold B c;omega) (by unfold B2 c;omega) (by decide) (by decide) (by unfold B2;omega) (by omega)
  exact f.ujm sep hd K3 c (19*c) 33 64 _ cc
   (by unfold B2 c;omega) (by unfold c;omega) (by decide) (by decide) (by omega) (by omega)
 by_cases h7:S.U.natDegree<5200
 .apply boot (M:=(32768+15*c+7*S.U.natDegree)/15) _ (by unfold c;omega)
  apply f.uAUa (15*c) 7 c 15 _ (st 7 (by unfold Range c;omega)) _ cc _ (by decide) (by decide)
  all_goals unfold c
  all_goals omega
 by_cases h6:S.U.natDegree<6500
 .apply boot (M:=(32768+13*c+6*S.U.natDegree)/13) _ (by unfold c;omega)
  apply f.uAUa (13*c) 6 c 13 _ (st 6 (by unfold Range c;omega)) _ cc _ (by decide) (by decide)
  all_goals unfold c
  all_goals omega
 by_cases h5:S.U.natDegree<8300
 .apply boot (M:=(32768+11*c+5*S.U.natDegree)/11) _ (by unfold c;omega)
  apply f.uAUa (11*c) 5 c 11 _ (st 5 (by unfold Range c;omega)) _ cc _ (by decide) (by decide)
  all_goals unfold c
  all_goals omega
 by_cases h4:S.U.natDegree<10900
 .apply boot (M:=(32768+9*c+4*S.U.natDegree)/9) _ (by unfold c;omega)
  apply f.uAUa (9*c) 4 c 9 _ (st 4 (by unfold Range c;omega)) _ cc _ (by decide) (by decide)
  all_goals unfold c
  all_goals omega
 by_cases h3:S.U.natDegree<15232
 .apply boot (M:=(32768+7*c+3*S.U.natDegree)/7) _ (by unfold c;omega)
  apply f.uAsn (by omega) (by omega) (7*c) 3 c 7 _ (by unfold c;omega) rfl (by unfold c;omega) cc _ (by decide) (by decide)
  all_goals unfold c
  all_goals omega
 by_cases h2:S.U.natDegree<15776
 .apply boot (M:=(32768+5*c+2*S.U.natDegree)/5) _ (by unfold c;omega)
  apply f.u0e hd c (5*c) 2 5 _ cc _ _ (by decide) (by decide)
  all_goals unfold c
  all_goals omega
 apply boot (M:=(32768+5*c+2*S.U.natDegree)/5) _ (by unfold c;omega)
 apply f.HCp (by omega) (by omega) (5*c) 2 c 5 _ (by unfold c;omega) rfl (by unfold c;omega) cc
   _ (by decide) (by decide)
 all_goals unfold c
 all_goals omega
theorem Brn (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.WT B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (ON:Finset L) (hj:((2^j:ℕ):ℤ)=16):
  let U:=ACN (C A.eta) B.num B.den
  17248<=(U.natDegree:ℤ) \/(U.natDegree:ℤ)<=4500 \/
    512*AM7 (A.WT B) U ON<=262144+281*(U.natDegree:ℤ):=by
 intro U
 have x:(2:ℕ)^j=2^4:=by exact_mod_cast hj
 have eq:=Nat.pow_right_injective (by decide:2>(1:ℕ)) x
 subst j
 rcases LYs A B J e jn en gd ed num ON with hi|KX
 .exact .inl hi
 right
 unfold U
 unfold A0N at KX
 split at KX<;>omega
theorem ImM (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.WT B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (ON:Finset L) (hj:((2^j:ℕ):ℤ)=16):
  let U:=ACN (C A.eta) B.num B.den
  17248<=(U.natDegree:ℤ) \/(U.natDegree:ℤ)<4500 \/
    4096*AM7 (A.WT B) U ON<=2097152+2131*(U.natDegree:ℤ):=by
 intro U
 have x:(2:ℕ)^j=2^4:=by exact_mod_cast hj
 have eq:=Nat.pow_right_injective (by decide:2>(1:ℕ)) x
 subst j
 rcases LYs A B J e jn en gd ed num ON with hi|KX
 .exact .inl hi
 right
 unfold U
 unfold A0N at KX
 split at KX<;>omega
end ProximityPrize.SubmissionBinaryLower.ucG
end
