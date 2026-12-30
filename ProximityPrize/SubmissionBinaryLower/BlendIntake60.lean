import ProximityPrize.SubmissionBinaryLower.BlendFinite60
import ProximityPrize.SubmissionBinaryLower.BlendZenith60
set_option Elab.async false
set_option linter.all false
section UnitBlendBill60
section EarlierProof
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucD.Jet49 ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type} [Fintype I]
variable (P Q:I-> L[X])(M:I->ℕ)
lemma uBiV (q:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)(j:ℕ)(e:∀i,j<=M i)(l:∀i k,X^j∣P i*Q k-Q i*P k):
 Cover (kernel P Q M) (fun _=>(11:ℝ)*j) (121*j):=by
 intro c
 let b:=j+∑i,M i
 have o (i:I):M i<=b:=le_add_of_nonneg_of_le (Nat.zero_le _)
  (Finset.single_le_sum (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 have p (i:I):c i*(∑j,kernel P Q M i j*c j) =
    ∑n∈Finset.range b,c i*row (tie P Q M n) c i:=by
  rw[<-Finset.mul_sum]
  apply congrArg (c i*·)
  have h (j:I):kernel P Q M i j*c j =
    ∑n∈Finset.range b,if tie P Q M n i j then c j else 0:=by
   rw[decompose P Q M i j b (o i),Finset.sum_mul]
   simp only[ite_mul,one_mul,zero_mul]
  rw[Finset.sum_congr rfl fun j _=>h j,Finset.sum_comm]
  rfl
 rw[Finset.sum_congr rfl fun i _=>p i,Finset.sum_comm]
 have a:(j:ℝ)*(∑i,c i)^2<=∑n∈Finset.range b,fee (tie P Q M n) c Finset.univ:=by
  have g (n:ℕ) (nn:n∈Finset.range j):
     fee (tie P Q M n) c Finset.univ=(∑i,c i)^2:=by
   have h:∀i k,tie P Q M n i k:=by
    intro i k
    have u:=Finset.mem_range.mp nn
    exact ⟨lt_of_lt_of_le u (e i),lt_of_lt_of_le u (e k),
      (pow_dvd_pow X u).trans (l i k)⟩
   simp only[fee,row,h,ite_true,<-Finset.sum_mul,sq]
  have m:Finset.range j⊆Finset.range b:=Finset.range_mono (by unfold b;omega)
  have d:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun n=>fee (tie P Q M n) c Finset.univ)
   m (fun n _ _=>nn_fee (tie P Q M n) c (swap P Q M n) (merge P Q M n q) _ (fun _ _ _ _=>Finset.mem_univ _))
  rw[Finset.sum_congr rfl g,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at d
  exact d
 rw[<-Finset.sum_mul]
 unfold fee at a
 linarith only[a,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sq_nonneg ((∑i,c i)+11))]
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucD ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type} [Fintype I]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])}(N:Native (F:=L) d)
namespace Sheet
variable {w G J m e:ℕ} {g B h:L[X][X]} {P Q:I-> L[X]}
variable (v:Sheet w G J m e g B P Q)
include N v in
lemma uBVQ (hd:h.natDegree<=4)(s:2*m+14<=e)(t:∀i,let y:=φ (P i)/φ (Q i);V(y) B=V(y) g^2*V(y) h^3*d.d2 y)
 (x:L) (j:ℕ) (q:∀i,(Q i).rootMultiplicity x<=j)
 (vh:∀i,4*j<=(form h 4 (P i) (Q i)).rootMultiplicity x)
 (det:∀i k,(X-C x)^j∣P i*Q k-Q i*P k)
 (k:Option L->I->ℕ) (ke:∀i,k (some x) i=11*j):
 fixes w G J m e g B P Q k (some x) /\ covers w G m g P Q k (some x) (121*j):=by
 constructor
 .intro i
  refine ⟨_,natDegree_map_le.trans v.bd,by simp[chart],fun _=>rfl,?_⟩
  intro u _;have sec:=form_place e v.bc (v.pd u) (some x);simp only[chart] at sec;rw[ke,valueG,up,dn,form_place _ v.gc (v.pd u),sec,orderSome (v.fn u)]
  by_cases c:form B e (P u) (Q u)=0
  .rw[c,uni,map_zero];exact dvd_zero _
  rw[<-sub_zero (X:L[X]),<-C_0,<-le_rootMultiplicity_iff (uni_ne c _ _),orderSome c];have r:=v.cleared N hd t u;have f:=mul_ne_zero c (pow_ne_zero (2*m+15) (v.qn u));rw[r] at f;have o:=left_ne_zero_of_mul f;have n:=left_ne_zero_of_mul o;have p:=congrArg (rootMultiplicity x) r;have hn:=fun a:L[X]=>show a^3≠0-> a≠0 from fun e z=>e (by rw[z];simp)
  rw[rootMultiplicity_mul (mul_ne_zero c (pow_ne_zero _ (v.qn u))),
   rootMultiplicity_mul f,rootMultiplicity_mul o,rootMultiplicity_mul n,
   u4t x (v.qn u),u4t x (v.qn u),u4t x (v.fn u),
   u4t x (hn _ (right_ne_zero_of_mul n))] at p
  have b:=Nat.mul_le_mul_right (rootMultiplicity x (Q u)) s;rw[add_mul] at b p;have:=q u;have:=vh u;omega
 have hk:(fun i=>(k (some x) i:ℝ))=fun _=>(11:ℝ)*j:=by
  funext i;rw[ke,Nat.cast_mul,Nat.cast_ofNat]
 rw[covers,hk];apply uBiV _ _ _ (v.local_pair _) j
 .intro i;rw[capM,ke];omega
 intro i l;change X^j∣shifted x (P i)*shifted x (Q l)-shifted x (Q i)*shifted x (P l);rw[<-map_mul,<-map_mul,<-map_sub];exact (uqU _ _ _).mpr (det i l)
end Sheet
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end EarlierProof
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])}(NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])}(N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open ucH.uco.ug1
open ucH.Push
open ucH.Push.Blend
local notation "μ" => mapRingHom ι
variable {U:Finset K} {w H G J m e:ℕ} {g A:BiPoly L} {P Q:K-> K[X]}
local notation "p₀" => (fun i:↥U=>μ (P i))
local notation "q₀" => (fun i:↥U=>μ (Q i))
open ube
def uAA2 (D:ubN)(H:ℕ)(W:Finset L)(P Q:K[X]):ℕ:=
 2*uAB5 H (h D) (μ P) (μ Q)+∑v∈W,bill60 D P Q v
private lemma uBB2 {W V:Finset L}(d:W⊆V)(R:L[X])(c:R.roots.toFinset⊆V)(a:Option L->ℝ)(b:L->ℝ)(p:ℝ)(e:∀v,a (some v)=(if v∈W then b v else 0)+p*R.rootMultiplicity v):
 (∑x∈places V,a x)=a none+∑v∈W,b v+p*R.natDegree:=by
 rw[places,Finset.sum_insert (by simp),Finset.sum_image
   (show Function.Injective (some:L->Option L) from fun _ _ h=>Option.some.inj h).injOn]
 simp_rw[e]
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Nat.cast_sum,sumRoot V R c,
   <-Finset.sum_filter,show V.filter (·∈W)=W by ext v;simp;exact fun h=>d h,add_assoc]
include NL in
private lemma void60 (a:ChartNative47 D)(sh:Sheet w G J m e g A p₀ q₀)(c:2*m+14<=e)(b:∀i:↥U,let y:=ψ (μ (P i))/ψ (μ (Q i))
    V(y) (f D)=V(y) (h D)*dL.d1 y/\V(y) A=(V(y) g)^2*(V(y) (h D))^3*dL.d2 y)
 (v:L) (k:Option L→↥U->ℕ) (ke:∀i:↥U,k (some v) i=0):
 fixes w G J m e g A p₀ q₀ k (some v)/\covers w G m g p₀ q₀ k (some v) 0:=by
 constructor
 .have d (i:↥U):ψ (μ (Q i))*(ψ (μ (P i))/ψ (μ (Q i)))=ψ (μ (P i)):=by
   have n:ψ (μ (Q i))≠0:=(_root_.map_ne_zero_iff ψ (IsFractionRing.injective _ _)).mpr (sh.qn i);exact mul_div_cancel₀ _ n
  exact finiteCorr NL v 0 0 p₀ q₀ _ a.hc.le a.fc sh.gd sh.bd c sh.qn (fun i=>sh.pq i v)
   (fun i=>ψ (μ (P i))/ψ (μ (Q i))) d (fun i=>(b i).1) (fun i=>(b i).2)
   (Or.inl rfl) (fun i=>by rw[ke];split<;>rfl)
 rw[show (0:ℝ)=(↑(0:ℕ):ℝ)^2 by norm_num]
 apply uAsZ (sh.local_pair (some v)) (fun i=>Nat.le_add_left _ _) 0 0
 intro i;rw[ke];split<;>rfl
include NL in
lemma uBgJ (c:ChartNative47 D)(S:ubh D)(aa:∀i,D.k i<=3)(ix:ℕ)(sh:Sheet (1048575+ix) G J m e g A p₀ q₀)(l:2*m+14<=e)(bj:2*G+3*(4*(1048575+ix)+(cost D+2))+(1048575+ix)<=J+2)(d:∀i:↥U,let y:=ψ (μ (P i))/ψ (μ (Q i))
    V(y) (f D)=V(y) (h D)*dL.d1 y/\V(y) A=(V(y) g)^2*(V(y) (h D))^3*dL.d2 y)
 (W:Finset L) (rebate:ℕ) (qn:∀v∈W,∀j∈U,(μ (Q j)).eval v≠0)
 (sol:∀j∈U,liftC D (P j) (Q j)=0/\liftH D (P j) (Q j)≠0)
 (sp:(∑v∈W,rootMultiplicity v (uho D))+rebate<=D.ResY.natDegree)
 (R:L[X]) (zero:∀x∈W,R.rootMultiplicity x=0)
 (q:∀x,0<R.rootMultiplicity x->∀i:↥U,(μ (Q i)).rootMultiplicity x<=R.rootMultiplicity x)
 (vh:∀i:↥U,R^4∣form (h D) 4 (μ (P i)) (μ (Q i)))
 (det:∀i j:↥U,R∣μ (P i)*μ (Q j)-μ (Q i)*μ (P j)):
 ∃δ:ℕ,δ<=4*ix+2/\∀s:ℝ,
  let M:=∑i:↥U,((uAA2 D (4*1048575+cost D+δ) W (P i) (Q i)+11*R.natDegree:ℕ):ℝ)
  2*s*(4*massV G m q₀+M)<=
    8*((e:ℝ)*G+m*J-m*e*(1048575+(ix:ℝ)))+4*(20*1048575+9*(cost D:ℝ)-16*ix+9*δ+14-(rebate:ℝ))+
     ((∑v∈W,(ur3 D v:ℝ))+121*R.natDegree)+s^2*(2*massV G m q₀+M+areaD (1048575+ix) q₀):=by
 obtain ⟨δ,v,de,an,prim,rn,res,view⟩:=uc3.ug1.uCXX D c ix;let H:=4*1048575+cost D+δ;let V:=(W∪R.roots.toFinset) ∪ Finset.univ.biUnion fun i:↥U=>(Push.form g m (μ (P i)) (μ (Q i))).roots.toFinset
 have ab (i:↥U):(Push.form g m (μ (P i)) (μ (Q i))).roots.toFinset⊆V:=
  fun x hx=>Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)
 have r:W⊆V:=Finset.subset_union_left.trans Finset.subset_union_left;have p:R.roots.toFinset⊆V:=Finset.subset_union_right.trans Finset.subset_union_left
 let k:Option L→↥U->ℕ
  | none,i=>2*uAB5 H (h D) (μ (P i)) (μ (Q i))
  | some x,i=>(if x∈W then bill60 D (P i) (Q i) x else 0)+11*R.rootMultiplicity x
 let b:Option L->ℝ
  | none=>4*((resultant v.f v.h 5 4).rootMultiplicity 0:ℝ)
  | some x=>(if x∈W then 4*(rootMultiplicity x (uho D):ℝ)+ur3 D x else 0)+121*R.rootMultiplicity x
 have o (x:Option L):fixes (1048575+ix) G J m e g A p₀ q₀ k x /\
    covers (1048575+ix) G m g p₀ q₀ k x (b x):=by
  cases x with
  | none=>
   refine uBT9 (P:=fun i=>μ (P i)) (Q:=fun i=>μ (Q i)) NL v prim an rn view sh c.hc.le d ?_
    (by omega) k (fun i=>rfl)
   intro i;have n:Q i≠0:=fun h=>sh.qn i (by simp[h])
   rw[uAFt D _ _ n];exact udI.mapped (sol i i.property).2
  | some x=>
   by_cases hx:x∈W
   .simp only[b,if_pos hx,zero x hx,Nat.cast_zero,mul_zero,add_zero]
    exact uBT7 NL c S aa sh l d x (qn _ hx) sol k (fun i=>by simp[k,hx,zero x hx])
   simp only[b,if_neg hx,zero_add];rcases Nat.eq_zero_or_pos (R.rootMultiplicity x) with z|pos
   .rw[z,Nat.cast_zero,mul_zero]
    exact void60 NL c sh l d x k (fun i=>by simp[k,hx,z])
   refine sh.uBVQ NL c.hc.le l (fun i=>(d i).2) x _ (q x pos) ?_ ?_ k (fun i=>by simp[k,hx])
   .intro i
    have w:form (h D) 4 (μ (P i)) (μ (Q i))≠0:=by
     have nz:Q i≠0:=by intro z;exact sh.qn i (by simp[z])
     rw[uAFt D _ _ nz];exact udI.mapped (sol i i.property).2
    apply (le_rootMultiplicity_iff w).mpr;rw[mul_comm 4,pow_mul];exact (pow_dvd_pow_of_dvd (pow_rootMultiplicity_dvd R x) 4).trans (vh i)
   intro i j;exact (pow_rootMultiplicity_dvd R x).trans (det i j)
 have kb:massK V k=∑i:↥U,((uAA2 D H W (P i) (Q i)+11*R.natDegree:ℕ):ℝ):=by
  rw[massK,Finset.sum_comm];apply Finset.sum_congr rfl;intro i hi;rw[uBB2 r R p _ (fun x=>(bill60 D (P i) (Q i) x:ℝ)) 11 (by intro x;simp[k])]
  simp[uAA2,k]
 have bb:(∑x∈places V,b x)<=4*(20*1048575+9*(cost D:ℝ)-16*ix+9*δ+14-(rebate:ℝ))+((∑v∈W,(ur3 D v:ℝ))+121*R.natDegree):=by
  rw[uBB2 r R p b (fun x=>4*(rootMultiplicity x (uho D):ℝ)+ur3 D x) 121
   (fun _=>rfl),Finset.sum_add_distrib,<-Finset.mul_sum,<-Nat.cast_sum]
  change 4*((resultant v.f v.h 5 4).rootMultiplicity 0:ℝ)+(_+_)+_<=_;rw[<-add_assoc _ (∑v∈W,(ur3 D v:ℝ)) _];apply add_le_add_left;rw[<-add_assoc,<-mul_add];apply add_le_add_left;apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have t:((resultant v.f v.h 5 4).rootMultiplicity 0:ℝ)+
   ((∑x∈W,rootMultiplicity x (uho D):ℕ):ℝ)+(rebate:ℝ)<=20*1048575+9*(cost D:ℝ)-16*ix+9*δ+14:=by
   have h:((resultant v.f v.h 5 4).rootMultiplicity 0:ℝ)+
    ((∑x∈W,rootMultiplicity x (uho D):ℕ):ℝ)+(rebate:ℝ)+16*ix<=20*1048575+9*(cost D:ℝ)+9*δ+14:=by
    exact_mod_cast (show rootMultiplicity 0 (resultant v.f v.h 5 4)+
     (∑x∈W,rootMultiplicity x (uho D))+rebate+16*ix<=20*1048575+9*cost D+9*δ+14 by omega)
   linarith only[h]
  linarith only[t]
 refine ⟨δ,de,?_⟩;intro s M;have a:=sh.uCME V ab k b s (fun x _=>(o x).1) (fun x _=>(o x).2)
 rw[kb,Nat.cast_add,Nat.cast_ofNat] at a;rw[add_assoc (8*_)];apply le_trans a;exact add_le_add_left (add_le_add_right bb _) _
end ugI
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
end UnitBlendBill60
section UnitBlendIntake60
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])}(NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])}(N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open ucH.uco.ug1
open ucH.Push
open ucH.Push.Blend
open ube
attribute [local irreducible] Ndom
local notation "μ" => mapRingHom ι
variable {U U₀:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss ℓ:ℕ}
variable (a:udI D U P S r t u g ix loss)
lemma feeBase78 (D:ubN)(A:Finset I)(d:1476660<= A.card)(cap:∀i,D.k i<=3)(a:udD.G_val D.W_F D.k A<83301) :
 4*1476660+cost D<=(∑i∈A,uma D i)+318981+2*D.n3:=by
 have b (i:I) (hi:i∈A):
   1+(if D.k i=1 then 1 else 0)+3*(if D.k i=2 then 1 else 0)+
    5*(if 3<=D.k i then 1 else 0) <= uma D i+2*(if 3<=D.k i then 1 else 0)+(if D.k i=0 then 1 else 0):=by
  have:=cap i;unfold uma;split_ifs<;>omega
 have h:=Finset.sum_le_sum b;simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const,smul_eq_mul,mul_one] at h;simp only[Finset.sum_boole,Nat.cast_id] at h
 have h3:(A.filter fun i=>3<=D.k i).card<=D.n3:=by
  unfold ubN.n3;exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 unfold udD.G_val at a;have c:=D.hWF_lo;unfold ubQ.ub2.cost;norm_num[wY] at c a ⊢;omega
def fee78 (D:ubN):ℕ:=min (318981+2*D.n3) (cost D+4*D.n0+2*D.n1)
lemma uAz5 (D:ubN)(A:Finset I)(b:1476660<= A.card)(cap:∀i,D.k i<=3)(c:udD.G_val D.W_F D.k A<83301) :
 4*1476660+cost D<=(∑i∈A,uma D i)+fee78 D:=by
 have a (i:I) (hi:i∈A):
   4 <= uma D i+4*(if D.k i=0 then 1 else 0)+2*(if D.k i=1 then 1 else 0):=by
  unfold uma;split_ifs<;>omega
 have h:=Finset.sum_le_sum a
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const,smul_eq_mul,
   Finset.sum_boole,Nat.cast_id] at h
 have h0:(A.filter fun i=>D.k i=0).card<=D.n0:=by
  unfold ubN.n0;exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 have h1:(A.filter fun i=>D.k i=1).card<=D.n1:=by
  unfold ubN.n1;exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 have old:=feeBase78 D A b cap c;unfold fee78;omega
include a in
lemma uCPE {j:K}(b:j∈U)(δ:ℕ) {credit fee:ℕ}(c:4*1476660+credit<=(∑i∈uff D (P j) (S j*t) t,uma D i)+4*(ℓ+ucL D t)+fee):
 2*(4*1048575+cost D)+4*1476660+credit+8*(S j*t).natDegree+2*δ <=
    uAA2 D (4*1048575+cost D+δ) (udI.unJ D r t) (P j) (S j*t)+
    2*(4*r.natDegree+u.natDegree+5*t.natDegree)+4*(ℓ+ucL D t)+fee:=by
 let W:=udI.unJ D r t;let F:=uff D (P j) (S j*t) t;let B (v:L):=if (μ (P j)).eval v=u3w D v*(μ (S j*t)).eval v then uvq D v else 0
 have e:F.image x⊆W:=by
  intro v hv;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv;exact (a.u8u b hi).1
 have p (i:I) (hi:i∈F):uma D i<=B (x i):=by
  have he:=(Finset.mem_filter.mp hi).2.2
  have d:(μ (P j)).eval (x i)=u3w D (x i)*(μ (S j*t)).eval (x i):=by
   rw[u3w,x_inj.extend_apply];change ((P j).map ι).eval (ι (BinaryIRSProfile.domain i))=ι (D.y i)*((S j*t).map ι).eval (ι (BinaryIRSProfile.domain i));rw[eval_map_apply,eval_map_apply,he,map_mul]
  rw[show B (x i)=uma D i by unfold B;rw[ite_eq_left d,uvq,x_inj.extend_apply]]
 have s₁:(∑i∈F,B (x i))<=∑v∈W,B v:=by
  rw[<-Finset.sum_image x_inj.injOn];exact Finset.sum_le_sum_of_subset e
 have f:=Finset.sum_le_sum p;change 4*1476660+credit<=(∑i∈F,uma D i)+4*(ℓ+ucL D t)+fee at c;have pay:4*1476660+credit<=(∑v∈W,B v)+4*(ℓ+ucL D t)+fee:=by omega
 have deg:=natDegree_le_of_dvd a.gt a.tn
 have db:(∑v∈W,r51 D (P j) (S j*t) v)+(4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree)=
    (liftH D (P j) (S j*t)).natDegree:=a.uBOb b
 unfold uAA2 uAB5 bill60
 rw[uAFt D (P j) (S j*t) (a.qn b),coe_mapRingHom,natDegree_map,natDegree_map,
     Finset.sum_add_distrib,<-Finset.mul_sum]
 unfold W B at pay;rw[coe_mapRingHom] at pay;unfold W at db;omega
end ugI
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
end UnitBlendIntake60
