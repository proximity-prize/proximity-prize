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
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial Ew.afk ubi Gj Od Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type} [Fintype I]
variable (P Q:I-> L[X]) (M:I->ℕ)
lemma lsN (q:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
 (j:ℕ) (m:∀i,j<=M i) (g:∀i k,X^j∣P i*Q k-Q i*P k):
 Cover (kernel P Q M) (fun _=>(11:ℝ)*j) (121*j):=by
 intro c
 let b:=j+∑i,M i
 have o (i:I):M i<=b:=le_add_of_nonneg_of_le (Nat.zero_le _)
  (Finset.single_le_sum (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 have p (i:I):c i*(∑j,kernel P Q M i j*c j) =
    ∑n∈Finset.range b,c i*row (TG P Q M n) c i:=by
  rw[<-Finset.mul_sum]
  apply congrArg (c i*·)
  have h (j:I):kernel P Q M i j*c j =
    ∑n∈Finset.range b,if TG P Q M n i j then c j else 0:=by
   rw[decompose P Q M i j b (o i),Finset.sum_mul]
   simp only[ite_mul,one_mul,zero_mul]
  rw[Finset.sum_congr rfl fun j _=>h j,Finset.sum_comm]
  rfl
 rw[Finset.sum_congr rfl fun i _=>p i,Finset.sum_comm]
 have a:(j:ℝ)*(∑i,c i)^2<=∑n∈Finset.range b,kO (TG P Q M n) c Finset.univ:=by
  have e (n:ℕ) (nn:n∈Finset.range j):
     kO (TG P Q M n) c Finset.univ=(∑i,c i)^2:=by
   have h:∀i k,TG P Q M n i k:=by
    intro i k
    have u:=Finset.mem_range.mp nn
    exact⟨lt_of_lt_of_le u (m i),lt_of_lt_of_le u (m k),
      (pow_dvd_pow X u).trans (g i k)⟩
   simp only[kO,row,h,ite_true,<-Finset.sum_mul,sq]
  have l:Finset.range j⊆Finset.range b:=Finset.range_mono (by unfold b;omega)
  have d:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun n=>kO (TG P Q M n) c Finset.univ)
   l (fun n _ _=>bdZ (TG P Q M n) c (swap P Q M n) (merge P Q M n q) _ (fun _ _ _ _=>Finset.mem_univ _))
  rw[Finset.sum_congr rfl e,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at d
  exact d
 rw[<-Finset.sum_mul]
 unfold kO at a
 linarith only[a,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sq_nonneg ((∑i,c i)+11))]
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial Ew ubi Gj Od Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type} [Fintype I]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Om (FractionRing L[X])} (N:Ra (F:=L) d)
namespace aoV
variable {w G J m e:ℕ} {g B h:L[X][X]} {P Q:I-> L[X]}
variable (v:aoV w G J m e g B P Q)
include N v in
lemma li6 (M:h.natDegree<=4) (o:2*m+14<=e)
 (H:∀i,let y:=φ (P i)/φ (Q i);V(y) B=V(y) g^2*V(y) h^3*d.d2 y)
 (x:L) (j:ℕ) (q:∀i,(Q i).rootMultiplicity x<=j)
 (S:∀i,4*j<=(form h 4 (P i) (Q i)).rootMultiplicity x)
 (s:∀i k,(X-C x)^j∣P i*Q k-Q i*P k)
 (k:Option L->I->ℕ) (t:∀i,k (some x) i=11*j):
 bWN w G J m e g B P Q k (some x)/\bHH w G m g P Q k (some x) (121*j):=by
 constructor
 ·intro i
  refine⟨_,natDegree_map_le.trans v.bd,by simp[RG],fun _=>rfl,?_⟩
  intro u _
  have p:=aIo e v.bc (v.pd u) (some x)
  simp only[RG] at p
  rw[t,agb,up,dn,aIo _ v.gc (v.pd u),p,bhQ (v.fn u)]
  by_cases f:form B e (P u) (Q u)=0
  ·rw[f,uni,map_zero];exact dvd_zero _
  rw[<-sub_zero (X:L[X]),<-C_0,<-le_rootMultiplicity_iff (ay3 f _ _),bhQ f]
  have r:=v.bPu N M H u
  have A:=mul_ne_zero f (pow_ne_zero (2*m+15) (v.qn u))
  rw[r] at A
  have n:=left_ne_zero_of_mul A
  have c:=left_ne_zero_of_mul n
  have D:=congrArg (rootMultiplicity x) r
  have R:=fun a:L[X]=>show a^3≠0-> a≠0 from fun e z=>e (by rw[z];simp)
  rw[rootMultiplicity_mul (mul_ne_zero f (pow_ne_zero _ (v.qn u))),
   rootMultiplicity_mul A,rootMultiplicity_mul n,rootMultiplicity_mul c,
   u4t x (v.qn u),u4t x (v.qn u),u4t x (v.fn u),
   u4t x (R _ (right_ne_zero_of_mul c))] at D
  have b:=Nat.mul_le_mul_right (rootMultiplicity x (Q u)) o
  rw[add_mul] at b D
  have:=q u
  have:=S u
  omega
 have O:(fun i=>(k (some x) i:ℝ))=fun _=>(11:ℝ)*j:=by
  funext i;rw[t,Nat.cast_mul,Nat.cast_ofNat]
 rw[bHH,O]
 apply lsN _ _ _ (v.brn _) j
 ·intro i;rw[cEm,t];omega
 intro i l
 change X^j∣Xd x (P i)*Xd x (Q l)-Xd x (Q i)*Xd x (P l)
 rw[<-map_mul,<-map_mul,<-map_sub]
 exact(uqU _ _ _).mpr (s i l)
end aoV
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
end EarlierProof
section
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open Polynomial NQ ubi lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open TK ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
noncomputable section
variable {D:kA}
open afk
open Gy.Od.SV Gy.Od.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ Gy Gj Gy.Od
open DF.acG.acd.afC
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
variable {d:Om (FractionRing K[X])} (N:Ra (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Gy.Od.ug1
open Gy.Push
open Gy.Push.a2E
local notation "μ" => mapRingHom ι
variable {U:Finset K} {w H G J m e:ℕ} {g A:BiPoly L} {P Q:K-> K[X]}
local notation "p₀" => (fun i:↥U=>μ (P i))
local notation "q₀" => (fun i:↥U=>μ (Q i))
open jZ
def cK5 (D:kA) (H:ℕ) (W:Finset L) (P Q:K[X]):ℕ:=
 2*cLA H (h D) (μ P) (μ Q)+∑v∈W,bQq D P Q v
private lemma hOG {W V:Finset L} (d:W⊆V)
 (R:L[X]) (c:R.roots.toFinset⊆V) (a:Option L->ℝ) (b:L->ℝ) (p:ℝ)
 (e:∀v,a (some v)=(if v∈W then b v else 0)+p*R.rootMultiplicity v):
 (∑x∈MA V,a x)=a none+∑v∈W,b v+p*R.natDegree:=by
 rw[MA,Finset.sum_insert (by simp),Finset.sum_image
   (show Function.Injective (some:L->Option L) from fun _ _ h=>Option.some.inj h).injOn]
 simp_rw[e]
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Nat.cast_sum,cTX V R c,
   <-Finset.sum_filter,show V.filter (·∈W)=W by ext v;simp;exact fun h=>d h,add_assoc]
include NL in
private lemma jee (c:adH D) (sh:aoV w G J m e g A p₀ q₀) (a:2*m+14<=e)
 (d:∀i:↥U,let y:=ψ (μ (P i))/ψ (μ (Q i))
    V(y) (f D)=V(y) (h D)*dL.d1 y/\V(y) A=(V(y) g)^2*(V(y) (h D))^3*dL.d2 y)
 (v:L) (k:Option L→↥U->ℕ) (j:∀i:↥U,k (some v) i=0):
 bWN w G J m e g A p₀ q₀ k (some v)/\bHH w G m g p₀ q₀ k (some v) 0:=by
 constructor
 ·have b (i:↥U):ψ (μ (Q i))*(ψ (μ (P i))/ψ (μ (Q i)))=ψ (μ (P i)):=by
   have n:ψ (μ (Q i))≠0:=(_root_.map_ne_zero_iff ψ (IsFractionRing.injective _ _)).mpr (sh.qn i)
   exact mul_div_cancel₀ _ n
  exact iy8 NL v 0 0 p₀ q₀ _ c.hc.le c.fc sh.gd sh.bd a sh.qn (fun i=>sh.pq i v)
   (fun i=>ψ (μ (P i))/ψ (μ (Q i))) b (fun i=>(d i).1) (fun i=>(d i).2)
   (Or.inl rfl) (fun i=>by rw[j];split<;>rfl)
 rw[show (0:ℝ)=(↑(0:ℕ):ℝ)^2 by norm_num]
 apply hHT (sh.brn (some v)) (fun i=>Nat.le_add_left _ _) 0 0
 intro i;rw[j];split<;>rfl
include NL in
lemma lqN (r:adH D) (S:pX D) (w:∀i,D.k i<=3)
 (ix:ℕ) (sh:aoV (1048575+ix) G J m e g A p₀ q₀) (d:2*m+14<=e)
 (bj:2*G+3*(4*(1048575+ix)+(cost D+2))+(1048575+ix)<=J+2)
 (N:∀i:↥U,let y:=ψ (μ (P i))/ψ (μ (Q i))
    V(y) (f D)=V(y) (h D)*dL.d1 y/\V(y) A=(V(y) g)^2*(V(y) (h D))^3*dL.d2 y)
 (W:Finset L) (c:ℕ) (qn:∀v∈W,∀j∈U,(μ (Q j)).eval v≠0)
 (p:∀j∈U,alz D (P j) (Q j)=0/\acq D (P j) (Q j)≠0)
 (sp:(∑v∈W,rootMultiplicity v (uho D))+c<=D.ResY.natDegree)
 (R:L[X]) (zero:∀x∈W,R.rootMultiplicity x=0)
 (q:∀x,0<R.rootMultiplicity x->∀i:↥U,(μ (Q i)).rootMultiplicity x<=R.rootMultiplicity x)
 (vh:∀i:↥U,R^4∣form (h D) 4 (μ (P i)) (μ (Q i)))
 (O:∀i j:↥U,R∣μ (P i)*μ (Q j)-μ (Q i)*μ (P j)):
 ∃δ:ℕ,δ<=4*ix+2/\∀s:ℝ,
  let M:=∑i:↥U,((cK5 D (4*1048575+cost D+δ) W (P i) (Q i)+11*R.natDegree:ℕ):ℝ)
  2*s*(4*aPq G m q₀+M)<=
    8*((e:ℝ)*G+m*J-m*e*(1048575+(ix:ℝ)))+4*(20*1048575+9*(cost D:ℝ)-16*ix+9*δ+14-(c:ℝ))+
     ((∑v∈W,(ur3 D v:ℝ))+121*R.natDegree)+s^2*(2*aPq G m q₀+M+bn3 (1048575+ix) q₀):=by
 obtain⟨δ,v,de,an,B,rn,wa,C⟩:=Ns.ug1.l3b D r ix
 let H:=4*1048575+cost D+δ
 let V:=(W∪R.roots.toFinset) ∪ Finset.univ.biUnion fun i:↥U=>(Push.form g m (μ (P i)) (μ (Q i))).roots.toFinset
 have T (i:↥U):(Push.form g m (μ (P i)) (μ (Q i))).roots.toFinset⊆V:=
  fun x hx=>Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)
 have ws:W⊆V:=Finset.subset_union_left.trans Finset.subset_union_left
 have o:R.roots.toFinset⊆V:=Finset.subset_union_right.trans Finset.subset_union_left
 let k:Option L→↥U->ℕ
  | none,i=>2*cLA H (h D) (μ (P i)) (μ (Q i))
  | some x,i=>(if x∈W then bQq D (P i) (Q i) x else 0)+11*R.rootMultiplicity x
 let b:Option L->ℝ
  | none=>4*((resultant v.f v.h 5 4).rootMultiplicity 0:ℝ)
  | some x=>(if x∈W then 4*(rootMultiplicity x (uho D):ℝ)+ur3 D x else 0)+121*R.rootMultiplicity x
 have l (x:Option L):bWN (1048575+ix) G J m e g A p₀ q₀ k x /\
    bHH (1048575+ix) G m g p₀ q₀ k x (b x):=by
  cases x with
  | none=>
   refine lg4 (P:=fun i=>μ (P i)) (Q:=fun i=>μ (Q i)) NL v B an rn C sh r.hc.le N ?_
    (by omega) k (fun i=>rfl)
   intro i
   have n:Q i≠0:=fun h=>sh.qn i (by simp[h])
   rw[diJ D _ _ n]
   exact ME.mapped (p i i.property).2
  | some x=>
   by_cases hx:x∈W
   ·simp only[b,if_pos hx,zero x hx,Nat.cast_zero,mul_zero,add_zero]
    exact lg1 NL r S w sh d N x (qn _ hx) p k (fun i=>by simp[k,hx,zero x hx])
   simp only[b,if_neg hx,zero_add]
   rcases Nat.eq_zero_or_pos (R.rootMultiplicity x) with z|F
   ·rw[z,Nat.cast_zero,mul_zero]
    exact jee NL r sh d N x k (fun i=>by simp[k,hx,z])
   refine sh.li6 NL r.hc.le d (fun i=>(N i).2) x _ (q x F) ?_ ?_ k (fun i=>by simp[k,hx])
   ·intro i
    have u:form (h D) 4 (μ (P i)) (μ (Q i))≠0:=by
     have nz:Q i≠0:=by intro z;exact sh.qn i (by simp[z])
     rw[diJ D _ _ nz]
     exact ME.mapped (p i i.property).2
    apply(le_rootMultiplicity_iff u).mpr
    rw[mul_comm 4,pow_mul]
    exact(pow_dvd_pow_of_dvd (pow_rootMultiplicity_dvd R x) 4).trans (vh i)
   intro i j
   exact(pow_rootMultiplicity_dvd R x).trans (O i j)
 have kb:aHA V k=∑i:↥U,((cK5 D H W (P i) (Q i)+11*R.natDegree:ℕ):ℝ):=by
  rw[aHA,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw[hOG ws R o _ (fun x=>(bQq D (P i) (Q i) x:ℝ)) 11 (by intro x;simp[k])]
  simp[cK5,k]
 have bb:(∑x∈MA V,b x)<=4*(20*1048575+9*(cost D:ℝ)-16*ix+9*δ+14-(c:ℝ))+((∑v∈W,(ur3 D v:ℝ))+121*R.natDegree):=by
  rw[hOG ws R o b (fun x=>4*(rootMultiplicity x (uho D):ℝ)+ur3 D x) 121
   (fun _=>rfl),Finset.sum_add_distrib,<-Finset.mul_sum,<-Nat.cast_sum]
  change 4*((resultant v.f v.h 5 4).rootMultiplicity 0:ℝ)+(_+_)+_<=_
  rw[<-add_assoc _ (∑v∈W,(ur3 D v:ℝ)) _]
  apply add_le_add_left
  rw[<-add_assoc,<-mul_add]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have t:((resultant v.f v.h 5 4).rootMultiplicity 0:ℝ)+
   ((∑x∈W,rootMultiplicity x (uho D):ℕ):ℝ)+(c:ℝ)<=20*1048575+9*(cost D:ℝ)-16*ix+9*δ+14:=by
   have h:((resultant v.f v.h 5 4).rootMultiplicity 0:ℝ)+
    ((∑x∈W,rootMultiplicity x (uho D):ℕ):ℝ)+(c:ℝ)+16*ix<=20*1048575+9*(cost D:ℝ)+9*δ+14:=by
    exact_mod_cast (show rootMultiplicity 0 (resultant v.f v.h 5 4)+
     (∑x∈W,rootMultiplicity x (uho D))+c+16*ix<=20*1048575+9*cost D+9*δ+14 by omega)
   linarith only[h]
  linarith only[t]
 refine⟨δ,de,?_⟩
 intro s M
 have a:=sh.lVV V T k b s (fun x _=>(l x).1) (fun x _=>(l x).2)
 rw[kb,Nat.cast_add,Nat.cast_ofNat] at a
 rw[add_assoc (8*_)]
 apply le_trans a
 exact add_le_add_left (add_le_add_right bb _) _
end ugI
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns
end
end UnitBlendBill60
section UnitBlendIntake60
section
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open Polynomial NQ ubi lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open TK ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
noncomputable section
variable {D:kA}
open afk
open Gy.Od.SV Gy.Od.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ Gy Gj Gy.Od
open DF.acG.acd.afC
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
variable {d:Om (FractionRing K[X])} (N:Ra (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Gy.Od.ug1
open Gy.Push
open Gy.Push.a2E
open jZ
attribute [local irreducible] jF
local notation "μ" => mapRingHom ι
variable {U U₀:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix Di ℓ:ℕ}
variable (a:ME D U P S r t u g ix Di)
lemma hNr (D:kA) (A:Finset I) (d:1476421<=A.card)
 (cap:∀i,D.k i<=3) (b:udD.G_val D.W_F D.k A<86001):
 4*1476421+cost D<=(∑i∈A,uma D i)+320963:=by
 have a (i:I) (c:i∈A):
   1+(if D.k i=1 then 1 else 0)+3*(if D.k i=2 then 1 else 0)+
    5*(if 3<=D.k i then 1 else 0)<=uma D i+(if D.k i=0 then 1 else 0):=by
  have:=cap i
  unfold uma
  split_ifs<;>omega
 have h:=Finset.sum_le_sum a
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const,smul_eq_mul,mul_one] at h
 simp only[Finset.sum_boole,Nat.cast_id] at h
 have f:(A.filter fun i=>3<=D.k i).card<=D.n3:=by
  unfold kA.n3
  exact Finset.card_le_card (fun i c=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp c).2⟩)
 unfold udD.G_val at b
 have e:=D.hWF_lo
 unfold ubQ.ub2.cost
 norm_num[wY] at e b ⊢
 omega
noncomputable def aDB (D:kA):ℕ:= 320963
lemma cRG (D:kA):(aDB D:ℤ)=320963:=by
 simp[aDB]
lemma iMt (D:kA) (A:Finset I) (b:1476421<=A.card)
 (cap:∀i,D.k i<=3) (c:udD.G_val D.W_F D.k A<86001):
 4*1476421+cost D<=(∑i∈A,uma D i)+aDB D:=by
 simpa only[aDB] using hNr D A b cap c
include a in
lemma lYs {j:K} (f:j∈U) (δ:ℕ) {OT kO:ℕ}
 (b:4*1476421+OT<=(∑i∈uff D (P j) (S j*t) t,uma D i)+4*(ℓ+Df D t)+kO):
 2*(4*1048575+cost D)+4*1476421+OT+8*(S j*t).natDegree+2*δ <=
    cK5 D (4*1048575+cost D+δ) (ME.unJ D r t) (P j) (S j*t)+
    2*(4*r.natDegree+u.natDegree+5*t.natDegree)+4*(ℓ+Df D t)+kO:=by
 let W:=ME.unJ D r t
 let F:=uff D (P j) (S j*t) t
 let B (v:L):=if (μ (P j)).eval v=u3w D v*(μ (S j*t)).eval v then uvq D v else 0
 have h:F.image x⊆W:=by
  intro v q
  obtain⟨i,d,rfl⟩:=Finset.mem_image.mp q
  exact(a.u8u f d).1
 have p (i:I) (d:i∈F):uma D i<=B (x i):=by
  have o:=(Finset.mem_filter.mp d).2.2
  have e:(μ (P j)).eval (x i)=u3w D (x i)*(μ (S j*t)).eval (x i):=by
   rw[u3w,aer.extend_apply]
   change ((P j).map ι).eval (ι (BinaryIRSProfile.domain i))=ι (D.y i)*((S j*t).map ι).eval (ι (BinaryIRSProfile.domain i))
   rw[eval_map_apply,eval_map_apply,o,map_mul]
  rw[show B (x i)=uma D i by unfold B;rw[ite_eq_left e,uvq,aer.extend_apply]]
 have l:(∑i∈F,B (x i))<=∑v∈W,B v:=by
  rw[<-Finset.sum_image aer.injOn]
  exact Finset.sum_le_sum_of_subset h
 have k:=Finset.sum_le_sum p
 change 4*1476421+OT<=(∑i∈F,uma D i)+4*(ℓ+Df D t)+kO at b
 have c:4*1476421+OT<=(∑v∈W,B v)+4*(ℓ+Df D t)+kO:=by omega
 have n:=natDegree_le_of_dvd a.gt a.tn
 have m:(∑v∈W,r51 D (P j) (S j*t) v)+(4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree)=
    (acq D (P j) (S j*t)).natDegree:=a.hTc f
 unfold cK5 cLA bQq
 rw[diJ D (P j) (S j*t) (a.qn f),coe_mapRingHom,natDegree_map,natDegree_map,
     Finset.sum_add_distrib,<-Finset.mul_sum]
 unfold W B at c
 rw[coe_mapRingHom] at c
 unfold W at m
 omega
