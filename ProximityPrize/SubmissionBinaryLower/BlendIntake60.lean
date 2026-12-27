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
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6407Prefix.Jet49 B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type} [Fintype I]
variable (P Q:I→ L[X]) (M:I→ℕ)
/-- A shared initial jet can be charged at every level up to its
multiplicity. The other levels still have nonnegative energy. -/
theorem coverShared64 (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
 (j:ℕ) (mj:∀i,j≤M i) (det:∀i k,X^j∣P i*Q k-Q i*P k):
 Cover (kernel P Q M) (fun _=>(11:ℝ)*j) (121*j):=by
 intro c
 let b:=j+∑i,M i
 have bi (i:I):M i≤b:=le_add_of_nonneg_of_le (Nat.zero_le _)
  (Finset.single_le_sum (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 have eq (i:I):c i*(∑j,kernel P Q M i j*c j) =
    ∑n∈Finset.range b,c i*row (tie P Q M n) c i:=by
  rw[←Finset.mul_sum]
  apply congrArg (c i*·)
  have h (j:I):kernel P Q M i j*c j =
    ∑n∈Finset.range b,if tie P Q M n i j then c j else 0:=by
   rw[decompose P Q M i j b (bi i),Finset.sum_mul]
   simp only[ite_mul,one_mul,zero_mul]
  rw[Finset.sum_congr rfl fun j _=>h j,Finset.sum_comm]
  rfl
 rw[Finset.sum_congr rfl fun i _=>eq i,Finset.sum_comm]
 have paid:(j:ℝ)*(∑i,c i)^2≤∑n∈Finset.range b,fee (tie P Q M n) c Finset.univ:=by
  have core (n:ℕ) (nn:n∈Finset.range j):
     fee (tie P Q M n) c Finset.univ=(∑i,c i)^2:=by
   have h:∀i k,tie P Q M n i k:=by
    intro i k
    have u:=Finset.mem_range.mp nn
    exact ⟨lt_of_lt_of_le u (mj i),lt_of_lt_of_le u (mj k),
      (pow_dvd_pow X u).trans (det i k)⟩
   simp only[fee,row,h,ite_true,←Finset.sum_mul,sq]
  have inc:Finset.range j⊆Finset.range b:=Finset.range_mono (by unfold b;omega)
  have part:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun n=>fee (tie P Q M n) c Finset.univ)
   inc (fun n _ _=>nn_fee (tie P Q M n) c (swap P Q M n) (merge P Q M n pq) _ (fun _ _ _ _=>Finset.mem_univ _))
  rw[Finset.sum_congr rfl core,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at part
  exact part
 rw[←Finset.sum_mul]
 unfold fee at paid
 linarith only[paid,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sq_nonneg ((∑i,c i)+11))]
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6407Prefix B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type} [Fintype I]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
namespace Sheet
variable {w G J m e:ℕ} {g B h:L[X][X]} {P Q:I→ L[X]}
variable (v:Sheet w G J m e g B P Q)
include N v in
theorem billShared64 (hd:h.natDegree≤4) (room:2*m+14≤e)
 (eq:∀i,let y:=φ (P i)/φ (Q i); V(y) B=V(y) g^2*V(y) h^3*d.d2 y)
 (x:L) (j:ℕ) (q:∀i,(Q i).rootMultiplicity x≤j)
 (vh:∀i,4*j≤(form h 4 (P i) (Q i)).rootMultiplicity x)
 (det:∀i k,(X-C x)^j∣P i*Q k-Q i*P k)
 (k:Option L→I→ℕ) (ke:∀i,k (some x) i=11*j):
 fixes w G J m e g B P Q k (some x) ∧ covers w G m g P Q k (some x) (121*j):=by
 constructor
 ·intro i
  refine ⟨_,natDegree_map_le.trans v.bd,by simp[chart],fun _=>rfl,?_⟩
  intro u _
  have sec:=form_place e v.bc (v.pd u) (some x)
  simp only[chart] at sec
  rw[ke,valueG,up,dn,form_place _ v.gc (v.pd u),sec,orderSome (v.fn u)]
  by_cases bn:form B e (P u) (Q u)=0
  ·rw[bn,uni,map_zero];exact dvd_zero _
  rw[←sub_zero (X:L[X]),←C_0,←le_rootMultiplicity_iff (uni_ne bn _ _),orderSome bn]
  have r:=v.cleared N hd eq u
  have nz:=mul_ne_zero bn (pow_ne_zero (2*m+15) (v.qn u))
  rw[r] at nz
  have nz':=left_ne_zero_of_mul nz
  have nz'':=left_ne_zero_of_mul nz'
  have d0:=congrArg (rootMultiplicity x) r
  have hn:=fun a:L[X]=>show a^3≠0→ a≠0 from fun e z=>e (by rw[z];simp)
  rw[rootMultiplicity_mul (mul_ne_zero bn (pow_ne_zero _ (v.qn u))),
   rootMultiplicity_mul nz,rootMultiplicity_mul nz',rootMultiplicity_mul nz'',
   multiplicity_pow x (v.qn u),multiplicity_pow x (v.qn u),multiplicity_pow x (v.fn u),
   multiplicity_pow x (hn _ (right_ne_zero_of_mul nz''))] at d0
  have b:=Nat.mul_le_mul_right (rootMultiplicity x (Q u)) room
  rw[add_mul] at b d0
  have:=q u
  have:=vh u
  omega
 have hk:(fun i=>(k (some x) i:ℝ))=fun _=>(11:ℝ)*j:=by
  funext i;rw[ke,Nat.cast_mul,Nat.cast_ofNat]
 rw[covers,hk]
 apply coverShared64 _ _ _ (v.local_pair _) j
 ·intro i;rw[capM,ke];omega
 intro i l
 change X^j∣shifted x (P i)*shifted x (Q l)-shifted x (Q i)*shifted x (P l)
 rw[←map_mul,←map_mul,←map_sub]
 exact (taylor_power_dvd _ _ _).mpr (det i l)
end Sheet
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
end EarlierProof

section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
open Jet49
open Darboux51.Sections51.Grove Darboux51.Sections51.Move51
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open B6407NativePlace Darboux51 FifthJet Darboux51.Sections51
open Twin.Cool.Link.Root
namespace Crop51
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Darboux51.Sections51.Mirror51
open Darboux51.Push
open Darboux51.Push.Blend
local notation "μ" => mapRingHom ι
variable {U:Finset K} {w H G J m e:ℕ} {g A:BiPoly L} {P Q:K→ K[X]}
local notation "p₀" => (fun i:↥U=>μ (P i))
local notation "q₀" => (fun i:↥U=>μ (Q i))
open B6430Wall1R
def intake60 (D:KerD45Data) (H:ℕ) (W:Finset L) (P Q:K[X]):ℕ:=
 2*skyMass60 H (h D) (μ P) (μ Q)+∑v∈W,bill60 D P Q v
private theorem restricted60 {W V:Finset L} (ws:W⊆V) (a:Option L→ℝ) (b:L→ℝ)
 (e:∀v,a (some v)=if v∈W then b v else 0):
 (∑x∈places V,a x)=a none+∑v∈W,b v:=by
 rw[places,Finset.sum_insert (by simp),Finset.sum_image
   (show Function.Injective (some:L→ Option L) from fun _ _ h=>Option.some.inj h).injOn]
 simp_rw[e]
 rw[←Finset.sum_filter,show V.filter (·∈W)=W by ext v;simp;exact fun h=>ws h]
private theorem pooled64 {W V:Finset L} (ws:W⊆V)
 (R:L[X]) (inc:R.roots.toFinset⊆V) (a:Option L→ℝ) (b:L→ℝ) (p:ℝ)
 (e:∀v,a (some v)=(if v∈W then b v else 0)+p*R.rootMultiplicity v):
 (∑x∈places V,a x)=a none+∑v∈W,b v+p*R.natDegree:=by
 rw[places,Finset.sum_insert (by simp),Finset.sum_image
   (show Function.Injective (some:L→Option L) from fun _ _ h=>Option.some.inj h).injOn]
 simp_rw[e]
 rw[Finset.sum_add_distrib,←Finset.mul_sum,←Nat.cast_sum,sumRoot V R inc,
   ←Finset.sum_filter,show V.filter (·∈W)=W by ext v;simp;exact fun h=>ws h,add_assoc]
include NL in
private theorem void60 (ct:ChartNative47 D) (sh:Sheet w G J m e g A p₀ q₀) (room:2*m+14≤e)
 (eq:∀i:↥U,let y:=ψ (μ (P i))/ψ (μ (Q i))
    V(y) (f D)=V(y) (h D)*dL.d1 y∧V(y) A=(V(y) g)^2*(V(y) (h D))^3*dL.d2 y)
 (v:L) (k:Option L→↥U→ℕ) (ke:∀i:↥U,k (some v) i=0):
 fixes w G J m e g A p₀ q₀ k (some v)∧covers w G m g p₀ q₀ k (some v) 0:=by
 constructor
 ·have yes (i:↥U):ψ (μ (Q i))*(ψ (μ (P i))/ψ (μ (Q i)))=ψ (μ (P i)):=by
   have n:ψ (μ (Q i))≠0:=(_root_.map_ne_zero_iff ψ (IsFractionRing.injective _ _)).mpr (sh.qn i)
   exact mul_div_cancel₀ _ n
  exact finiteCorr NL v 0 0 p₀ q₀ _ ct.hc.le ct.fc sh.gd sh.bd room sh.qn (fun i=>sh.pq i v)
   (fun i=>ψ (μ (P i))/ψ (μ (Q i))) yes (fun i=>(eq i).1) (fun i=>(eq i).2)
   (Or.inl rfl) (fun i=>by rw[ke];split<;>rfl)
 rw[show (0:ℝ)=(↑(0:ℕ):ℝ)^2 by norm_num]
 apply cover51 (sh.local_pair (some v)) (fun i=>Nat.le_add_left _ _) 0 0
 intro i;rw[ke];split<;>rfl
include NL in
theorem collect60 (ct:ChartNative47 D) (S:KerD45Syzygy D) (kcap:∀i,D.k i≤3)
 (ix:ℕ) (sh:Sheet (1048575+ix) G J m e g A p₀ q₀) (room:2*m+14≤e)
 (bj:2*G+3*(4*(1048575+ix)+(cost D+2))+(1048575+ix)≤J+2)
 (eq:∀i:↥U,let y:=ψ (μ (P i))/ψ (μ (Q i))
    V(y) (f D)=V(y) (h D)*dL.d1 y∧V(y) A=(V(y) g)^2*(V(y) (h D))^3*dL.d2 y)
 (W:Finset L) (rebate:ℕ) (qn:∀v∈W,∀j∈U,(μ (Q j)).eval v≠0)
 (sol:∀j∈U,liftC D (P j) (Q j)=0∧liftH D (P j) (Q j)≠0)
 (sp:(∑v∈W,rootMultiplicity v (resultant47 D))+rebate≤D.ResY.natDegree)
 (R:L[X]) (zero:∀x∈W,R.rootMultiplicity x=0)
 (q:∀x,0<R.rootMultiplicity x→∀i:↥U,(μ (Q i)).rootMultiplicity x≤R.rootMultiplicity x)
 (vh:∀i:↥U,R^4∣form (h D) 4 (μ (P i)) (μ (Q i)))
 (det:∀i j:↥U,R∣μ (P i)*μ (Q j)-μ (Q i)*μ (P j)):
 ∃δ:ℕ,δ≤4*ix+2∧∀s:ℝ,
  let M:=∑i:↥U,((intake60 D (4*1048575+cost D+δ) W (P i) (Q i)+11*R.natDegree:ℕ):ℝ)
  2*s*(4*massV G m q₀+M)≤
    8*((e:ℝ)*G+m*J-m*e*(1048575+(ix:ℝ)))+4*(20*1048575+9*(cost D:ℝ)+20*ix+14-(rebate:ℝ))+
     ((∑v∈W,(capAt60 D v:ℝ))+121*R.natDegree)+s^2*(2*massV G m q₀+M+areaD (1048575+ix) q₀):=by
 obtain ⟨δ,v,de,an,prim,rn,res,view⟩:=Sphere47.Mirror51.mirror44 D ct ix
 let H:=4*1048575+cost D+δ
 let V:=(W∪R.roots.toFinset) ∪ Finset.univ.biUnion fun i:↥U=>(Push.form g m (μ (P i)) (μ (Q i))).roots.toFinset
 have inc (i:↥U):(Push.form g m (μ (P i)) (μ (Q i))).roots.toFinset⊆V:=
  fun x hx=>Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)
 have ws:W⊆V:=Finset.subset_union_left.trans Finset.subset_union_left
 have incR:R.roots.toFinset⊆V:=Finset.subset_union_right.trans Finset.subset_union_left
 let k:Option L→↥U→ℕ
  | none,i=>2*skyMass60 H (h D) (μ (P i)) (μ (Q i))
  | some x,i=>(if x∈W then bill60 D (P i) (Q i) x else 0)+11*R.rootMultiplicity x
 let b:Option L→ℝ
  | none=>4*((resultant v.f v.h 5 4).rootMultiplicity 0:ℝ)
  | some x=>(if x∈W then 4*(rootMultiplicity x (resultant47 D):ℝ)+capAt60 D x else 0)+121*R.rootMultiplicity x
 have both (x:Option L):fixes (1048575+ix) G J m e g A p₀ q₀ k x ∧
    covers (1048575+ix) G m g p₀ q₀ k x (b x):=by
  cases x with
  | none=>
   refine atSky60 (P:=fun i=>μ (P i)) (Q:=fun i=>μ (Q i)) NL v prim an rn view sh ct.hc.le eq ?_
    (by omega) k (fun i=>rfl)
   intro i
   have n:Q i≠0:=fun h=>sh.qn i (by simp[h])
   rw[image60 D _ _ n]
   exact Graph47.mapped (sol i i.property).2
  | some x=>
   by_cases hx:x∈W
   ·simp only[b,if_pos hx,zero x hx,Nat.cast_zero,mul_zero,add_zero]
    exact atFinite60 NL ct S kcap sh room eq x (qn _ hx) sol k (fun i=>by simp[k,hx,zero x hx])
   simp only[b,if_neg hx,zero_add]
   rcases Nat.eq_zero_or_pos (R.rootMultiplicity x) with z|pos
   ·rw[z,Nat.cast_zero,mul_zero]
    exact void60 NL ct sh room eq x k (fun i=>by simp[k,hx,z])
   refine sh.billShared64 NL ct.hc.le room (fun i=>(eq i).2) x _ (q x pos) ?_ ?_ k (fun i=>by simp[k,hx])
   ·intro i
    have ineq:form (h D) 4 (μ (P i)) (μ (Q i))≠0:=by
     have nz:Q i≠0:=by intro z;exact sh.qn i (by simp[z])
     rw[image60 D _ _ nz]
     exact Graph47.mapped (sol i i.property).2
    apply (le_rootMultiplicity_iff ineq).mpr
    rw[mul_comm 4,pow_mul]
    exact (pow_dvd_pow_of_dvd (pow_rootMultiplicity_dvd R x) 4).trans (vh i)
   intro i j
   exact (pow_rootMultiplicity_dvd R x).trans (det i j)
 have kb:massK V k=∑i:↥U,((intake60 D H W (P i) (Q i)+11*R.natDegree:ℕ):ℝ):=by
  rw[massK,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw[pooled64 ws R incR _ (fun x=>(bill60 D (P i) (Q i) x:ℝ)) 11 (by intro x;simp[k])]
  simp[intake60,k]
 have bb:(∑x∈places V,b x)≤4*(20*1048575+9*(cost D:ℝ)+20*ix+14-(rebate:ℝ))+((∑v∈W,(capAt60 D v:ℝ))+121*R.natDegree):=by
  rw[pooled64 ws R incR b (fun x=>4*(rootMultiplicity x (resultant47 D):ℝ)+capAt60 D x) 121
   (fun _=>rfl),Finset.sum_add_distrib,←Finset.mul_sum,←Nat.cast_sum]
  change 4*((resultant v.f v.h 5 4).rootMultiplicity 0:ℝ)+(_+_)+_≤_
  rw[←add_assoc _ (∑v∈W,(capAt60 D v:ℝ)) _]
  apply add_le_add_left
  rw[←add_assoc,←mul_add]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hsum:((resultant v.f v.h 5 4).rootMultiplicity 0:ℝ)+
   ((∑x∈W,rootMultiplicity x (resultant47 D):ℕ):ℝ)+(rebate:ℝ)≤20*1048575+9*(cost D:ℝ)+20*ix+14:=by
   exact_mod_cast (show rootMultiplicity 0 (resultant v.f v.h 5 4)+
    (∑x∈W,rootMultiplicity x (resultant47 D))+rebate≤20*1048575+9*cost D+20*ix+14 by omega)
  linarith only[hsum]
 refine ⟨δ,de,?_⟩
 intro s M
 have a:=sh.global_bill V inc k b s (fun x _=>(both x).1) (fun x _=>(both x).2)
 rw[kb,Nat.cast_add,Nat.cast_ofNat] at a
 rw[add_assoc (8*_)]
 apply le_trans a
 exact add_le_add_left (add_le_add_right bb _) _
end Crop51
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end
end UnitBlendBill60

section UnitBlendIntake60
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
open Jet49
open Darboux51.Sections51.Grove Darboux51.Sections51.Move51
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open B6407NativePlace Darboux51 FifthJet Darboux51.Sections51
open Twin.Cool.Link.Root
namespace Crop51
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Darboux51.Sections51.Mirror51
open Darboux51.Push
open Darboux51.Push.Blend
open B6430Wall1R
attribute [local irreducible] Ndom
local notation "μ" => mapRingHom ι
variable {U U₀:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss ℓ:ℕ}
variable (a:Graph47 D U P S r t u g ix loss)
/-- The agreement gap bounds the fee on the actual set of agreements. -/
theorem income65 (D:KerD45Data) (A:Finset I) (many:1477140≤ A.card)
 (cap:∀i,D.k i≤3) (gap:B6401FactorBound.G_val D.W_F D.k A<79501) :
 4*1477140+cost D≤(∑i∈A,unitFee60 D i)+316621+2*D.n3:=by
 have each (i:I) (hi:i∈A):
   1+(if D.k i=1 then 1 else 0)+3*(if D.k i=2 then 1 else 0)+
    5*(if 3≤D.k i then 1 else 0) ≤ unitFee60 D i+2*(if 3≤D.k i then 1 else 0)+(if D.k i=0 then 1 else 0):=by
  have:=cap i
  unfold unitFee60
  split_ifs<;>omega
 have h:=Finset.sum_le_sum each
 simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul,mul_one] at h
 simp only [Finset.sum_boole, Nat.cast_id] at h
 have h3:(A.filter fun i=>3≤D.k i).card≤D.n3:=by
  unfold KerD45Data.n3
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 unfold B6401FactorBound.G_val at gap
 have lo:=D.hWF_lo
 unfold B6407NativePlace.Fourth47.cost
 norm_num[wY] at lo gap ⊢
 omega

theorem plainIncome65 (D:KerD45Data) (F:Finset I) (T:K[X]) (ℓ:ℕ)
 (many:1477140≤(F \ (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Tloss47 D T):
 4*1477140+0≤(∑i∈F,unitFee60 D i)+4*(ℓ+Tloss47 D T)+2*D.n1:=by
 let V:=F \ (Finset.univ.filter fun i=>D.k i=0)
 have pay (i:I) (hi:i∈V):4≤unitFee60 D i+2*one D i:=by
  have ne:D.k i≠0:=fun e=>(Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
  unfold unitFee60 one flag
  split_ifs<;>omega
 have hi:∑i∈V,one D i≤D.n1:=by
  rw[←sums1]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
 have lb:(∑i∈V,unitFee60 D i)≤∑i∈F,unitFee60 D i:=
   Finset.sum_le_sum_of_subset Finset.sdiff_subset
 have h:=Finset.sum_le_sum pay
 rw[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul] at h
 change 1477140≤V.card+ℓ+Tloss47 D T at many
 omega

include a in
theorem intake_lower60 {j:K} (hj:j∈U) (δ:ℕ) {credit fee:ℕ}
 (many:4*1477140+credit≤(∑i∈fitsProjective47 D (P j) (S j*t) t,unitFee60 D i)+4*(ℓ+Tloss47 D t)+fee):
 2*(4*1048575+cost D)+4*1477140+credit+8*(S j*t).natDegree ≤
    intake60 D (4*1048575+cost D+δ) (Graph47.strip44 D r t) (P j) (S j*t)+
    2*(4*r.natDegree+u.natDegree+5*t.natDegree)+4*(ℓ+Tloss47 D t)+fee:=by
 let W:=Graph47.strip44 D r t
 let F:=fitsProjective47 D (P j) (S j*t) t
 let B (v:L):=if (μ (P j)).eval v=centre60 D v*(μ (S j*t)).eval v then feeAt60 D v else 0
 have inc:F.image x⊆W:=by
  intro v hv
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
  exact (a.strip_hit44 hj hi).1
 have p (i:I) (hi:i∈F):unitFee60 D i≤B (x i):=by
  have he:=(Finset.mem_filter.mp hi).2.2
  have hit:(μ (P j)).eval (x i)=centre60 D (x i)*(μ (S j*t)).eval (x i):=by
   rw[centre60,x_inj.extend_apply]
   change ((P j).map ι).eval (ι (BinaryIRSProfile.domain i))=ι (D.y i)*((S j*t).map ι).eval (ι (BinaryIRSProfile.domain i))
   rw[eval_map_apply,eval_map_apply,he,map_mul]
  rw[show B (x i)=unitFee60 D i by unfold B;rw[ite_eq_left hit,feeAt60,x_inj.extend_apply]]
 have s₁:(∑i∈F,B (x i))≤∑v∈W,B v:=by
  rw[←Finset.sum_image x_inj.injOn]
  exact Finset.sum_le_sum_of_subset inc
 have p₁:=Finset.sum_le_sum p
 change 4*1477140+credit≤(∑i∈F,unitFee60 D i)+4*(ℓ+Tloss47 D t)+fee at many
 have pay:4*1477140+credit≤(∑v∈W,B v)+4*(ℓ+Tloss47 D t)+fee:=by omega
 have deg:=natDegree_le_of_dvd a.gt a.tn
 have db:(∑v∈W,r51 D (P j) (S j*t) v)+(4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree)=
    (liftH D (P j) (S j*t)).natDegree:=a.strip_debit44 hj
 unfold intake60 skyMass60 bill60
 rw[image60 D (P j) (S j*t) (a.qn hj),coe_mapRingHom,natDegree_map,natDegree_map,
     Finset.sum_add_distrib,←Finset.mul_sum]
 unfold W B at pay
 rw[coe_mapRingHom] at pay
 unfold W at db
 omega
end Crop51
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end
end UnitBlendIntake60
