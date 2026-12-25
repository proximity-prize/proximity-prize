import ProximityPrize.SubmissionBinaryLower.BlendFinite60
set_option linter.all false
set_option Elab.async false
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
