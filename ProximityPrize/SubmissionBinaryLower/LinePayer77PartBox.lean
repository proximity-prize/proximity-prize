import ProximityPrize.SubmissionBinaryLower.G2Ledger77PartLines
import ProximityPrize.SubmissionBinaryLower.FieldGate60
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Line77
open Polynomial ug2 ucb udo ubi ucV ucT.Weighted BCHKSSubstitutionVanish
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
structure Plan where
 cut:ℕ
 cl:ℕ
 m:ℕ
 T:ℕ
 d:ℕ
 gap:ℕ
 b:ℕ
 head:ℕ
 one:CapWitness
 two:CapWitness
namespace Plan
variable (c : Plan)
def budget:=2*c.b*1476740+c.gap
def weight (w:ℕ):=2*((w-c.cut)/5)
def tri (w:ℕ):ℚ:=3*((c.T:ℚ)+1)*w*(w+1)-((w:ℚ)-1)*w*(w+1)
def rate:ℚ:=3*((c.T:ℚ)+1)*8002
def saving (w:ℕ):ℚ:=c.rate*w^2-50000*c.tri (c.weight w)
def cost (F n m v j:ℚ):ℚ:=
 c.rate*F-c.saving 70500*(2097152-n-m-v)-c.saving 100000*v -
  c.saving 40500*(m-j)+50000*(c.tri c.cl*n+c.tri 40000*j)
def divisor:ℚ:=((c.d:ℚ)+1)*(6*((c.T:ℚ)+1)-3*c.d)-3*c.m*(c.m+1)
def fixed:ℚ:=
 -1048575*((c.m:ℚ)-1)*c.m*(c.m+1)-((c.d:ℚ)+1)*1048575*c.d*(2*c.d+1)
  +3*(c.d:ℚ)*(c.d+1)*1048575*(c.T+1)
def den:=50000*c.divisor
def total (cost0 r k:ℚ):=cost0+50000*(3*(c.m:ℚ)*(c.m+1)*(c.T*r+c.d*k)+c.fixed)
def amount (F n m v j r t ix:ℚ):=c.total (c.cost F n m v j) r (r+t+ix)
def buy (F n m v j r t ix l g yy E:ℚ):=
 Ledger77.Purchase n m j l g (E-c.cut*yy) c.den (c.amount F n m v j r t ix)
  c.cl c.m c.head c.budget
structure Valid : Prop where
 small:c.d<=c.T
 lower:40000<=c.T
 upper:c.T<=400000000
 div:0 < c.den
 base:1048575*c.m*c.den<=50000*c.fixed
 cutLo:5000<=c.cut
 cutHi:c.cut<=14000
 multiple:5 ∣ c.cut
 clHead:c.cl+c.head=2*c.b
 funding:c.weight 70500=2*c.b
 single:c.weight 40500+12000=2*c.b
 lo:2*(40500-(c.cut:ℚ))<=5*c.cl
 hi:40*(5*(c.cl:ℚ)-2*(40500-c.cut))<=27*(80000-5*c.m)
 cap1:uhe.allowance c.b c.d c.budget c.gap 1 c.T 0x3f8f6dbbe9541f00 c.one=true
 cap2:uhe.allowance c.b c.d c.budget c.gap 2 (2*c.T) (2*0x3f8f6dbbe9541f00) c.two=true
variable {c}
def box (h:c.Valid) (cost0 r k:ℕ):Box:=
 ⟨1048575,cost0,c.d,c.T,h.small⟩
theorem columns (b:Box) :
 (b.d+1)*(6*(b.W+1)*(b.T+1)+b.w*b.d*(2*b.d+1))<=
 6*Fintype.card (Col b)+3*b.d*(b.d+1)*((b.W+1)+b.w*(b.T+1)):=by
 have step (W T w i:ℕ) (h:i<=T) :
  W*T+w*i*i<=(W-w*i)*(T-i)+i*(W+w*T):=by
  have le:=Nat.mul_le_mul_right (T-i) (show W<=W-w*i+w*i by omega)
  have f (u:ℕ):u*(T-i)+u*i=u*T:=by rw [<- mul_add,Nat.sub_add_cancel h]
  nlinarith only [le,f W,f (w*i)]
 have sum (W T w d:ℕ) (h:d<=T) :
  (d+1)*(6*W*T+w*d*(2*d+1))<=
  6*(∑ i ∈ Finset.range (d+1),(W-w*i)*(T-i))+3*d*(d+1)*(W+w*T):=by
  induction d with
  | zero => simp;exact le_of_eq (by ring)
  | succ d ih =>
   rw [Finset.sum_range_succ]
   nlinarith only [ih (Nat.le_of_succ_le h),step W T w (d+1) h]
 simp only [Col,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 rw [Fin.sum_univ_eq_sum_range (fun i => (b.W+1-b.w*i)*(b.T+1-i))]
 exact sum _ _ _ _ (b.h.trans (Nat.le_succ _))
theorem dimension {cost0:ℚ} {A r k:ℕ} (h:c.Valid)
 (cost:50000*(6*(A:ℚ))<=cost0) :
 ∃ W:ℕ,c.den*W ≤ c.total cost0 r k/\
  A+Fintype.card (we8 c.m (W+c.T*r+c.d*k) 1048575) < Fintype.card (Col (box h W r k)):=by
 have motion:0<=3*(c.m:ℚ)*(c.m+1)*(c.T*(r:ℚ)+c.d*(k:ℚ)):=by positivity
 have lower:(1048575:ℚ)*c.m<=c.total cost0 r k / c.den:=by
  apply (le_div_iff₀ h.div).mpr
  unfold total
  have x0:0<=cost0:=le_trans (by positivity) cost
  linear_combination h.base+x0+50000*motion
 let W:ℕ:=⌊c.total cost0 r k / c.den⌋₊
 have hw:1048575*c.m<=W:=Nat.le_floor (by push_cast;exact lower)
 have nx:=le_trans (by positivity) lower
 have lo:=(le_div_iff₀ h.div).mp (Nat.floor_le nx)
 have hi:=(div_lt_iff₀ h.div).mp (Nat.lt_floor_add_one (c.total cost0 r k/c.den))
 refine ⟨W,by rw [mul_comm];exact lo,?_⟩
 have mm:=u2u c.m (W+c.T*r+c.d*k) 1048575 (by omega)
 have eq:=(Nat.cast_inj (R:=ℚ)).mpr mm
 have col:=Nat.cast_le (α:=ℚ) |>.mpr (columns (box h W r k))
 have cut:((W:ℚ)+1)*c.den > c.total cost0 r k:=hi
 rw [show 1048575*(c.m-1)*c.m*(c.m+1)=1048575*((c.m-1)*c.m)*(c.m+1) by ring] at eq
 have prod:(((c.m-1)*c.m:ℕ):ℚ)=((c.m:ℚ)-1)*c.m:=by
  by_cases hz:c.m=0
  ·simp [hz]
  rw [Nat.cast_mul,Nat.cast_sub (by omega:1<=c.m)]
  norm_num
 rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,prod] at eq
 push_cast at eq
 simp only [box] at col ⊢
 push_cast at col
 unfold den divisor total fixed at cut
 apply (Nat.cast_lt (α:=ℚ)).mp
 rw [Nat.cast_add]
 linear_combination (cost+cut+50000*eq+50000*col)/300000
theorem deficit {q:ℕ} {u₀ u₁ : I->K} {E:Finset K}
 {P:K->K[X]} {Az:K->Finset I} {Q:K[X][X][X]} {z0 z1:Finset I}
 {W:ℕ} (h:c.Valid) (hq:q=1\/q=2)
 (room:W+c.head*z0.card+12000*z1.card<=c.budget)
 (qn:Q ≠ 0) (qd:Q.natDegree<=c.d)
 (ht : ∀ j i,((Q.coeff j).coeff i).natDegree ≤ q*c.T)
 (wt:ubm Q ubl.wY ≤ W) (van : ∀ z ∈ E,triEval Q z (P z)=0)
 (marks : ∀ i,2*c.b ≤ lineOrd Q (BinaryIRSProfile.domain i) (ubx.linePow u₀ u₁ q i) +
  (if i ∈ z0 then c.head else 0)+(if i ∈ z1 then 12000 else 0)) :
 FamilyPayment u₀ u₁ q E P Az (0x3f8f6dbbef4a0000*q):=by
 have cap:uhe.allowance c.b c.d c.budget c.gap q (q*c.T) (0x3f8f6dbbe9541f00*q)
  (if q=1 then c.one else c.two)=true:=by
  rcases hq with rfl|rfl
  ·simpa using h.cap1
  simpa only [if_neg (by decide:(2:ℕ) ≠ 1),Nat.mul_comm 0x3f8f6dbbe9541f00] using h.cap2
 have ticket:SliceTicket u₀ u₁ q E P Az (0x3f8f6dbbe9541f00*q):=by
  refine SliceTicket.lineOrder Q c.b c.d (q*c.T) c.budget c.gap _ cap qn qd ht
   (wt.trans (by omega)) van ?_
  intro z _
  have refund (n:ℕ) (zz:Finset I):(∑ i ∈ Az z,if i ∈ zz then n else 0)<=n*zz.card:=by
   rw [<- Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
   exact Nat.mul_le_mul_left n (Finset.card_le_card fun i hi => (Finset.mem_filter.mp hi).2)
  have a:=Finset.sum_le_sum (s:=Az z) fun i _ => marks i
  rw [Finset.sum_const,smul_eq_mul,mul_comm,Finset.sum_add_distrib,Finset.sum_add_distrib] at a
  have b:=refund c.head z0
  have d:=refund 12000 z1
  unfold budget at room
  rw [<- Nat.cast_sum,mul_sub]
  unfold ubx.A
  rw [sub_add_sub_comm,sub_le_iff_le_add]
  norm_cast
  omega
 refine ⟨∅,1,fun _ => E,fun _ => 0x3f8f6dbbe9541f00*q,fun _ => Finset.Subset.refl _,?_,
  fun _ => ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw [Fin.sum_univ_one,Finset.card_empty]
 omega
end Plan
end ProximityPrize.SubmissionBinaryLower.Line77
end
