import ProximityPrize.SubmissionBinaryLower.G51Ledger
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCloseCost47
import ProximityPrize.SubmissionBinaryLower.GInput47
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

open B6407ScaledShearPullback (denominator)
open B6407Prefix.Sphere47 (Tloss47 Tloss47_n Tloss47_t)
set_option maxHeartbeats 42000000

open Fourth47 Fourth47.Family47 Fourth47.Family47.LinearJet.Pencil.Reduced.Roof47
def RateLaw51:Prop:=
  ∀ {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
    {A:NativeAlphaData s p q R T}
    {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
    (cut pole:K[X]),cut≠0→pole≠0→
    (∀data:A.TerminalData B r,ChargeSupport47 data cut pole)→NativeInputs A r→A.secondPhi B=0→
    1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤302400759+1195*(D.n3:ℤ)→
    1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤303738428+1142*(D.n3:ℤ)→
    ¬terminalPrices (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)→
    Rates51 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)
      cut.natDegree pole.natDegree (rebate49 D cut pole)

theorem nativeRateLaw51 : RateLaw51:=by
  intro D s p q r R T A B cut pole cn pn moved input zero short tight no
  exact ((terminal_move_reduction47 cut pole cn pn moved input zero short tight).resolve_left no).2.1

theorem move_core_cap48 (prices:RateLaw51) (cut T₀ U:K[X]) (cn:cut≠0) (tn:T₀≠0) (un:U≠0)
    (input:NativeInputs A r)
    (short39:1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤302400759+1195*(D.n3:ℤ))
    (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤303738428+1142*(D.n3:ℤ))
    (bad:¬CrossObjective6430 D) (zero:A.secondPhi B=0) (moved:∀data:A.TerminalData B r,ChargeSupport47 data cut (T₀^2*U))
    (ix sl : ℕ) (e:JetRoof48 D ix) (si:sl ≤ ix) (es:sl=HeightSlack47 D ix)
    (ht : (denominator (D.gj 2)).natDegree+4*T₀.natDegree ≤ (D.gj 2).natDegree)
    (ha : (D.gj 2).natDegree+4*ix+sl+5242874≤ D.W_F)
    (hb : (D.gj 1).natDegree+2*ix+sl+2+5242874≤2097152+D.W_F)
    (hm : spatialDegree (nativeDeterminantValue p q r)+4*(ix:ℤ)+(sl:ℤ)+5≤2*((D.W_F:ℤ)-5242874))
    (tail : 1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
     1109437*(D.n3:ℤ)-74473*((denominator (D.gj 2)).natDegree:ℤ)+
     23848*(B6407H16Total.nativeExceptional D:ℤ) < 280020000000)
    :
    GLedger51 D T₀ cut.natDegree U.natDegree ix cut U := by
  have no : ¬ terminalPrices (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree : ℚ) := by
    intro obj
    apply bad
    unfold terminalPrices directObjective leadingObjective evenObjective47 at obj
    simp only [terminalCoordinates] at obj
    unfold CrossObjective6430
    rcases obj with h₁ | h₂ | h₃
    · left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₁ ⊢
      linarith only [h₁]
    · right; left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₂ ⊢
      linarith only [h₂]
    · right; right; right; right; right; right; right; right; right; right
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₃ ⊢
      linarith only [h₃]

  obtain ⟨cor,_,proof⟩ := (terminal_move_reduction47 cut (T₀^2*U) cn (mul_ne_zero (pow_ne_zero _ tn) un) moved input zero short39 tight42).resolve_left no
  have pr:=prices cut (T₀^2*U) cn (mul_ne_zero (pow_ne_zero _ tn) un) moved input zero short39 tight42 no
  rw [natDegree_mul (pow_ne_zero _ tn) un,natDegree_pow] at pr
  push_cast at pr
  have cheap : evenObjective47 (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree : ℚ) < 279757 :=
    lt_of_not_ge (fun g => no (Or.inr (Or.inr g)))
  obtain ⟨data⟩ := A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
    input.Tn zero input.norm input.width
  have rows := native_degree_rows data input
  have hz := reduced_leading_coordinate (A := A) (B := B) (r := r)
  have hshort : let x := terminalCoordinates A B r
                1000*x 1+1310*(2*x 4+x 5) ≤ 302400759+1195*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr short39
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have htight : let x := terminalCoordinates A B r
                1000*x 1+1317*(x 4+x 5) ≤ 303738428+1142*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr tight42
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c

  rw [natDegree_mul (pow_ne_zero _ tn) un,natDegree_pow] at proof
  push_cast at proof
  have core:Core48 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ):=
    ⟨rows,hz,hshort,htight,cor,cheap,lt_of_not_ge (fun h=>no (Or.inr (Or.inl h))),
      lt_of_not_ge (fun h=>no (Or.inl h))⟩
  have ta:Core48.tail (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree:ℚ) (B6407H16Total.nativeExceptional D):=by
    refine ⟨by positivity,?_⟩
    have c := Int.cast_lt (R:=ℚ).mpr tail
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have mv:Move48 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)
      (B6407H16Total.nativeExceptional D) cut.natDegree T₀.natDegree U.natDegree ix sl (rebate49 D cut (T₀^2*U)):=
    ⟨core,ta,native_roof_rows48 e data input,by positivity,by positivity,by positivity,
      by positivity,by exact_mod_cast si,
      by simp only [terminalCoordinates];exact_mod_cast ht,
      by simp only [terminalCoordinates];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr ha;push_cast at xx;linarith only [xx],
      by simp only [terminalCoordinates];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr hb;push_cast at xx;linarith only [xx],
      by simp only [terminalCoordinates];have xx:=Int.cast_le (R:=ℚ) |>.mpr hm;push_cast at xx ⊢;exact xx,
      by positivity,proof⟩
  rw [es] at mv
  exact Move48.ledger51 (by simp [terminalCoordinates]) (by simp [terminalCoordinates]) (by simp [terminalCoordinates]) (by simp [terminalCoordinates]) mv pr rfl rfl tn

set_option maxHeartbeats 80000000 in
theorem paidLayer6451 {x:ℕ→ℚ} {z back:ℚ} (base:Core48 x z) (bn:0≤back)
    (ar:(wall1RowI x ∧ lossE x ∧ GrowsMove49 0 0 back (x 14) ((x 18 - x 19)/2) (x 10) (x 17+x 15 - x 19)
      (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)) ∨
    (wall1RowIII x ∧ lossEven72 x ∧ EvenRows49 x z 0 0 ∧ EvenExtra50 x z 0 0 back)):
    8*(325223020740072-1085524375*x 1-3104700318*x 4-1214000000*x 5+
      1302626789*x 6+7000000*(x 4+x 5+x 6)+8451200000*320)+1308960000*x 4≤8*(2770000000000+17766125*back):=by
  obtain ⟨row,hz,short39,tight42,cor,op1,op2,op3⟩:=base
  unfold evenObjective47 at op1
  unfold leadingObjective at op2
  unfold directObjective at op3
  have disj:=cut_disjunction row
  obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate16 at p16
  unfold terminalSmall.Predicate17 at p17
  unfold sRow qDegree at s
  unfold wall1Correction qDegree uDegree yDegree at cor
  rcases ar with ⟨ri,le,ar⟩|⟨ri,le,ar,new⟩
  · unfold wall1RowI qDegree uDegree yDegree at ri
    unfold lossE at le
    rcases disj with cc | ⟨c,p,bb⟩
    · cases ar
      case pe hh=> cases hh <;> linarith
      all_goals linarith
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      cases ar
      case pe hh=> cases hh <;> linarith
      all_goals linarith
  unfold EvenExtra50 EvenRow50 qDegree uDegree yDegree at new
  unfold wall1RowIII qDegree uDegree yDegree at ri
  unfold lossEven72 qDegree uDegree yDegree at le
  rcases disj with cc | ⟨c,p,bb⟩
  · cases ar <;> simp only [EvenRow49,qDegree,uDegree,yDegree] at * <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    cases ar <;> simp only [EvenRow49,qDegree,uDegree,yDegree] at * <;> linarith

theorem g_refund6451 (unpaid:GInput47 s):
    8*(325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1214000000*(D.n1:ℤ)+
      1302626789*(D.n3:ℤ)+7000000*((D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+8451200000*320)+1308960000*(D.n0:ℤ)≤8*(2770000000000+17766125*(back49 D 1 1 1:ℤ)):=by
  obtain ⟨p,q,r,R,T,A,B,input,zero,core,_⟩:=unpaid.rows6451
  obtain ⟨_,_,_,_,_,_,_,_,_,_,sh,tg,_⟩:=unpaid
  have no:¬terminalPrices (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ):=by
    unfold terminalPrices
    exact not_or.mpr ⟨not_le.mpr core.op3,not_or.mpr ⟨not_le.mpr core.op2,not_le.mpr core.op1⟩⟩
  obtain ⟨_,_,ar⟩:=(terminal_move_reduction47 1 1 one_ne_zero one_ne_zero
    (fun data=>freeSupport48 data) input zero sh tg).resolve_left no
  simp only [natDegree_one,Nat.cast_zero] at ar
  have h:=paidLayer6451 core (Nat.cast_nonneg (α:=ℚ) (rebate49 D 1 1)) ar
  simp only [terminalCoordinates] at h
  rw [show back49 D 1 1 1=rebate49 D 1 1 by simp [back49]]
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast at h ⊢
  linarith only [h]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
