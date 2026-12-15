import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveGlobal47
import ProximityPrize.SubmissionBinaryLower.GInput47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthExpMiss47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthAbFibre47
set_option Elab.async false

section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
section
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

namespace Pencil
variable {j} (p : j.Pencil)

open AlphaTerminalLog6430 AlphaTerminalLog6430.Motion47

local notation "L₀" => AlgebraicClosure K
open B6430Wall1R
variable {p} {z y:K} {m n:K[X]}

private theorem step1 (a b w i:ℕ)
    (ha:a+4*i+5242874≤ w) (hb:b+2*i+2+5242874≤2097152+w) :
    let sl:=min i (min (w-(a+4*i+5242874)) (2097152+w-(b+2*i+2+5242874)))
    a+4*i+sl+5242874≤ w ∧ b+2*i+sl+2+5242874≤2097152+w := by
  dsimp only
  omega

private theorem step2 {a b c i l n:ℕ} (h:2*(a+b+i)+c≤1266) (u:l≤ n) (v:n≤7152) : a+b+c+i+l≤9000 := by omega

private theorem span2 {a b c i l n:ℕ} (h:2*(a+b+i)+c≤1266) (u:l≤ n) (v:n≤7152) : 3*(a+b+i)+2*l≤20000 := by omega

theorem Spec47.move_loss_budget47 {s:KerD45Syzygy D} {wR:f.Rich}
    (b:Reduced.Equiv.Agree wR y s) (h:GInput47 s) (g:p.Good y)
    (a:p.Spec47 z m) (flat:p.d z y=0) (c:IsCoprime (p.r y) (p.wj47 z m))
    {T₀ U V:K[X]} (tp:TInput47 D T₀) (cp:IsCoprime (p.r y) T₀)
    (hu:j.h y=U*V) (cv:IsCoprime (p.r y) V) (du:U∣p.r y^84333)
    (ix:ℕ)
    (ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F)
    (hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F)
    (tail : 1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
     1109437*(D.n3:ℤ)-74473*((denominator (D.gj 2)).natDegree:ℤ)+
     23848*(B6407H16Total.nativeExceptional D:ℤ) < 277548000000)
    (loss:ℕ) (lm:loss≤ D.n0)
    (gate : (D.n0≤680 ∧ 100000*((D.W_F:ℤ)-5242874)+211665*(D.n0:ℤ)+130422*(D.n1:ℤ)+295459*(loss:ℤ) ≤29987053000+119748*(D.n3:ℤ))
      ∨ (680≤ D.n0 ∧ 100000*((D.W_F:ℤ)-5242874)+227771*(D.n0:ℤ)+130566*(D.n1:ℤ)+241563*(loss:ℤ) ≤29989006000+119716*(D.n3:ℤ))) :
    ProjectiveLoss47 D (p.r y).natDegree T₀.natDegree U.natDegree ix loss := by
  obtain ⟨u,v,w,R,T,A,B,input,sh,tg,bad,zero,⟨data⟩⟩:=move_fit47 h
  have un:U≠0:=left_ne_zero_of_mul (show U*V≠0 from hu ▸ j.hn y g.mem)
  have moved (d:A.TerminalData B w) : ChargeSupport47 d (p.r y) (T₀^2*U) := by
    apply a.support47 b input d g flat c tp.tn cp hu cv du
    intro x h kind site pr hx
    exact tp.price d input.p0 input.bn input.qn input.p2 input.q2 input.r2 x h kind site pr
  obtain ⟨_,_,a0,b0,e,_⟩:=tp.charges
  have ht:=move_core47 (D:=D) (T₀:=T₀) ⟨a0,e⟩
  let sl:=HeightSlack47 D ix
  obtain ⟨la,lb⟩:=step1 _ _ _ _ ha hb
  have det:=det_cap input data ix sl la lb
  obtain ⟨sz,ok⟩:=move_loss_cap47 _ _ _ g.rn tp.tn un input sh tg bad zero moved
    ix sl ht la lb det tail loss lm gate
  exact ⟨step2 sz lm ((Nat.le_add_right _ _).trans h.bound.2.1),span2 sz lm ((Nat.le_add_right _ _).trans h.bound.2.1),ha,hb,ok⟩

end Pencil

end LinearJet
end

end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end

section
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
set_option maxHeartbeats 42000000

section
theorem g_layer1_47 {x : ℕ → ℚ} {z : ℚ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6)
    (ri : wall1RowI x) (cor : wall1Correction x) (le : lossE x)
    (ar : Grows45 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
      (x 4 + x 5) (x 5) (x 6))
    (cheap : evenObjective47 x z < 277188) (ee : ℚ) (en : 0≤ ee)
    (tail : 1000000*x 1+2417031*x 4+1208394*x 5-1109437*x 6-74473*z+23848*ee < 277548000000)
    (loss:ℚ) (ln:0≤ loss) (lm:1*loss≤ x 4)
    (gate : (x 4≤680 ∧ 100000*x 1+211665*x 4+130422*x 5+295459*loss ≤29987053000+119748*x 6)
      ∨ (680≤ x 4 ∧ 100000*x 1+227771*x 4+130566*x 5+241563*loss ≤29989006000+119716*x 6)) :
    325223020740072-1085524375*x 1-3104700318*x 4-1065256734*x 5+
      1302626789*x 6+7000000*(ee+x 4+x 5+x 6)+8451200000*loss ≤ 5100000000000 := by
  unfold evenObjective47 at cheap
  have disj := cut_disjunction row
  obtain ⟨n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, _, _, _, s⟩ := row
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
  have r : 524288+4*x 6-x 14-x 10-3*(x 4+x 5) ≤ 0 := by linarith only [s, p14, n1]
  have hzt : z ≤ x 1 := hz.trans p9
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold wall1Correction qDegree uDegree yDegree at cor
  unfold lossE at le
  rcases disj with cc | ⟨c, p, bb⟩
  · rcases gate with ⟨g0,g1⟩|⟨g0,g1⟩ <;> cases ar <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    rcases gate with ⟨g0,g1⟩|⟨g0,g1⟩ <;> cases ar <;> linarith

theorem g_layer_cap1_47 (unpaid : GInput47 s)
    (tail : 1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
     1109437*(D.n3:ℤ)-74473*((denominator (D.gj 2)).natDegree:ℤ)+
     23848*(B6407H16Total.nativeExceptional D:ℤ) < 277548000000)
    (loss:ℕ) (lm:1*loss≤ D.n0)
    (gate : (D.n0≤680 ∧ 100000*((D.W_F:ℤ)-5242874)+211665*(D.n0:ℤ)+130422*(D.n1:ℤ)+295459*(loss:ℤ) ≤29987053000+119748*(D.n3:ℤ))
      ∨ (680≤ D.n0 ∧ 100000*((D.W_F:ℤ)-5242874)+227771*(D.n0:ℤ)+130566*(D.n1:ℤ)+241563*(loss:ℤ) ≤29989006000+119716*(D.n3:ℤ))) :
    325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
      1302626789*(D.n3:ℤ)+7000000*((B6407H16Total.nativeExceptional D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+8451200000*(loss:ℤ) ≤ 5100000000000 := by
  obtain ⟨p,q,r,R,T,A,B,input,On,pgate,short39,tight42,bad⟩:=unpaid
  by_cases zero : A.secondPhi B = 0
  swap
  · exfalso
    apply bad
    have hComp := native_companion_bound6430 s input.p0 p q r input.qn input.p2 input.q2 input.r2
      On R T input.Tn input.norm A B zero input.width pgate short39 input.cap input.primitive
    unfold CrossObjective6430
    exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
      (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))))) hComp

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
    · right; right; right; right; right; right; right; right
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₃ ⊢
      linarith only [h₃]

  obtain ⟨ri,cor,le,proof⟩ := (terminal_leading_reduction47 input zero short39 tight42).resolve_left no
  have cheap : evenObjective47 (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree : ℚ) < 277188 :=
    lt_of_not_ge (fun g => no (Or.inr (Or.inr g)))
  obtain ⟨data⟩ := A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
    input.Tn zero input.norm input.width
  have rows := native_degree_rows data input
  have hz := reduced_leading_coordinate (A := A) (B := B) (r := r)
  have hshort : let x := terminalCoordinates A B r
                1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr short39
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have htight : let x := terminalCoordinates A B r
                1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr tight42
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c

  have d := g_layer1_47 rows hz hshort htight ri cor le proof cheap
    (B6407H16Total.nativeExceptional D) (by positivity) (by
      have c := Int.cast_lt (R:=ℚ).mpr tail
      simp only [terminalCoordinates]
      push_cast at c ⊢
      exact c)
    loss (by positivity) (by simp only [terminalCoordinates];exact_mod_cast lm) (by
      simp only [terminalCoordinates]
      rcases gate with ⟨l,h⟩|⟨l,h⟩
      · have d:=Int.cast_le (R:=ℚ) |>.mpr h
        left
        refine ⟨by exact_mod_cast l,?_⟩
        push_cast at d ⊢
        exact d
      · have d:=Int.cast_le (R:=ℚ) |>.mpr h
        right
        refine ⟨by exact_mod_cast l,?_⟩
        push_cast at d ⊢
        exact d)
  have dd:=d
  apply (Int.cast_le (R:=ℚ)).mp
  simp only [terminalCoordinates] at dd
  push_cast at dd ⊢
  exact dd
end
section
theorem g_layer2_47 {x : ℕ → ℚ} {z : ℚ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6)
    (ri : wall1RowI x) (cor : wall1Correction x) (le : lossE x)
    (ar : Grows45 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
      (x 4 + x 5) (x 5) (x 6))
    (cheap : evenObjective47 x z < 277188) (ee : ℚ) (en : 0≤ ee)
    (tail : 1000000*x 1+2417031*x 4+1208394*x 5-1109437*x 6-74473*z+23848*ee < 277548000000)
    (loss:ℚ) (ln:0≤ loss) (lm:2*loss≤ x 4)
    (gate : (x 4≤680 ∧ 100000*x 1+211665*x 4+130422*x 5+295459*loss ≤29987053000+119748*x 6)
      ∨ (680≤ x 4 ∧ 100000*x 1+227771*x 4+130566*x 5+241563*loss ≤29989006000+119716*x 6)) :
    325223020740072-1085524375*x 1-3104700318*x 4-1065256734*x 5+
      1302626789*x 6+7000000*(ee+x 4+x 5+x 6)+8451200000*loss ≤ 5010000000000 := by
  unfold evenObjective47 at cheap
  have disj := cut_disjunction row
  obtain ⟨n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, _, _, _, s⟩ := row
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
  have r : 524288+4*x 6-x 14-x 10-3*(x 4+x 5) ≤ 0 := by linarith only [s, p14, n1]
  have hzt : z ≤ x 1 := hz.trans p9
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold wall1Correction qDegree uDegree yDegree at cor
  unfold lossE at le
  rcases disj with cc | ⟨c, p, bb⟩
  · rcases gate with ⟨g0,g1⟩|⟨g0,g1⟩ <;> cases ar <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    rcases gate with ⟨g0,g1⟩|⟨g0,g1⟩ <;> cases ar <;> linarith

theorem g_layer_cap2_47 (unpaid : GInput47 s)
    (tail : 1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
     1109437*(D.n3:ℤ)-74473*((denominator (D.gj 2)).natDegree:ℤ)+
     23848*(B6407H16Total.nativeExceptional D:ℤ) < 277548000000)
    (loss:ℕ) (lm:2*loss≤ D.n0)
    (gate : (D.n0≤680 ∧ 100000*((D.W_F:ℤ)-5242874)+211665*(D.n0:ℤ)+130422*(D.n1:ℤ)+295459*(loss:ℤ) ≤29987053000+119748*(D.n3:ℤ))
      ∨ (680≤ D.n0 ∧ 100000*((D.W_F:ℤ)-5242874)+227771*(D.n0:ℤ)+130566*(D.n1:ℤ)+241563*(loss:ℤ) ≤29989006000+119716*(D.n3:ℤ))) :
    325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
      1302626789*(D.n3:ℤ)+7000000*((B6407H16Total.nativeExceptional D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+8451200000*(loss:ℤ) ≤ 5010000000000 := by
  obtain ⟨p,q,r,R,T,A,B,input,On,pgate,short39,tight42,bad⟩:=unpaid
  by_cases zero : A.secondPhi B = 0
  swap
  · exfalso
    apply bad
    have hComp := native_companion_bound6430 s input.p0 p q r input.qn input.p2 input.q2 input.r2
      On R T input.Tn input.norm A B zero input.width pgate short39 input.cap input.primitive
    unfold CrossObjective6430
    exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
      (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))))) hComp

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
    · right; right; right; right; right; right; right; right
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₃ ⊢
      linarith only [h₃]

  obtain ⟨ri,cor,le,proof⟩ := (terminal_leading_reduction47 input zero short39 tight42).resolve_left no
  have cheap : evenObjective47 (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree : ℚ) < 277188 :=
    lt_of_not_ge (fun g => no (Or.inr (Or.inr g)))
  obtain ⟨data⟩ := A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
    input.Tn zero input.norm input.width
  have rows := native_degree_rows data input
  have hz := reduced_leading_coordinate (A := A) (B := B) (r := r)
  have hshort : let x := terminalCoordinates A B r
                1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr short39
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have htight : let x := terminalCoordinates A B r
                1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr tight42
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c

  have d := g_layer2_47 rows hz hshort htight ri cor le proof cheap
    (B6407H16Total.nativeExceptional D) (by positivity) (by
      have c := Int.cast_lt (R:=ℚ).mpr tail
      simp only [terminalCoordinates]
      push_cast at c ⊢
      exact c)
    loss (by positivity) (by simp only [terminalCoordinates];exact_mod_cast lm) (by
      simp only [terminalCoordinates]
      rcases gate with ⟨l,h⟩|⟨l,h⟩
      · have d:=Int.cast_le (R:=ℚ) |>.mpr h
        left
        refine ⟨by exact_mod_cast l,?_⟩
        push_cast at d ⊢
        exact d
      · have d:=Int.cast_le (R:=ℚ) |>.mpr h
        right
        refine ⟨by exact_mod_cast l,?_⟩
        push_cast at d ⊢
        exact d)
  have dd:=d
  apply (Int.cast_le (R:=ℚ)).mp
  simp only [terminalCoordinates] at dd
  push_cast at dd ⊢
  exact dd
end
section
theorem g_layer3_47 {x : ℕ → ℚ} {z : ℚ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6)
    (ri : wall1RowI x) (cor : wall1Correction x) (le : lossE x)
    (ar : Grows45 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
      (x 4 + x 5) (x 5) (x 6))
    (cheap : evenObjective47 x z < 277188) (ee : ℚ) (en : 0≤ ee)
    (tail : 1000000*x 1+2417031*x 4+1208394*x 5-1109437*x 6-74473*z+23848*ee < 277548000000)
    (loss:ℚ) (ln:0≤ loss) (lm:3*loss≤ x 4)
    (gate : (x 4≤680 ∧ 100000*x 1+211665*x 4+130422*x 5+295459*loss ≤29987053000+119748*x 6)
      ∨ (680≤ x 4 ∧ 100000*x 1+227771*x 4+130566*x 5+241563*loss ≤29989006000+119716*x 6)) :
    325223020740072-1085524375*x 1-3104700318*x 4-1065256734*x 5+
      1302626789*x 6+7000000*(ee+x 4+x 5+x 6)+8451200000*loss ≤ 4860000000000 := by
  unfold evenObjective47 at cheap
  have disj := cut_disjunction row
  obtain ⟨n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, _, _, _, s⟩ := row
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
  have r : 524288+4*x 6-x 14-x 10-3*(x 4+x 5) ≤ 0 := by linarith only [s, p14, n1]
  have hzt : z ≤ x 1 := hz.trans p9
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold wall1Correction qDegree uDegree yDegree at cor
  unfold lossE at le
  rcases disj with cc | ⟨c, p, bb⟩
  · rcases gate with ⟨g0,g1⟩|⟨g0,g1⟩ <;> cases ar <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    rcases gate with ⟨g0,g1⟩|⟨g0,g1⟩ <;> cases ar <;> linarith

theorem g_layer_cap3_47 (unpaid : GInput47 s)
    (tail : 1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
     1109437*(D.n3:ℤ)-74473*((denominator (D.gj 2)).natDegree:ℤ)+
     23848*(B6407H16Total.nativeExceptional D:ℤ) < 277548000000)
    (loss:ℕ) (lm:3*loss≤ D.n0)
    (gate : (D.n0≤680 ∧ 100000*((D.W_F:ℤ)-5242874)+211665*(D.n0:ℤ)+130422*(D.n1:ℤ)+295459*(loss:ℤ) ≤29987053000+119748*(D.n3:ℤ))
      ∨ (680≤ D.n0 ∧ 100000*((D.W_F:ℤ)-5242874)+227771*(D.n0:ℤ)+130566*(D.n1:ℤ)+241563*(loss:ℤ) ≤29989006000+119716*(D.n3:ℤ))) :
    325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
      1302626789*(D.n3:ℤ)+7000000*((B6407H16Total.nativeExceptional D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+8451200000*(loss:ℤ) ≤ 4860000000000 := by
  obtain ⟨p,q,r,R,T,A,B,input,On,pgate,short39,tight42,bad⟩:=unpaid
  by_cases zero : A.secondPhi B = 0
  swap
  · exfalso
    apply bad
    have hComp := native_companion_bound6430 s input.p0 p q r input.qn input.p2 input.q2 input.r2
      On R T input.Tn input.norm A B zero input.width pgate short39 input.cap input.primitive
    unfold CrossObjective6430
    exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
      (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))))) hComp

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
    · right; right; right; right; right; right; right; right
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₃ ⊢
      linarith only [h₃]

  obtain ⟨ri,cor,le,proof⟩ := (terminal_leading_reduction47 input zero short39 tight42).resolve_left no
  have cheap : evenObjective47 (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree : ℚ) < 277188 :=
    lt_of_not_ge (fun g => no (Or.inr (Or.inr g)))
  obtain ⟨data⟩ := A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
    input.Tn zero input.norm input.width
  have rows := native_degree_rows data input
  have hz := reduced_leading_coordinate (A := A) (B := B) (r := r)
  have hshort : let x := terminalCoordinates A B r
                1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr short39
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have htight : let x := terminalCoordinates A B r
                1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr tight42
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c

  have d := g_layer3_47 rows hz hshort htight ri cor le proof cheap
    (B6407H16Total.nativeExceptional D) (by positivity) (by
      have c := Int.cast_lt (R:=ℚ).mpr tail
      simp only [terminalCoordinates]
      push_cast at c ⊢
      exact c)
    loss (by positivity) (by simp only [terminalCoordinates];exact_mod_cast lm) (by
      simp only [terminalCoordinates]
      rcases gate with ⟨l,h⟩|⟨l,h⟩
      · have d:=Int.cast_le (R:=ℚ) |>.mpr h
        left
        refine ⟨by exact_mod_cast l,?_⟩
        push_cast at d ⊢
        exact d
      · have d:=Int.cast_le (R:=ℚ) |>.mpr h
        right
        refine ⟨by exact_mod_cast l,?_⟩
        push_cast at d ⊢
        exact d)
  have dd:=d
  apply (Int.cast_le (R:=ℚ)).mp
  simp only [terminalCoordinates] at dd
  push_cast at dd ⊢
  exact dd
end
section
theorem g_layer5_47 {x : ℕ → ℚ} {z : ℚ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6)
    (ri : wall1RowI x) (cor : wall1Correction x) (le : lossE x)
    (ar : Grows45 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
      (x 4 + x 5) (x 5) (x 6))
    (cheap : evenObjective47 x z < 277188) (ee : ℚ) (en : 0≤ ee)
    (tail : 1000000*x 1+2417031*x 4+1208394*x 5-1109437*x 6-74473*z+23848*ee < 277548000000)
    (loss:ℚ) (ln:0≤ loss) (lm:5*loss≤ x 4)
    (gate : (x 4≤680 ∧ 100000*x 1+211665*x 4+130422*x 5+295459*loss ≤29987053000+119748*x 6)
      ∨ (680≤ x 4 ∧ 100000*x 1+227771*x 4+130566*x 5+241563*loss ≤29989006000+119716*x 6)) :
    325223020740072-1085524375*x 1-3104700318*x 4-1065256734*x 5+
      1302626789*x 6+7000000*(ee+x 4+x 5+x 6)+8451200000*loss ≤ 4520000000000 := by
  unfold evenObjective47 at cheap
  have disj := cut_disjunction row
  obtain ⟨n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, _, _, _, s⟩ := row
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
  have r : 524288+4*x 6-x 14-x 10-3*(x 4+x 5) ≤ 0 := by linarith only [s, p14, n1]
  have hzt : z ≤ x 1 := hz.trans p9
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold wall1Correction qDegree uDegree yDegree at cor
  unfold lossE at le
  rcases disj with cc | ⟨c, p, bb⟩
  · rcases gate with ⟨g0,g1⟩|⟨g0,g1⟩ <;> cases ar <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    rcases gate with ⟨g0,g1⟩|⟨g0,g1⟩ <;> cases ar <;> linarith

theorem g_layer_cap5_47 (unpaid : GInput47 s)
    (tail : 1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
     1109437*(D.n3:ℤ)-74473*((denominator (D.gj 2)).natDegree:ℤ)+
     23848*(B6407H16Total.nativeExceptional D:ℤ) < 277548000000)
    (loss:ℕ) (lm:5*loss≤ D.n0)
    (gate : (D.n0≤680 ∧ 100000*((D.W_F:ℤ)-5242874)+211665*(D.n0:ℤ)+130422*(D.n1:ℤ)+295459*(loss:ℤ) ≤29987053000+119748*(D.n3:ℤ))
      ∨ (680≤ D.n0 ∧ 100000*((D.W_F:ℤ)-5242874)+227771*(D.n0:ℤ)+130566*(D.n1:ℤ)+241563*(loss:ℤ) ≤29989006000+119716*(D.n3:ℤ))) :
    325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
      1302626789*(D.n3:ℤ)+7000000*((B6407H16Total.nativeExceptional D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+8451200000*(loss:ℤ) ≤ 4520000000000 := by
  obtain ⟨p,q,r,R,T,A,B,input,On,pgate,short39,tight42,bad⟩:=unpaid
  by_cases zero : A.secondPhi B = 0
  swap
  · exfalso
    apply bad
    have hComp := native_companion_bound6430 s input.p0 p q r input.qn input.p2 input.q2 input.r2
      On R T input.Tn input.norm A B zero input.width pgate short39 input.cap input.primitive
    unfold CrossObjective6430
    exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
      (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))))) hComp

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
    · right; right; right; right; right; right; right; right
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₃ ⊢
      linarith only [h₃]

  obtain ⟨ri,cor,le,proof⟩ := (terminal_leading_reduction47 input zero short39 tight42).resolve_left no
  have cheap : evenObjective47 (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree : ℚ) < 277188 :=
    lt_of_not_ge (fun g => no (Or.inr (Or.inr g)))
  obtain ⟨data⟩ := A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
    input.Tn zero input.norm input.width
  have rows := native_degree_rows data input
  have hz := reduced_leading_coordinate (A := A) (B := B) (r := r)
  have hshort : let x := terminalCoordinates A B r
                1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr short39
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have htight : let x := terminalCoordinates A B r
                1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr tight42
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c

  have d := g_layer5_47 rows hz hshort htight ri cor le proof cheap
    (B6407H16Total.nativeExceptional D) (by positivity) (by
      have c := Int.cast_lt (R:=ℚ).mpr tail
      simp only [terminalCoordinates]
      push_cast at c ⊢
      exact c)
    loss (by positivity) (by simp only [terminalCoordinates];exact_mod_cast lm) (by
      simp only [terminalCoordinates]
      rcases gate with ⟨l,h⟩|⟨l,h⟩
      · have d:=Int.cast_le (R:=ℚ) |>.mpr h
        left
        refine ⟨by exact_mod_cast l,?_⟩
        push_cast at d ⊢
        exact d
      · have d:=Int.cast_le (R:=ℚ) |>.mpr h
        right
        refine ⟨by exact_mod_cast l,?_⟩
        push_cast at d ⊢
        exact d)
  have dd:=d
  apply (Int.cast_le (R:=ℚ)).mp
  simp only [terminalCoordinates] at dd
  push_cast at dd ⊢
  exact dd
end
section
theorem g_layer7_47 {x : ℕ → ℚ} {z : ℚ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6)
    (ri : wall1RowI x) (cor : wall1Correction x) (le : lossE x)
    (ar : Grows45 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
      (x 4 + x 5) (x 5) (x 6))
    (cheap : evenObjective47 x z < 277188) (ee : ℚ) (en : 0≤ ee)
    (tail : 1000000*x 1+2417031*x 4+1208394*x 5-1109437*x 6-74473*z+23848*ee < 277548000000)
    (loss:ℚ) (ln:0≤ loss) (lm:7*loss≤ x 4)
    (gate : (x 4≤680 ∧ 100000*x 1+211665*x 4+130422*x 5+295459*loss ≤29987053000+119748*x 6)
      ∨ (680≤ x 4 ∧ 100000*x 1+227771*x 4+130566*x 5+241563*loss ≤29989006000+119716*x 6)) :
    325223020740072-1085524375*x 1-3104700318*x 4-1065256734*x 5+
      1302626789*x 6+7000000*(ee+x 4+x 5+x 6)+8451200000*loss ≤ 3970000000000 := by
  unfold evenObjective47 at cheap
  have disj := cut_disjunction row
  obtain ⟨n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, _, _, _, s⟩ := row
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
  have r : 524288+4*x 6-x 14-x 10-3*(x 4+x 5) ≤ 0 := by linarith only [s, p14, n1]
  have hzt : z ≤ x 1 := hz.trans p9
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold wall1Correction qDegree uDegree yDegree at cor
  unfold lossE at le
  rcases disj with cc | ⟨c, p, bb⟩
  · rcases gate with ⟨g0,g1⟩|⟨g0,g1⟩ <;> cases ar <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    rcases gate with ⟨g0,g1⟩|⟨g0,g1⟩ <;> cases ar <;> linarith

theorem g_layer_cap7_47 (unpaid : GInput47 s)
    (tail : 1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
     1109437*(D.n3:ℤ)-74473*((denominator (D.gj 2)).natDegree:ℤ)+
     23848*(B6407H16Total.nativeExceptional D:ℤ) < 277548000000)
    (loss:ℕ) (lm:7*loss≤ D.n0)
    (gate : (D.n0≤680 ∧ 100000*((D.W_F:ℤ)-5242874)+211665*(D.n0:ℤ)+130422*(D.n1:ℤ)+295459*(loss:ℤ) ≤29987053000+119748*(D.n3:ℤ))
      ∨ (680≤ D.n0 ∧ 100000*((D.W_F:ℤ)-5242874)+227771*(D.n0:ℤ)+130566*(D.n1:ℤ)+241563*(loss:ℤ) ≤29989006000+119716*(D.n3:ℤ))) :
    325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
      1302626789*(D.n3:ℤ)+7000000*((B6407H16Total.nativeExceptional D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+8451200000*(loss:ℤ) ≤ 3970000000000 := by
  obtain ⟨p,q,r,R,T,A,B,input,On,pgate,short39,tight42,bad⟩:=unpaid
  by_cases zero : A.secondPhi B = 0
  swap
  · exfalso
    apply bad
    have hComp := native_companion_bound6430 s input.p0 p q r input.qn input.p2 input.q2 input.r2
      On R T input.Tn input.norm A B zero input.width pgate short39 input.cap input.primitive
    unfold CrossObjective6430
    exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
      (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))))) hComp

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
    · right; right; right; right; right; right; right; right
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₃ ⊢
      linarith only [h₃]

  obtain ⟨ri,cor,le,proof⟩ := (terminal_leading_reduction47 input zero short39 tight42).resolve_left no
  have cheap : evenObjective47 (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree : ℚ) < 277188 :=
    lt_of_not_ge (fun g => no (Or.inr (Or.inr g)))
  obtain ⟨data⟩ := A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
    input.Tn zero input.norm input.width
  have rows := native_degree_rows data input
  have hz := reduced_leading_coordinate (A := A) (B := B) (r := r)
  have hshort : let x := terminalCoordinates A B r
                1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr short39
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have htight : let x := terminalCoordinates A B r
                1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr tight42
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c

  have d := g_layer7_47 rows hz hshort htight ri cor le proof cheap
    (B6407H16Total.nativeExceptional D) (by positivity) (by
      have c := Int.cast_lt (R:=ℚ).mpr tail
      simp only [terminalCoordinates]
      push_cast at c ⊢
      exact c)
    loss (by positivity) (by simp only [terminalCoordinates];exact_mod_cast lm) (by
      simp only [terminalCoordinates]
      rcases gate with ⟨l,h⟩|⟨l,h⟩
      · have d:=Int.cast_le (R:=ℚ) |>.mpr h
        left
        refine ⟨by exact_mod_cast l,?_⟩
        push_cast at d ⊢
        exact d
      · have d:=Int.cast_le (R:=ℚ) |>.mpr h
        right
        refine ⟨by exact_mod_cast l,?_⟩
        push_cast at d ⊢
        exact d)
  have dd:=d
  apply (Int.cast_le (R:=ℚ)).mp
  simp only [terminalCoordinates] at dd
  push_cast at dd ⊢
  exact dd
end
section
theorem g_layer12_47 {x : ℕ → ℚ} {z : ℚ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6)
    (ri : wall1RowI x) (cor : wall1Correction x) (le : lossE x)
    (ar : Grows45 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
      (x 4 + x 5) (x 5) (x 6))
    (cheap : evenObjective47 x z < 277188) (ee : ℚ) (en : 0≤ ee)
    (tail : 1000000*x 1+2417031*x 4+1208394*x 5-1109437*x 6-74473*z+23848*ee < 277548000000)
    (loss:ℚ) (ln:0≤ loss) (lm:12*loss≤ x 4)
    (gate : (x 4≤680 ∧ 100000*x 1+211665*x 4+130422*x 5+295459*loss ≤29987053000+119748*x 6)
      ∨ (680≤ x 4 ∧ 100000*x 1+227771*x 4+130566*x 5+241563*loss ≤29989006000+119716*x 6)) :
    325223020740072-1085524375*x 1-3104700318*x 4-1065256734*x 5+
      1302626789*x 6+7000000*(ee+x 4+x 5+x 6)+8451200000*loss ≤ 2250000000000 := by
  unfold evenObjective47 at cheap
  have disj := cut_disjunction row
  obtain ⟨n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, _, _, _, s⟩ := row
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
  have r : 524288+4*x 6-x 14-x 10-3*(x 4+x 5) ≤ 0 := by linarith only [s, p14, n1]
  have hzt : z ≤ x 1 := hz.trans p9
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold wall1Correction qDegree uDegree yDegree at cor
  unfold lossE at le
  rcases disj with cc | ⟨c, p, bb⟩
  · rcases gate with ⟨g0,g1⟩|⟨g0,g1⟩ <;> cases ar <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    rcases gate with ⟨g0,g1⟩|⟨g0,g1⟩ <;> cases ar <;> linarith

theorem g_layer_cap12_47 (unpaid : GInput47 s)
    (tail : 1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
     1109437*(D.n3:ℤ)-74473*((denominator (D.gj 2)).natDegree:ℤ)+
     23848*(B6407H16Total.nativeExceptional D:ℤ) < 277548000000)
    (loss:ℕ) (lm:12*loss≤ D.n0)
    (gate : (D.n0≤680 ∧ 100000*((D.W_F:ℤ)-5242874)+211665*(D.n0:ℤ)+130422*(D.n1:ℤ)+295459*(loss:ℤ) ≤29987053000+119748*(D.n3:ℤ))
      ∨ (680≤ D.n0 ∧ 100000*((D.W_F:ℤ)-5242874)+227771*(D.n0:ℤ)+130566*(D.n1:ℤ)+241563*(loss:ℤ) ≤29989006000+119716*(D.n3:ℤ))) :
    325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
      1302626789*(D.n3:ℤ)+7000000*((B6407H16Total.nativeExceptional D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+8451200000*(loss:ℤ) ≤ 2250000000000 := by
  obtain ⟨p,q,r,R,T,A,B,input,On,pgate,short39,tight42,bad⟩:=unpaid
  by_cases zero : A.secondPhi B = 0
  swap
  · exfalso
    apply bad
    have hComp := native_companion_bound6430 s input.p0 p q r input.qn input.p2 input.q2 input.r2
      On R T input.Tn input.norm A B zero input.width pgate short39 input.cap input.primitive
    unfold CrossObjective6430
    exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
      (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))))) hComp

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
    · right; right; right; right; right; right; right; right
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₃ ⊢
      linarith only [h₃]

  obtain ⟨ri,cor,le,proof⟩ := (terminal_leading_reduction47 input zero short39 tight42).resolve_left no
  have cheap : evenObjective47 (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree : ℚ) < 277188 :=
    lt_of_not_ge (fun g => no (Or.inr (Or.inr g)))
  obtain ⟨data⟩ := A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
    input.Tn zero input.norm input.width
  have rows := native_degree_rows data input
  have hz := reduced_leading_coordinate (A := A) (B := B) (r := r)
  have hshort : let x := terminalCoordinates A B r
                1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr short39
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have htight : let x := terminalCoordinates A B r
                1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr tight42
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c

  have d := g_layer12_47 rows hz hshort htight ri cor le proof cheap
    (B6407H16Total.nativeExceptional D) (by positivity) (by
      have c := Int.cast_lt (R:=ℚ).mpr tail
      simp only [terminalCoordinates]
      push_cast at c ⊢
      exact c)
    loss (by positivity) (by simp only [terminalCoordinates];exact_mod_cast lm) (by
      simp only [terminalCoordinates]
      rcases gate with ⟨l,h⟩|⟨l,h⟩
      · have d:=Int.cast_le (R:=ℚ) |>.mpr h
        left
        refine ⟨by exact_mod_cast l,?_⟩
        push_cast at d ⊢
        exact d
      · have d:=Int.cast_le (R:=ℚ) |>.mpr h
        right
        refine ⟨by exact_mod_cast l,?_⟩
        push_cast at d ⊢
        exact d)
  have dd:=d
  apply (Int.cast_le (R:=ℚ)).mp
  simp only [terminalCoordinates] at dd
  push_cast at dd ⊢
  exact dd
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end

section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

open B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47

section
def LayerBound47 (m:ℕ) : ℕ :=
  if m=1 then 490000000000000000
  else if m=2 then 275000000000000000
  else if m=3 then 165000000000000000
  else if m=5 then 94000000000000000
  else if m=7 then 67000000000000000
  else if m=12 then 90000010000
  else 1650000000000000000

def LayerCap47 (m:ℕ) : ℤ :=
  if m=1 then 510
  else if m=2 then 501
  else if m=3 then 486
  else if m=5 then 452
  else if m=7 then 397
  else if m=12 then 225
  else 516

def LayerBudget47 (D:KerD45Data) (m loss:ℕ) : Prop :=
  325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
    1302626789*(D.n3:ℤ)+7000000*((B6407H16Total.nativeExceptional D:ℤ)+(D.n0:ℤ)+
      (D.n1:ℤ)+(D.n3:ℤ))+8451200000*(loss:ℤ) ≤ LayerCap47 m * 10000000000

variable {s : KerD45Syzygy D}
open B6407ScaledShearPullback (denominator)

theorem LayerBudget47.g47 (unpaid:GInput47 s)
    (tail : 1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
     1109437*(D.n3:ℤ)-74473*((denominator (D.gj 2)).natDegree:ℤ)+
     23848*(B6407H16Total.nativeExceptional D:ℤ) < 277548000000)
    (m loss:ℕ) (lm:m*loss≤ D.n0)
    (mode:m=1∨m=2∨m=3∨m=5∨m=7∨m=12)
    (gate : (D.n0≤680 ∧ 100000*((D.W_F:ℤ)-5242874)+211665*(D.n0:ℤ)+130422*(D.n1:ℤ)+295459*(loss:ℤ) ≤29987053000+119748*(D.n3:ℤ))
      ∨ (680≤ D.n0 ∧ 100000*((D.W_F:ℤ)-5242874)+227771*(D.n0:ℤ)+130566*(D.n1:ℤ)+241563*(loss:ℤ) ≤29989006000+119716*(D.n3:ℤ))) :
    LayerBudget47 D m loss := by
  rcases mode with rfl|rfl|rfl|rfl|rfl|rfl
  · exact AlphaTerminalLog6430.g_layer_cap1_47 unpaid tail loss lm gate
  · exact AlphaTerminalLog6430.g_layer_cap2_47 unpaid tail loss lm gate
  · exact AlphaTerminalLog6430.g_layer_cap3_47 unpaid tail loss lm gate
  · exact AlphaTerminalLog6430.g_layer_cap5_47 unpaid tail loss lm gate
  · exact AlphaTerminalLog6430.g_layer_cap7_47 unpaid tail loss lm gate
  · exact AlphaTerminalLog6430.g_layer_cap12_47 unpaid tail loss lm gate

private theorem abCost47 (t n m r l e:ℤ)
    (pn:0≤ n) (pm:0≤ m) (pr:0≤ r) (pe:e≤11199)
    (big:2097163+11*r≤7*t+8*(n+m)) (cnt:n+m≤1380)
    (small:1000*t+1310*(2*n+m)≤299825000+1195*r)
    (lm:l≤ n) :
    325223020740072-1085524375*t-3104700318*n-1065256734*m+
      1302626789*r+7000000*(e+n+m+r)+8451200000*l≤2250000000000 := by
  linarith

theorem LayerBudget47.ab47 (unpaid:AbInput47 s) (loss:ℕ) (lm:loss≤ D.n0) :
    LayerBudget47 D 12 loss := by
  obtain ⟨_,l,_,_⟩:=unpaid.narrow
  obtain ⟨_,_,_,high,short,_,small⟩:=unpaid
  have en := (err_le D).trans small
  rw [err_eq] at en
  have lo := D.hWF_lo
  unfold cost at high short
  norm_num [wY] at high short lo
  apply abCost47 _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end

section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
section
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section

namespace LinearJet.Pencil.Reduced.Equiv
open Twin
variable (u:v.Equiv w)
variable {U V:K[X]}

theorem op_reverse {D₀:KerD45Data} {σ₀:KerD45Syzygy D₀} (a:Agree w u.z σ₀)
    {y:K} (hy:y∈u.V) {σ:KerD45Syzygy D} (b:Agree w y σ) :
    (delta σ*p.r y*v.t)^4*ph σ₀ =
      (p.r u.z*v.t*delta σ₀)^4*(j.h u.z*p.form y σ.R (delta σ)) := by
  have pm:=u.move_ph a hy b
  rw [form_ph p (u.good y hy).mem b] at pm
  rw [form_ph p u.hz.mem a]
  apply mul_left_cancel₀ (j.hn y (u.good y hy).mem)
  linear_combination -(j.h u.z)*pm

theorem op_special {D₀:KerD45Data} {σ₀:KerD45Syzygy D₀} (a:Agree w u.z σ₀)
    {y:K} (hy:y∈u.V) {σ:KerD45Syzygy D} (b:Agree w y σ)
    (κ:K[X]) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
    (cop:IsCoprime (p.r u.z) (delta σ*p.r y*v.t))
    (hu:j.h u.z=U*V) (ur:U∣p.r u.z^84333) :
    p.r u.z^4*U^3∣OpSite σ₀ κ := by
  have e:=congrArg (fun Q:K[X]=>op (D₀.gj 2) κ (Ndom*Q)) (u.op_reverse a hy b)
  rw [mul_left_comm Ndom,mul_left_comm Ndom ((p.r u.z*v.t*delta σ₀)^4),
    op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
    op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),ph_op σ₀ _ mh] at e
  have ea:D₀.gj 2=V*j.A*U:=by rw [←a.a,j.ea _ u.hz.mem,hu];ring
  let J:=Ndom*(V*p.form y σ.R (delta σ))
  have p0:op (D₀.gj 2) κ (Ndom*(j.h u.z*p.form y σ.R (delta σ)))=
      U^3*op (V*j.A) κ J := by
    rw [ea,hu,show Ndom*(U*V*p.form y σ.R (delta σ))=U*J by unfold J;ring,
      Span47.Square.op_scale47]
  rw [p0] at e
  have c:IsCoprime U (delta σ*p.r y*v.t) := cop.pow_left.of_isCoprime_of_dvd_left ur
  apply (show IsCoprime (p.r u.z^4*U^3) ((delta σ*p.r y*v.t)^4)
    from cop.pow.mul_left c.pow).dvd_of_dvd_mul_left
  apply (mul_dvd_mul_iff_left (pow_ne_zero 2 (delta_nonzero σ₀))).mp
  refine ⟨v.t^4*delta σ₀^2*op (V*j.A) κ J,?_⟩
  linear_combination e
end LinearJet.Pencil.Reduced.Equiv


namespace LinearJet.Pencil.Reduced.Equiv
open Twin
variable (u:v.Equiv w)
variable {U V:K[X]}

theorem op_height {D₀:KerD45Data} {σ₀:KerD45Syzygy D₀} (a:Agree w u.z σ₀)
    {y:K} (hy:y∈u.V) {σ:KerD45Syzygy D} (b:Agree w y σ)
    (cop:IsCoprime (p.r u.z) (delta σ*p.r y*v.t))
    (hu:j.h u.z=U*V) (ur:U∣p.r u.z^84333)
    (t:Twin σ₀) (h:f.H=loc (nativeHighSites D₀)) :
    4*(p.r u.z).natDegree+3*U.natDegree+8*v.t.natDegree≤ t.E.natDegree := by
  have n:U≠0:=left_ne_zero_of_mul (show U*V≠0 from hu ▸ j.hn u.z u.hz.mem)
  have c:=u.hz.cop
  rw [h] at c
  have cg:IsCoprime (p.r u.z) (loc (highPlaneSites σ₀)) :=
    c.of_isCoprime_of_dvd_right (site_dvd σ₀ _ (fun i hi =>
       Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩))
  have cu:IsCoprime U (loc (highPlaneSites σ₀)):=cg.pow_left.of_isCoprime_of_dvd_left ur
  have d:(p.r u.z)^4*U^3∣t.E := by
    apply (show IsCoprime (p.r u.z^4*U^3) (loc (highPlaneSites σ₀)^4)
      from cg.pow.mul_left cu.pow).dvd_of_dvd_mul_left
    rw [←t.oe]
    exact u.op_special a hy b t.κ t.mh cop hu ur
  have rt:=cop.of_mul_right_right
  have ct:IsCoprime U v.t:=rt.pow_left.of_isCoprime_of_dvd_left ur
  have t0:IsCoprime (p.r u.z^4*U^3) (v.t^8):=rt.pow.mul_left ct.pow
  have eq:=natDegree_le_of_dvd (t0.mul_dvd d (move_t8 u.hz.mem a v t h)) t.en
  rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ u.hz.rn) (pow_ne_zero _ n)) (pow_ne_zero _ v.tn),
    natDegree_mul (pow_ne_zero _ u.hz.rn) (pow_ne_zero _ n),natDegree_pow,natDegree_pow,natDegree_pow] at eq
  omega

end LinearJet.Pencil.Reduced.Equiv


private theorem abLP47 (t n m r l e b d u i a:ℤ)
    (pn:0≤ n) (pm:0≤ m) (pr:0≤ r) (pe:e≤11199)
    (pb:0≤ b) (pd:0≤ d) (pu:0≤ u) (pi:0≤ i) (pa:0≤ a)
    (big:2097163+11*r≤7*t+8*(n+m)) (cnt:n+m≤1380)
    (small:1000*t+1310*(2*n+m)≤299825000+1195*r)
    (lm:l≤ n+d) (price:4*b+3*u+8*d+8*i+2*a+10*n≤1831) :
    325223020740072-1085524375*t-3104700318*n-1065256734*m+
      1302626789*r+7000000*(e+n+m+r)+8451200000*l+
      8223387500*b+9665000000*d+8580000000*i+1086000000*(a+u) ≤5010000000000 := by
  linarith

open Sphere47 N47
theorem ab_price47 {s:KerD45Syzygy D} (unpaid:AbInput47 s)
    (db dt du ix loss:ℕ)
    (lm:loss≤ D.n0+dt)
    (ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F)
    (hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F)
    (pay:4*db+3*du+8*dt+2*cost D+10*D.n0≤1831+2*(D.gj 2).natDegree) :
    ProjectiveLoss47 D db dt du ix loss ∧
    325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
    1302626789*(D.n3:ℤ)+
    7000000*((B6407H16Total.nativeExceptional D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
    8223387500*(db:ℤ)+9665000000*(dt:ℤ)+8580000000*(ix:ℤ)+1086000000*((HeightSlack47 D ix:ℤ)+(du:ℤ))+
    8451200000*(loss:ℤ) ≤5010000000000 := by
  obtain ⟨_,l,_,_⟩:=unpaid.narrow
  obtain ⟨_,_,_,high,short,_,small⟩:=unpaid
  have en := (err_le D).trans small
  rw [err_eq] at en
  have lo := D.hWF_lo
  unfold cost at high short pay
  norm_num [wY] at high short lo pay
  have sl:HeightSlack47 D ix≤ D.W_F-((D.gj 2).natDegree+4*ix+5242874) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have bd:4*db+3*du+8*dt+8*ix+2*HeightSlack47 D ix+10*D.n0≤1831:=by omega
  suffices val:325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
    1302626789*(D.n3:ℤ)+
    7000000*((B6407H16Total.nativeExceptional D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
    8223387500*(db:ℤ)+9665000000*(dt:ℤ)+8580000000*(ix:ℤ)+1086000000*((HeightSlack47 D ix:ℤ)+(du:ℤ))+
    8451200000*(loss:ℤ) ≤5010000000000 from
    ⟨⟨by omega,by omega,ha,hb,val.trans (by decide)⟩,val⟩
  have costbound:=abLP47 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 loss
    (B6407H16Total.nativeExceptional D) db dt du ix (HeightSlack47 D ix)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  linarith only [costbound]
end
end Family47
end
section
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}

def CollisionAffine47 : Prop :=
  ∀{u₀ u₁:I→ K} {q:ℕ} {S:Finset K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
    {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced},
    q=1∨q=2 → f.Hard → f.Wider → ResidualWindow g →
    (x:Pin f w g P Az) → ∀ {B:K→ K[X]} (rate:ℕ),
    ((SideG x p B ∧ (∀z h, Tangent47.Fits47 (x.d z h).D) ∧ rate=1700000000000000000) ∨ (AbSide47 x p B ∧ rate=280000000000000000)) →
    ∀u:v.Equiv w, Chosen u g B → ∀U:Finset K, (∀y∈U,u.Admit B g y) →
    (¬Set.InjOn u.tag47 U) →
    (v.t.natDegree=0 → v.V.natDegree≤1048575+(p.r u.z).natDegree →
      ∀W⊆U,Set.InjOn u.tag47 W → W.card≤
        if rate=1700000000000000000 then 490000000000000000 else 275000000000000000) →
    ∃D⊆U,U.card≤ D.card+rate∧(D.image u.tag47).card≤90000010000


end LinearJet.Pencil.Reduced
end
end Family47
end
section
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}


namespace Layer47
variable {T:Type*} [DecidableEq T] (tag:K→ T) (U:Finset K)
def group (a:T) := U.filter (fun y=>tag y=a)
def hits (m:ℕ) := (U.image tag).filter (fun a=>m≤(group tag U a).card)
def keep (m:ℕ) := (hits tag U m).biUnion (group tag U)

theorem select (m:ℕ) (tilt:K→ℕ) :
    ∃W⊆U,Set.InjOn tag W ∧ W.card=(hits tag U m).card ∧
      ∀y∈W,m≤(group tag U (tag y)).card ∧ ∀b∈group tag U (tag y),tilt y≤ tilt b := by
  let L:=hits tag U m
  have pick (a:T) (h:a∈L) :
      ∃y∈group tag U a,∀b∈group tag U a,tilt y≤ tilt b := by
    obtain ⟨y,hy,e⟩:=Finset.mem_image.mp (Finset.mem_filter.mp h).1
    exact Finset.exists_min_image _ _ ⟨y,Finset.mem_filter.mpr ⟨hy,e⟩⟩
  choose! rep hrep minrep using pick
  have eq (a:T) (h:a∈L) : tag (rep a)=a:=(Finset.mem_filter.mp (hrep a h)).2
  refine ⟨L.image rep,?_,?_,?_,?_⟩
  · intro y h
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp h
    exact (Finset.mem_filter.mp (hrep a ha)).1

  · intro y hy z hz e
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hz
    rw [eq a ha,eq b hb] at e
    exact congrArg rep e
  · apply Finset.card_image_of_injOn
    intro a ha b hb e
    rw [←eq a ha,e,eq b hb]
  · intro y h
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp h
    rw [eq a ha]
    exact ⟨(Finset.mem_filter.mp ha).2,minrep a ha⟩

theorem keep_spec (m:ℕ) :
    keep tag U m⊆U ∧ (keep tag U m).image tag ⊆ hits tag U m ∧
    (keep tag U m).card=∑a∈hits tag U m,(group tag U a).card := by
  refine ⟨?_,?_,Finset.card_biUnion ?_⟩
  · intro y h
    obtain ⟨a,_,hh⟩:=Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp hh).1
  · intro a h
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨b,hb,m⟩:=Finset.mem_biUnion.mp hy
    rw [(Finset.mem_filter.mp m).2]
    exact hb
  · intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro y h1 h2
    exact ne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

theorem sizes :
    ∑a∈U.image tag,(group tag U a).card=U.card := by
  simpa [group] using Finset.sum_fiberwise_of_maps_to
    (s:=U) (t:=U.image tag) (g:=tag) (fun y hy=>Finset.mem_image_of_mem tag hy) (fun _=>1:K→ℕ)
end Layer47

end LinearJet.Pencil.Reduced
end
end Family47
end
section
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}


namespace Layer47
variable {T:Type*} [DecidableEq T] (tag:K→ T) (U:Finset K)

private theorem num12 (k:ℕ) :
    k ≤ (if 12≤ k then k else 0)+(if 1≤ k then 1 else 0)+(if 2≤ k then 1 else 0)+
      2*(if 3≤ k then 1 else 0)+2*(if 5≤ k then 1 else 0)+5*(if 7≤ k then 1 else 0) := by
  split_ifs <;> omega

theorem peel12 :
    U.card ≤ (keep tag U 12).card + (hits tag U 1).card + (hits tag U 2).card +
      2*(hits tag U 3).card+2*(hits tag U 5).card+5*(hits tag U 7).card := by
  rw [←sizes tag U,(keep_spec tag U 12).2.2]
  simp only [hits,Finset.card_filter,Finset.sum_filter,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun a _=>num12 _)

theorem peel2 :
    U.card ≤ (keep tag U 2).card + (hits tag U 1).card := by
  rw [←sizes tag U,(keep_spec tag U 2).2.2]
  simp only [hits,Finset.card_filter,Finset.sum_filter,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun a _=>by split_ifs <;> omega)

open B6407Prefix.Sphere47

theorem useG (first:∀W⊆U,Set.InjOn tag W → W.card≤490000000000000000)
    (layers:∀m:ℕ,m=2∨m=3∨m=5∨m=7∨m=12→(hits tag U m).card≤ LayerBound47 m) :
    ∃D⊆U,U.card≤ D.card+1700000000000000000 ∧ (D.image tag).card≤90000010000 := by
  obtain ⟨sub,im,_⟩:=keep_spec tag U 12
  have one: (hits tag U 1).card≤490000000000000000:=by
    obtain ⟨W,s,i,c,_⟩:=select tag U 1 (fun _=>0)
    rw [←c]
    exact first W s i
  have h2:=layers 2 (by decide)
  have h3:=layers 3 (by decide)
  have h5:=layers 5 (by decide)
  have h7:=layers 7 (by decide)
  have h12:=layers 12 (by decide)
  norm_num [LayerBound47] at h2 h3 h5 h7 h12
  have h:=peel12 tag U
  exact ⟨_,sub,by omega,(Finset.card_le_card im).trans h12⟩

theorem useA (first:∀W⊆U,Set.InjOn tag W → W.card≤275000000000000000)
    (layers:(hits tag U 2).card≤90000010000) :
    ∃D⊆U,U.card≤ D.card+280000000000000000 ∧ (D.image tag).card≤90000010000 := by
  obtain ⟨sub,im,_⟩:=keep_spec tag U 2
  obtain ⟨W,s,i,c,_⟩:=select tag U 1 (fun _=>0)
  have := first W s i
  have := peel2 tag U
  exact ⟨_,sub,by omega,(Finset.card_le_card im).trans layers⟩
end Layer47

end LinearJet.Pencil.Reduced
end
end Family47
end
section
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}


namespace Equiv
variable (u:v.Equiv w) {U:Finset K}
open B6407Prefix.Sphere47

theorem collision_det47 {y a:K} (hy:y∈u.V) (ha:a∈u.V)
    (e:u.tag47 y=u.tag47 a) : u.det47 y a=0 := by
  apply (mul_eq_zero.mp (show u.denom u.z*u.det47 y a=0 by
    rw [←u.detspec,(u.tags hy ha).mp e,CharTwo.add_self_eq_zero])).resolve_left u.dn0

theorem collision_char47 (hq:q=1∨q=2) {y a:K} (ne:y≠a) : IsUnit (C (y^q)+C (a^q)) := by
  have one:=zc47_unit hq ne
  have e:(C (y^q)+C (a^q))^2=zc47 q y-zc47 q a:=by
    rw [sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2];rfl
  rw [←e,sq] at one
  exact isUnit_of_mul_isUnit_left one

theorem collision_cap47 (hq:q=1∨q=2) {y a:K} (hy:y∈u.V) (ha:a∈u.V)
    (e:u.tag47 y=u.tag47 a) (ne:y≠a) :
    v.t.natDegree=0 ∧ v.V.natDegree≤1048575+(p.r u.z).natDegree := by
  have d:=u.collision_det47 hy ha e
  have h:(C (y^q)+C (a^q))*v.V=w.P y*u.denom a+w.P a*u.denom y:=
    (eq_neg_of_add_eq_zero_right d).trans (CharTwo.neg_eq _)
  have iu:=collision_char47 hq ne
  have dv:v.t∣v.V:=by
    obtain ⟨b,hb⟩:=isUnit_iff_exists_inv.mp iu

    have ht:v.t∣(C (y^q)+C (a^q))*v.V:=by
      rw [h]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
    have t:=dvd_mul_of_dvd_left ht b
    rwa [mul_right_comm,hb,one_mul] at t
  have td:=(unit47 v.tn).mp (v.cop.isUnit_of_dvd' dvd_rfl dv)
  refine ⟨td,?_⟩
  have k:=u.height47 hy
  have l:=u.height47 ha
  have b:v.V.natDegree≤((C (y^q)+C (a^q))*v.V).natDegree:=by
    by_cases n:v.V=0
    · simp [n]
    rw [natDegree_mul iu.ne_zero n]
    omega
  rw [h] at b
  apply b.trans
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_mul_le.trans (Nat.add_le_add (w.pd _ (u.good y hy).mem) (by omega))
  · exact natDegree_mul_le.trans (Nat.add_le_add (w.pd _ (u.good a ha).mem) (by omega))

end Equiv

end LinearJet.Pencil.Reduced
end
end Family47
end
section
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}


namespace Equiv
variable (u:v.Equiv w) {U:Finset K}
open B6407Prefix.Sphere47

def shift47 (a y:K) := u.denom a*w.P y+v.u a y

theorem shift_cross47 (a y b:K) :
    u.shift47 a y*u.denom b+u.shift47 a b*u.denom y=u.denom a*u.det47 y b := by
  let c:=fun r:K=>C (r^q)
  change ((p.r₀+c a*p.r₁)*v.t*w.P y+(c a+c y)*v.V)*((p.r₀+c b*p.r₁)*v.t)+
      ((p.r₀+c a*p.r₁)*v.t*w.P b+(c a+c b)*v.V)*((p.r₀+c y*p.r₁)*v.t)=
      (p.r₀+c a*p.r₁)*v.t*(w.P y*((p.r₀+c b*p.r₁)*v.t)+w.P b*((p.r₀+c y*p.r₁)*v.t)+(c y+c b)*v.V)
  linear_combination (p.r₀*c a+p.r₁*c y*c b)*v.V*v.t*CharTwo.two_eq_zero (R:=K[X])

theorem shift_compose47 (a y:K) :
    p.r a*v.t*u.numer y+v.u u.z a*u.denom y=u.denom u.z*u.shift47 a y := by
  let c:=fun r:K=>C (r^q)
  change (p.r₀+c a*p.r₁)*v.t*((p.r₀+c u.z*p.r₁)*v.t*w.P y+(c u.z+c y)*v.V)+
      (c u.z+c a)*v.V*((p.r₀+c y*p.r₁)*v.t)=
      (p.r₀+c u.z*p.r₁)*v.t*((p.r₀+c a*p.r₁)*v.t*w.P y+(c a+c y)*v.V)
  linear_combination (p.r₀*c u.z+p.r₁*c a*c y)*v.V*v.t*CharTwo.two_eq_zero (R:=K[X])

theorem shift_exists47 (hq:q=1∨q=2) {y b:K} (hy:y∈u.V) (hb:b∈u.V)
    (e:u.tag47 y=u.tag47 b) (ne:y≠b) (a:K) :
    ∃A:K[X],u.shift47 a y=u.denom y*A := by
  obtain ⟨td,_⟩:=u.collision_cap47 hq hy hb e ne
  have t:∀r:K[X],IsCoprime v.t r:=by
    obtain ⟨l,h⟩:=isUnit_iff_exists_inv.mp ((unit47 v.tn).mpr td)
    exact fun r=>⟨l,0,by rw [zero_mul,add_zero,mul_comm,h]⟩
  have cop:IsCoprime (u.denom y) (u.denom b):=
    ((p.pair_r hq ne).mul_left (t _)).mul_right (t _).symm
  have z:=u.shift_cross47 a y b
  rw [u.collision_det47 hy hb e,mul_zero] at z
  apply cop.dvd_of_dvd_mul_right
  rw [(eq_neg_of_add_eq_zero_left z).trans (CharTwo.neg_eq _)]
  exact dvd_mul_left _ _

end Equiv

end LinearJet.Pencil.Reduced
end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
