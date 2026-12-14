import ProximityPrize.SubmissionBinaryLower.NativeLabelAssembly6407
import ProximityPrize.SubmissionBinaryLower.NativeLabelPayments6407
import ProximityPrize.SubmissionBinaryLower.MixedRegularCapture6407
set_option Elab.async false

-- merged module NativeLabelProtocol6407
section Merged_NativeLabelProtocol6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6407Table4Common B6407Table4Common.KerD45Data
open B6407HybridP64 (A BadOn6407 linePow)
open B6401FactorBound (G_val)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5600
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

/-- The profile gate left by the existing kernel-checked factor reductions. -/
structure ResidualWindow {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop where
  lower : 5242874≤f.WF
  upper : f.WF<5872020
  weightCap : f.WF≤5600000
  seed : wYZ q f.F≤1902
  height : mixed q f.F<41*q
  charge : B6407LabelAlphabet.charge f<161895

theorem gap_native (D : KerD45Data) :
    G_val D.W_F D.k D.Az=(D.W_F:ℤ)-1048574-(D.a1+3*D.a2+5*D.a3:ℕ)+(D.a0:ℤ) := by
  unfold G_val
  simp only [KerD45Data.a0,KerD45Data.a1,KerD45Data.a2,KerD45Data.a3]
  rfl

private theorem weight_from_shell (D : KerD45Data) (few : D.Az.card≤1482999)
    (gap : G_val D.W_F D.k D.Az<60001) :
    D.W_F≤5557571+2*D.n3 := by
  have a := D.a_sum_eq_card
  have b := D.a_le_n.2.2.2
  rw [gap_native] at gap
  push_cast at gap
  omega

private theorem nonnegative_gap (D : KerD45Data) : 0≤G_val D.W_F D.k D.Az := by
  have a := D.a1_3a2_5a3_le
  have lo := D.hWF_lo
  have ww : wY≤D.W_F := by norm_num [wY] at lo ⊢; omega
  have a' := Int.ofNat_le.mpr a
  push_cast [Nat.cast_sub ww] at a'
  rw [gap_native]
  norm_num [wY] at a'
  push_cast
  omega

/-- A genuine single native representative in the low agreement shell. The
ordinary high-agreement ticket handles the case where no such seed exists. -/
structure LowRepresentative {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) : Prop where
  shell : d.D.Az.card≤1482999
  gapLo : 0≤G_val d.D.W_F d.D.k d.D.Az
  gapHi : G_val d.D.W_F d.D.k d.D.Az≤60000
  density : 2*(d.D.W_F:ℤ)-6*wY+2<B6407Density.density d.D.k d.D.Az
  orderCap : ∀ i,d.D.k i≤3
  weightHi : d.D.W_F≤5557571+2*d.D.n3
  n3Cap : d.D.n3≤53964
  degreeHi : d.D.W_F≤5600000

theorem make_low_representative {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (window : ResidualWindow f) (d : NativeAt f z P Az)
    (low : Az.card<1483000) (gap : G_val f.WF f.k Az<60001)
    (dense : 2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k Az) :
    LowRepresentative d := by
  have low' : d.D.Az.card≤1482999 := by rw [d.fitSet]; omega
  have gp : G_val d.D.W_F d.D.k d.D.Az<60001 := by rw [d.weight,d.orders,d.fitSet]; exact gap
  have dense' : 2*(d.D.W_F:ℤ)-6*wY+2<B6407Density.density d.D.k d.D.Az := by
    rw [d.weight,d.orders,d.fitSet]
    exact dense
  have kcap (i : I) : d.D.k i≤3 := by
    rw [d.orders]
    exact BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have n3 : d.D.n3=(B6407LabelAlphabet.forced f).card := by
    unfold KerD45Data.n3 B6407LabelAlphabet.forced
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,←d.orders]
    have cap := kcap i
    omega
  have n3cap : d.D.n3≤53964 := by
    have a := window.charge
    unfold B6407LabelAlphabet.charge at a
    omega
  have hi := weight_from_shell d.D low' gp
  have degHi : d.D.W_F≤5600000 := d.weight.symm ▸ window.weightCap
  exact ⟨low',nonnegative_gap d.D,by omega,dense',kcap,hi,n3cap,degHi⟩

/-- The determinant and first-component inequalities supply a genuine native
primitive syzygy or its escape branch; neither object is a caller premise. -/
theorem native_plane_or_escape (D : KerD45Data)
    (detLoad : 3*D.W_F-8*wY+1<2*(∑ i : I,detOrd (D.k i)))
    (fitLoad : 2*D.W_F-6*wY+2<∑ i∈D.Az,2*D.k i) :
    EscapeUZero D ∨ Nonempty (KerD45Syzygy D) := by
  obtain ⟨p,c,b,ne,cop,rel⟩ := D.exists_coprime_syzygy (B6407QuarticPencil.det_excess D detLoad)
  have pn : p≠0 := by
    intro hz
    subst p
    exact B6407QuarticPencil.zero_first_impossible D fitLoad
      (ne.resolve_left (not_not.mpr rfl)) (fun d => cop d (dvd_zero _))
      (fun j => by simpa using rel j)
  by_cases h : p.comp (X^2)*D.P+b.comp (X^2)+X*c.comp (X^2)=0
  · exact Or.inl ⟨p,c,b,pn,cop,rel,h⟩
  · exact Or.inr ⟨⟨p,c,b,pn,cop,rel,h⟩⟩

noncomputable def available {u₀ u₁ : I→K} {q : ℕ} (_f : Model u₀ u₁ q) : ℕ :=
  q*6000000000000000000

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

end Merged_NativeLabelProtocol6407

-- merged module OrdinaryFamilyTickets6407
section Merged_OrdinaryFamilyTickets6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6402HardFactor
open B6407GradedTailSource B6407GradedTailInterpolation
open BCHKSSubstitutionVanish P64LineOrder
open B6407HybridP64 (linePow eval_linePow arklibBoundPowQ)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5100
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

/-- Construct a genuine whole-family ordinary auxiliary equation with any
native received multiplicity and explicit seed, space and ordinate caps. -/
theorem ordinary_payment_with_degree_cap {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (W height degree priceDegree cost cap : ℕ) (multiplicity : I→ℕ)
    (span : wY*degree≤W) (seedRoom : q*degree≤height)
    (budget : Fintype.card (OrdRows multiplicity q height)<
      Fintype.card (Columns wY q W height degree))
    (fits : ∀ z∈S,W<∑ i∈Az z,multiplicity i)
    (capDegree : degree≤priceDegree)
    (cert : max (height:ℚ) (arklibBoundPowQ q priceDegree height)≤(cost:ℚ))
    (paid : cost≤cap) : FamilyPayment u₀ u₁ q S P Az cap := by
  classical
  let y := linePow u₀ u₁ q
  have fee : Fintype.card (OrdRows multiplicity q height)+
      (∅ : Finset I).card*(∑ l : Fin 0,(0-l.val))*(2*(height+1)+0*(degree+1)) <
      Fintype.card (Columns wY q W height degree) := by
    simpa only [Finset.card_empty,zero_mul,add_zero] using budget
  obtain ⟨G,Gn,Gd,Gz,Gspace,_,Gord,Gjets⟩ :=
    interpolate (w:=wY) (q:=q) (W:=W) (T:=height) (d:=degree) (s:=0) (H:=0)
      BinaryIRSProfile.domain y (B6407HybridP64.linePow_natDegree_le _ _ _)
      multiplicity (∅ : Finset I) (fun _ => 1) (by simp) (by simp)
      span seedRoom (by simp) (by simp) fee
  have roots (z : K) (hz : z∈S) : triEval G z (P z)=0 := by
    obtain ⟨d⟩ := native z hz
    have pd : (P z).natDegree≤wY := d.message ▸ d.D.hPdeg
    have load := fits z hz
    let mult (i : I) := if i∈Az z then multiplicity i else 0
    have pow (i : I) : (X-C (BinaryIRSProfile.domain i))^(mult i)∣triEval G z (P z) := by
      by_cases h : i∈Az z
      · simp only [mult,ite_eq_left h]
        by_cases ne : triEval G z (P z)=0
        · exact ne.symm ▸ dvd_zero _
        have hAz : i∈d.D.Az :=
          (congrArg (fun S : Finset I => i∈S) d.fitSet).mpr h
        have hP : (P z).eval (BinaryIRSProfile.domain i)=d.D.P.eval (BinaryIRSProfile.domain i) :=
          congrArg (fun p : K[X] => p.eval (BinaryIRSProfile.domain i)) d.message.symm
        have fitEq : (P z).eval (BinaryIRSProfile.domain i)=(y i).eval z :=
          hP.trans (((d.fullFits i).mp hAz).trans ((d.received i).trans (eval_linePow ..).symm))
        exact (le_rootMultiplicity_iff ne).mp (P64LineOrder.le_rootMultiplicity_triEval G
          (BinaryIRSProfile.domain i) z (y i) (P z) _ (Gord i) fitEq ne)
      · simp [mult,h]
    apply B6407MixedRegular.zero_of_root_orders BinaryIRSProfile.domain _ mult pow
    have total : (∑ i,mult i)=∑ i∈Az z,multiplicity i := by
      unfold mult
      rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    rw [total]
    exact (Gspace z (P z) pd).trans_lt load
  have t : SliceTicket u₀ u₁ q S P Az cost :=
    SliceTicket.ordinary G priceDegree height Gn (Gd.trans capDegree) Gz roots cert
  refine ⟨∅,1,fun _ => S,fun _ => cost,fun _ => le_rfl,?_,fun _ => t,?_⟩
  · intro z hz
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
  · simpa only [Finset.card_empty,zero_add,Fin.sum_univ_one] using paid

theorem ordinary_payment {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (W height degree cost cap : ℕ) (multiplicity : I→ℕ)
    (span : wY*degree≤W) (seedRoom : q*degree≤height)
    (budget : Fintype.card (OrdRows multiplicity q height)<
      Fintype.card (Columns wY q W height degree))
    (fits : ∀ z∈S,W<∑ i∈Az z,multiplicity i)
    (cert : max (height:ℚ) (arklibBoundPowQ q degree height)≤(cost:ℚ))
    (paid : cost≤cap) : FamilyPayment u₀ u₁ q S P Az cap :=
  ordinary_payment_with_degree_cap f S P Az native W height degree degree cost cap
    multiplicity span seedRoom budget fits le_rfl cert paid

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

end Merged_OrdinaryFamilyTickets6407
