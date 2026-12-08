import ProximityPrize.SubmissionBinaryLower.TangentCapture6407
import ProximityPrize.SubmissionBinaryLower.ZeroMiddleLabels6407
set_option Elab.async false

-- merged module TangentLabels6407
section Merged_TangentLabels6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6407Table4Common B6407OffPlaneTangent
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open B6407GradedTailBox (InBox)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

private theorem complement_card {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) :
    Fintype.card {i : ι // i∉s}+s.card=Fintype.card ι := by
  have h := Fintype.card_congr (Equiv.sumCompl (fun i => i∈s))
  rw [Fintype.card_sum,Fintype.card_coe,add_comm] at h
  exact h

/-- This receipt describes the retained native syzygy and exact local order
at one fixed site and seed. It does not depend on the chosen fitting graph. -/
def OffPlaneAt {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (z : K) (i : I) : Prop :=
  ∃ (D : KerD45Data) (p c b : K[X]),
    D.F=evalZContact f.F z ∧ D.y i=u₀ i+z^q*u₁ i ∧
    (∀ j : Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0) ∧
    (shifted p c b (BinaryIRSProfile.domain i) (D.y i)).eval (BinaryIRSProfile.domain i^2)≠0 ∧
    D.k i=2 ∧ D.F=(C D.f0+C D.f1*X : ContactPoly K) ∧
    ¬twOrdGE (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1)

noncomputable def siteTangent {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) :=
  seedEquation f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)

private theorem receipt_roots {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (z : K) (i : I)
    (receipt : OffPlaneAt f z i) :
    let G := (siteTangent f i).map (evalRingHom z)
    G≠0 ∧ ∀ P : K[X],P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i →
      evalContact (evalZContact f.F z) P=0 →
      G.eval ((taylor (BinaryIRSProfile.domain i) P).coeff 1)=0 := by
  intro G
  obtain ⟨D,p,c,b,df,y,syz,off,two,shape,exactOrder⟩ := receipt
  obtain ⟨ne,_,roots⟩ := seedEquation_original_roots f D z i df y p c b syz off two shape exactOrder
  exact ⟨ne,fun P fit van => (mem_roots ne).mp (Multiset.mem_toFinset.mp (roots P fit van))⟩

end ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation

end Merged_TangentLabels6407

-- merged module TangentGenericSupply6407
section Merged_TangentGenericSupply6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree B6402PrimarySystem
open B6407Table4Common B6401ResLineOrd B6402LocalInput
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open B6401ListAndMCA (evalZBiPoly)
open B6401PointSurplus (evalZContact_sum_kerD resY_f0_f1_ne_zero_of_irred_deg1)
open B6401FactorBound (PjZ CjZ BjZ resultant_54_ne_zero card_evalZBiPoly_natDegree_lt_le
  card_evalZ_poly_eq_zero_le degZ_resultant_biPoly_le)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "Fld" => BinaryIRSProfile.Field
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

lemma map_PjZ {W_F : ℕ} (f_coord : KerDIdx wY W_F 1 → Polynomial Fld) (j : Fin 3) (z : Fld)
    (D : KerD45Data) (hWF : D.W_F = W_F)
    (hfc : ∀ e : KerDIdx wY W_F 1, (f_coord e).eval z = D.f_coord ⟨e.1, hWF ▸ e.2⟩) :
    (PjZ f_coord j).map (Polynomial.evalRingHom z) = D.Pj j := by
  subst hWF
  unfold PjZ KerD45Data.Pj
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl; intro e _
  split_ifs
  · rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, hfc e]
  · rw [Polynomial.map_zero]

lemma map_CjZ {W_F : ℕ} (f_coord : KerDIdx wY W_F 1 → Polynomial Fld) (j : Fin 3) (z : Fld)
    (D : KerD45Data) (hWF : D.W_F = W_F)
    (hfc : ∀ e : KerDIdx wY W_F 1, (f_coord e).eval z = D.f_coord ⟨e.1, hWF ▸ e.2⟩) :
    (CjZ f_coord j).map (Polynomial.evalRingHom z) = D.Cj j := by
  subst hWF
  unfold CjZ KerD45Data.Cj
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl; intro e _
  split_ifs
  · rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, hfc e]
  · rw [Polynomial.map_zero]

lemma map_BjZ {W_F : ℕ} (f_coord : KerDIdx wY W_F 1 → Polynomial Fld) (j : Fin 3) (z : Fld)
    (D : KerD45Data) (hWF : D.W_F = W_F)
    (hfc : ∀ e : KerDIdx wY W_F 1, (f_coord e).eval z = D.f_coord ⟨e.1, hWF ▸ e.2⟩) :
    (BjZ f_coord j).map (Polynomial.evalRingHom z) = D.Bj j := by
  subst hWF
  unfold BjZ KerD45Data.Bj
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl; intro e _
  split_ifs
  · rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, hfc e]
  · rw [Polynomial.map_zero]

/-- A scalar seed polynomial recording whether the shifted section of the
generic coefficient plane vanishes at the fixed receiver node. -/
noncomputable def seedSection {u₀ u₁ : I→K} {q : ℕ}
    (p c b : K[X][X]) (i : I) : K[X] :=
  (b+C (C (BinaryIRSProfile.domain i))*c+C (linePow u₀ u₁ q i)*p).eval
    (C (BinaryIRSProfile.domain i^2))

theorem seedSection_specialize {u₀ u₁ : I→K} {q : ℕ}
    (p c b : K[X][X]) (i : I) (z : K) :
    (seedSection (u₀:=u₀) (u₁:=u₁) (q:=q) p c b i).eval z =
      (B6407OffPlaneTangent.shifted (p.map (evalRingHom z)) (c.map (evalRingHom z))
        (b.map (evalRingHom z)) (BinaryIRSProfile.domain i) (u₀ i+z^q*u₁ i)).eval
          (BinaryIRSProfile.domain i^2) := by
  let t := b+C (C (BinaryIRSProfile.domain i))*c+C (linePow u₀ u₁ q i)*p
  have eq := Polynomial.eval_map_apply (p:=t) (f:=evalRingHom z) (C (BinaryIRSProfile.domain i^2))
  simpa [seedSection,B6407OffPlaneTangent.shifted,t,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_C,eval_linePow] using eq.symm

noncomputable def pivot {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (a b j : ℕ) : K[X] :=
  (twCoeff (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc) a b).coeff j

theorem pivot_exists {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    ∃ a b j : I→ℕ,∀ i,a i+b i=f.k i ∧ pivot f i (a i) (b i) (j i)≠0 := by
  have each (i : I) : ∃ a b j,a+b=f.k i ∧ pivot f i a b j≠0 := by
    obtain ⟨a,b,sum,ne⟩ := f.exactOrd i
    by_contra! no
    apply ne
    apply Polynomial.ext
    intro j
    exact (no a b j sum).trans (coeff_zero _).symm
  choose a b j h using each
  exact ⟨a,b,j,h⟩

theorem pivot_degree {u₀ u₁ : I→K} {q H : ℕ} (f : Model u₀ u₁ q) (hf : mixed q f.F≤H)
    (i : I) (a b j : ℕ) : (pivot f i a b j).natDegree≤H := by
  unfold pivot twCoeff
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra nz
  have cap := factor_series (by decide : 0<wY) (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q i) f.fc f.F f.eq hf f.degree a
  have goal := cap.seed j b n nz
  simp only [zero_mul,zero_add,one_mul] at goal
  omega

theorem supply_at_retained_seed {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (lo : 5242874≤f.WF) (hi : f.WF≤5872020)
    (p c b : K[X][X]) (syz : ∀ j : Fin 3,p*PjZ f.fc j+c*CjZ f.fc j+b*BjZ f.fc j=0)
    (z : K) (P : K[X]) (Az : Finset I)
    (pd : P.natDegree≤wY) (pa : A≤Az.card)
    (fit : ∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (van : evalContact (evalZContact f.F z) P=0)
    (quart : (evalZBiPoly (f.F.coeff 1) z).natDegree=4)
    (res : resultant (evalZBiPoly (f.F.coeff 0) z) (evalZBiPoly (f.F.coeff 1) z) 5 4≠0)
    (i : I) (hk : f.k i=2)
    (off : (seedSection (u₀:=u₀) (u₁:=u₁) (q:=q) p c b i).eval z≠0)
    (j₁ j₂ j₃ : ℕ) (tot : j₁+j₂=f.k i) (pivotLive : (pivot f i j₁ j₂ j₃).eval z≠0) :
    OffPlaneAt f z i := by
  let D := (B6407ZeroMiddle.retained_data f lo hi z P Az pd pa fit van quart res).val
  have W : D.W_F=f.WF := rfl
  have fc (e : KerDIdx wY f.WF 1) :
      (f.fc e).eval z=D.f_coord ⟨e.val,by rw [W]; exact e.property⟩ := rfl
  have yd : D.y i=u₀ i+z^q*u₁ i := rfl
  have kd : D.k i=f.k i := rfl
  have df : D.F=evalZContact f.F z := by
    rw [f.eq,evalZContact_sum_kerD,KerD45Data.F]
    rfl
  have sd (j : Fin 3) : (p.map (evalRingHom z))*D.Pj j+
      (c.map (evalRingHom z))*D.Cj j+(b.map (evalRingHom z))*D.Bj j=0 := by
    have h := congrArg (Polynomial.map (evalRingHom z)) (syz j)
    simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_zero,map_PjZ f.fc j z D W fc,
      map_CjZ f.fc j z D W fc,map_BjZ f.fc j z D W fc] using h
  have slope : D.F.natDegree≤1 := by
    rw [df]
    unfold evalZContact
    exact natDegree_map_le.trans f.slope.le
  have shape : D.F=(C D.f0+C D.f1*X : ContactPoly K) := by
    apply Polynomial.ext
    intro j
    rcases j with _|⟨j⟩
    · simp [KerD45Data.f0,KerD45Data.f1]
    rcases j with _|⟨j⟩
    · simp [KerD45Data.f0,KerD45Data.f1,coeff_mul_X]
    rw [coeff_eq_zero_of_natDegree_lt (slope.trans_lt (by omega))]
    simp [coeff_mul_X]
  have evalLocal :
      evalZLocal (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc) z=
        ∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val := by
    unfold localized
    rw [show (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val)=
        ∑ e : KerDIdx wY f.WF 1,locC ((f.fc e).eval z)*
          kerDLocalPoly (BinaryIRSProfile.domain i) (u₀ i+z^q*u₁ i) e.val from rfl]
    unfold evalZLocal
    rw [Polynomial.map_sum]
    apply Finset.sum_congr rfl
    intro e _
    change evalZLocal (locC (f.fc e)*kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q i) e.val) z=_
    rw [evalZLocal_mul,evalZLocal_locC,evalZLocal_kerDLocalPoly,eval_linePow]
  have pivotEq := congrArg (fun Q : LocalPoly K => (twCoeff Q j₁ j₂).coeff j₃) evalLocal
  have px :
      (pivot f i j₁ j₂ j₃).eval z=
        (twCoeff (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val)
          j₁ j₂).coeff j₃ := by
    simpa only [evalZLocal,twCoeff,pivot,coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom] using pivotEq
  have exactOrder : ¬twOrdGE (∑ e,locC (D.f_coord e)*kerDLocalPoly
      (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1) := by
    intro o
    apply pivotLive
    rw [px,o j₁ j₂ (by rw [kd,←tot]; omega),coeff_zero]
  refine ⟨D,p.map (evalRingHom z),c.map (evalRingHom z),b.map (evalRingHom z),df,yd,sd,?_,kd.trans hk,shape,exactOrder⟩
  rw [yd,←seedSection_specialize (u₀:=u₀) (u₁:=u₁) (q:=q)]
  exact off

end ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation

end Merged_TangentGenericSupply6407
