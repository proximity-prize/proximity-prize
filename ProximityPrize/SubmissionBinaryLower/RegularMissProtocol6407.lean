import ProximityPrize.SubmissionBinaryLower.RegularMissNative6407
import ProximityPrize.SubmissionBinaryLower.LabelAlphabet6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407RegularMissProtocol

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6407Table4Common
open B6401PointSurplus (evalZContact_sum_kerD twOrdGE_evalZLocal_sum)
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ cLiftZ_wdeg cLiftZ_natDegree)
open B6407HybridP64 (A linePow eval_linePow)
open B6407HardScalarResidual (fits)
open B6407ScalarConcentration (distant)
open B6407ScalarShell (SmallAlphabet LowFits)
open B6407SpatialStationary (SpatialStationary)
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def UniformEven {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1) : Prop :=
  f.WF≤5506192 ∧ (∀ i,f.k i=2) ∧ ((F₀.coeff 1).coeff 4).derivative=0 ∧
    ∀ i,((F₀.coeff 1).coeff 4).eval (BinaryIRSProfile.domain i)≠0

theorem no_witness {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (lo : 5242874≤f.WF)
    (res : resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0) (kind : UniformEven F₀ f)
    (P : K[X]) (deg : P.natDegree≤wY) (many : A≤(fits u P).card) (shell : LowFits u P)
    (root : evalContact F₀ P=0) : False := by
  classical
  obtain ⟨wf,two,even,regular⟩ := kind
  have sp : evalZContact f.F 0=F₀ := by rw [lift,evalZContact_cLiftZ]
  let fc (e : KerDIdx wY f.WF 1) := (f.fc e).eval 0
  have eq : F₀=∑ e,cC (fc e)*kerDBasisPoly e.1 := by
    rw [←sp,f.eq,evalZContact_sum_kerD]
  have hd (i : ℕ) : (F₀.coeff i).natDegree=(f.F.coeff i).natDegree := by
    rw [lift,cLiftZ,coeff_map]
    exact (natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _).symm
  let D : KerD45Data := {
    W_F:=f.WF, hWF_lo:=by
      have wy : wY=1048575 := rfl
      omega
    hWF_hi:=by
      have wy : wY=1048575 := rfl
      omega
    f_coord:=fc
    y:=u
    k:=f.k
    hvan:=fun i => by
      have h := twOrdGE_evalZLocal_sum (BinaryIRSProfile.domain i) (linePow u (fun _=>0) 1 i) f.fc 0 (f.ord i)
      simpa only [eval_linePow,mul_zero,add_zero] using h
    P:=P
    hPdeg:=deg
    Az:=fits u P
    hAz_card:=many
    hagree:=fun i h => (Finset.mem_filter.mp h).2
    hFvan:=eq ▸ root
    hf1_deg:=eq ▸ ((hd 1).trans f.quartic)
    hRes_ne:=eq ▸ res }
  have DF : D.F=F₀ := by
    unfold KerD45Data.F
    dsimp only [D]
    exact eq.symm
  have dl : D.F.natDegree≤1 := by
    rw [DF]
    have h := f.slope
    rw [lift,cLiftZ_natDegree] at h
    exact h.le
  have inv : contactDeriv D.F=0 := by
    rw [DF,←sp,←B6401Main.evalZContact_contactDeriv,f.invariant]
    simp [evalZContact]
  have dw : wdeg wY D.F≤D.W_F := by
    rw [DF,←cLiftZ_wdeg,←lift]
    exact f.fw.le
  have a : D.gj 2=(F₀.coeff 1).coeff 4 := by
    have ea : D.f1.coeff 4=D.gj 2 := by simpa only [Fin.val_two] using D.f1_coeff_even 2
    rw [←ea,KerD45Data.f1,DF]
  have cp : (Finset.univ.filter fun i : I => D.P.eval (BinaryIRSProfile.domain i)=D.y i).card≤1482749 := by
    change (fits u P).card≤1482749
    exact Nat.le_of_lt_succ shell
  exact B6407RegularMissNative.uniform_excluded D dl inv dw (a.symm ▸ even) two
    (fun i => a.symm ▸ regular i) wf cp

def RemainingScalar : Prop :=
  ∀ (u : I → K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F₀ → 5242874≤f.WF → (f.WF:ℚ)/wY<28/5 →
    resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0 → B6407UniformProtocol.Outside f → ¬ SpatialStationary f →
    SmallAlphabet F₀ f → ¬UniformEven F₀ f →
    ∀ (S : Finset (K[X])) (anchor : K[X]),
      S.card=91681 → anchor∈S → (S.filter (distant u anchor)).card≤660 →
      (∀ P∈S,P.natDegree≤wY) → (∀ P∈S,A≤(fits u P).card) → (∀ P∈S,LowFits u P) →
      (∀ P∈S,evalContact F₀ P=0) → (∀ P∈S,G_val f.WF f.k (fits u P)<20972) →
      (∀ P∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (fits u P)) → False

theorem scalar_reduction (rest : RemainingScalar) : B6407ScalarShell.RemainingScalar := by
  intro u F₀ f lift lo hi res outside spatial small S anchor size mem close deg many shell roots gap den
  by_cases kind : UniformEven F₀ f
  · exact no_witness F₀ f lift lo res kind anchor (deg anchor mem) (many anchor mem)
      (shell anchor mem) (roots anchor mem)
  · exact rest u F₀ f lift lo hi res outside spatial small kind S anchor size mem close deg many shell roots gap den

theorem protocol_outside_uniform_even (labels : B6407LabelAlphabet.RemainingLabels)
    (band1b : B6407HardFactorResidual.Band1bLabels)
    (scalar : RemainingScalar) (band1bS : B6407HardScalarResidual.Band1bScalar) : ProtocolClaim 6408 78705137 268435456 :=
  B6407LabelAlphabet.protocol_low_charge labels band1b (scalar_reduction scalar) band1bS

end ProximityPrize.SubmissionBinaryLower.B6407RegularMissProtocol
