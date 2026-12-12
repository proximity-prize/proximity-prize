import ProximityPrize.SubmissionBinaryLower.ZeroMiddleHybridDebt6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceLowRepresentative6407
import ProximityPrize.SubmissionBinaryLower.ExteriorShapes6412
import ProximityPrize.SubmissionBinaryLower.ExteriorRemainder6411
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407GradedShear B6401ContactKerD B6402LocalMoments B6402ExceptionalSystem
open B6402HardFactor B6407NativeLabelAssembly B6407NativePlace
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 4500000

structure Profile where
  wf : ℤ
  tau : ℤ
  n0 : ℤ
  n1 : ℤ
  n3 : ℤ
  e2 : ℤ
  e1 : ℤ

def Profile.counts (a : Profile) : Fin 6→ℤ :=
  ![a.n0,a.n1-a.e1,a.e1,2097152-a.n0-a.n1-a.n3-a.e2,a.e2,a.n3]

noncomputable def nativeProfile {u₀ u₁ : BinaryIRSProfile.Index→BinaryIRSProfile.Field} {q : ℕ} {f : Model u₀ u₁ q}
    {z : BinaryIRSProfile.Field} {P : BinaryIRSProfile.Field[X]} {Az : Finset BinaryIRSProfile.Index}
    (d : NativeAt f z P Az) (tau : ℕ) : Profile :=
  ⟨d.D.W_F,tau,d.D.n0,d.D.n1,d.D.n3,B6407H16Total.nativeExceptional d.D,(nativeFiniteOneSites d.D).card⟩

def momentFormula (M : Fin 8→ℕ) (W T q h tau a : ℤ) : ℤ :=
  (W+a)*((T+1)*M 0-q*M 1-h*M 2)-(T+1)*M 3+q*M 4+h*M 5-
    tau*((T+1)*M 2-q*M 6-h*M 7)

def cornerHeight (q : ℕ) (c : Fin 3) : ℕ := ![5*q,40*q,40*q] c
def cornerSpectral (q : ℕ) (c : Fin 3) : ℕ := ![0,0,35*q] c

abbrev plan6412 : Plan := ⟨7510,3950,1510,17850,0,620000000,0,0,350⟩
abbrev selectedPlan12 (_ : Bool) : Plan := plan6412
def planWidth12 (tag : Bool) (n : Fin 6→ℤ) : ℤ :=
  let p := selectedPlan12 tag
  2*(p.base*1481546+∑ c,n c*classMiss p c+(p.b+p.boost)*n 5)-1

def sourceMoments12 (_ : Bool) : Fin 8→ℕ := ![70520376,768654471525,10275547775,805991723219211150,10844900053526690986425,213610747023690267275,203715306452775,20296778669025]

def cofactorMoments12 (_ : Bool) : Fin 8→ℕ := ![70486727,768111489019,10267746525,805422365439673927,10834769659717510975919,213400123366851188625,203514439859875,20276235374725]
def primaryCoeff12 (_ : Bool) (c : Fin 6) : ℤ×ℤ×ℤ := ![(20105275,105673892900,-154287541900),(59700000,105634298175,-438611947175),(59700000,105634298175,-438611947175),(137578916,174370109814,-1183457114248),(107756476,119932531874,-817817342248),(189085333,174318603397,-1628672743367)] c
def regularUnits12 (_ : Bool) : Fin 6→ℤ := ![0,0,0,12517900,0,0]
def tailColumns12 (_ : Bool) : Fin 6→ℤ := ![0,0,0,0,1566075,0]
def tailSpectral12 (_ : Bool) : Fin 6→ℤ := ![0,0,0,0,35845993575,0]
def debtFormula12 (tag : Bool) (q H : ℕ) (n : Fin 6→ℤ) : ℤ :=
  let p := selectedPlan12 tag
  let T : ℤ := q*p.seed
  ∑ c,(n c*((primaryCoeff12 tag c).1*(T+1)+(primaryCoeff12 tag c).2.1*H+(primaryCoeff12 tag c).2.2*q+
    regularUnits12 tag c*(T+(p.s:ℤ)*H+1)+tailColumns12 tag c*(T+1)+tailSpectral12 tag c*H))

def rawMargin12 (tag : Bool) (q H h : ℕ) (a : Profile) : ℤ :=
  let p := selectedPlan12 tag
  let W := planWidth12 tag a.counts
  let T : ℤ := q*p.seed
  momentFormula (sourceMoments12 tag) W T q h a.tau 1-
    momentFormula (cofactorMoments12 tag) (W-a.wf) (T-H) q h a.tau 2-2*debtFormula12 tag q H a.counts

def exteriorUnits6412 (_ : Bool) : ℕ := 19826560

theorem exteriorUnits_eq6412 (tag : Bool) :
    (∑ i : Fin 640, ((selectedPlan12 tag).J+3*(selectedPlan12 tag).s+4*i.val+1)) = exteriorUnits6412 tag := by
  have total (a : ℕ) : (∑ i : Fin 640, (a+4*i.val+1)) = 640*(a+1)+4*(640*639/2) := by
    have eq (i : Fin 640) : a+4*i.val+1 = (a+1)+4*i.val := by omega
    simp only [eq,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    rw [Finset.sum_fin_eq_sum_range]
    have cut : (∑ i ∈ Finset.range 640, if h : i<640 then (⟨i,h⟩ : Fin 640).val else 0) =
        ∑ i ∈ Finset.range 640, i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.mem_range.mp hi]
    rw [cut,Finset.sum_range_id]
    omega
  rw [total]
  cases tag <;> decide

def exteriorSlope6412 (M : Fin 8→ℕ) (T q h : ℤ) : ℤ :=
  (T+1)*M 0-q*M 1-h*M 2

def exteriorDelta6412 (tag : Bool) (q H h : ℕ) : ℤ :=
  let p := selectedPlan12 tag
  let T : ℤ := q*p.seed
  1280*(exteriorSlope6412 (sourceMoments12 tag) T q h -
       exteriorSlope6412 (cofactorMoments12 tag) (T-H) q h) -
  2*(exteriorUnits6412 tag:ℤ)*(T+(p.s:ℤ)*H+1)

def exteriorRaw6412 (tag : Bool) (q H h : ℕ) (a : Profile) (r : ℤ) : ℤ :=
  rawMargin12 tag q H h a + exteriorDelta6412 tag q H h * r

def ExteriorLowerPass6412 (tag : Bool) (a : Profile) (r:ℤ) : Prop :=
  let p:=selectedPlan12 tag
  let W:=planWidth12 tag a.counts+1280*r
  1048575*((p.J:ℤ)+p.s)+a.tau*p.s≤W ∧
  1048575*((p.J:ℤ)+p.s-5)+a.tau*(p.s-1)≤W-a.wf ∧
  ∀ q : ℕ,q=1 ∨ q=2 → ∀ c : Fin 3, 0<exteriorRaw6412 tag q (cornerHeight q c) (cornerSpectral q c) a r
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
