import ProximityPrize.SubmissionBinaryLower.ZeroMiddleHybridDebt6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceLowRepresentative6407
import ProximityPrize.SubmissionBinaryLower.ExteriorShapes6412Wide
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

structure ProfileWide where
  wf : ℤ
  tau : ℤ
  n0 : ℤ
  n1 : ℤ
  n3 : ℤ
  e2 : ℤ
  e1 : ℤ

def ProfileWide.counts (a : ProfileWide) : Fin 6→ℤ :=
  ![a.n0,a.n1-a.e1,a.e1,2097152-a.n0-a.n1-a.n3-a.e2,a.e2,a.n3]

noncomputable def nativeProfileWide {u₀ u₁ : BinaryIRSProfile.Index→BinaryIRSProfile.Field} {q : ℕ} {f : Model u₀ u₁ q}
    {z : BinaryIRSProfile.Field} {P : BinaryIRSProfile.Field[X]} {Az : Finset BinaryIRSProfile.Index}
    (d : NativeAt f z P Az) (tau : ℕ) : ProfileWide :=
  ⟨d.D.W_F,tau,d.D.n0,d.D.n1,d.D.n3,B6407H16Total.nativeExceptional d.D,(nativeFiniteOneSites d.D).card⟩

def momentFormulaWide (M : Fin 8→ℕ) (W T q h tau a : ℤ) : ℤ :=
  (W+a)*((T+1)*M 0-q*M 1-h*M 2)-(T+1)*M 3+q*M 4+h*M 5-
    tau*((T+1)*M 2-q*M 6-h*M 7)

def cornerHeightWide (q : ℕ) (c : Fin 3) : ℕ := ![5*q,40*q,40*q] c
def cornerSpectralWide (q : ℕ) (c : Fin 3) : ℕ := ![0,0,35*q] c

abbrev plan6412Wide : Plan := ⟨5157,2913,1010,12395,0,628000000,0,0,497⟩
abbrev selectedPlan12Wide (_ : Bool) : Plan := plan6412Wide
def planWidth12Wide (tag : Bool) (n : Fin 6→ℤ) : ℤ :=
  let p := selectedPlan12Wide tag
  2*(p.base*1481386+∑ c,n c*classMiss p c+(p.b+p.boost)*n 5)-1

def sourceMoments12Wide (_ : Bool) : Fin 8→ℕ := ![36115746,276420889398,4121864656,289847981506951188,2730141023561323729380,59868420695129940712,57095038218400,6004525807280]

def cofactorMoments12Wide (_ : Bool) : Fin 8→ℕ := ![36091700,276146618076,4117621872,289560387508547876,2726544173818089903208,59787366613182665912,57017738936704,5996286320752]
def primaryCoeff12Wide (_ : Bool) (c : Fin 6) : ℤ×ℤ×ℤ := ![(9362873,36626829070,-51673235731),(29277820,36606914123,-151829393209),(29277820,36606914123,-151829393209),(67409362,59663317846,-405278921157),(57898855,47199804835,-322052404974),(93195909,59637531299,-560046830235)] c
def regularUnits12Wide (_ : Bool) : Fin 6→ℤ := ![0,0,0,6064040,0,0]
def tailColumns12Wide (_ : Bool) : Fin 6→ℤ := ![0,0,0,0,1818026,0]
def tailSpectral12Wide (_ : Bool) : Fin 6→ℤ := ![0,0,0,0,30721527186,0]
def debtFormula12Wide (tag : Bool) (q H : ℕ) (n : Fin 6→ℤ) : ℤ :=
  let p := selectedPlan12Wide tag
  let T : ℤ := q*p.seed
  ∑ c,(n c*((primaryCoeff12Wide tag c).1*(T+1)+(primaryCoeff12Wide tag c).2.1*H+(primaryCoeff12Wide tag c).2.2*q+
    regularUnits12Wide tag c*(T+(p.s:ℤ)*H+1)+tailColumns12Wide tag c*(T+1)+tailSpectral12Wide tag c*H))

def rawMargin12Wide (tag : Bool) (q H h : ℕ) (a : ProfileWide) : ℤ :=
  let p := selectedPlan12Wide tag
  let W := planWidth12Wide tag a.counts
  let T : ℤ := q*p.seed
  momentFormulaWide (sourceMoments12Wide tag) W T q h a.tau 1-
    momentFormulaWide (cofactorMoments12Wide tag) (W-a.wf) (T-H) q h a.tau 2-2*debtFormula12Wide tag q H a.counts

def exteriorUnits6412Wide (_ : Bool) : ℕ := 16444792

theorem exteriorUnits_eq6412Wide (tag : Bool) :
    (∑ i : Fin 728, ((selectedPlan12Wide tag).J+3*(selectedPlan12Wide tag).s+4*i.val+1)) = exteriorUnits6412Wide tag := by
  have total (a : ℕ) : (∑ i : Fin 728, (a+4*i.val+1)) = 728*(a+1)+4*(728*727/2) := by
    have eq (i : Fin 728) : a+4*i.val+1 = (a+1)+4*i.val := by omega
    simp only [eq,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    rw [Finset.sum_fin_eq_sum_range]
    have cut : (∑ i ∈ Finset.range 728, if h : i<728 then (⟨i,h⟩ : Fin 728).val else 0) =
        ∑ i ∈ Finset.range 728, i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.mem_range.mp hi]
    rw [cut,Finset.sum_range_id]
    omega
  rw [total]
  cases tag <;> decide

def exteriorSlope6412Wide (M : Fin 8→ℕ) (T q h : ℤ) : ℤ :=
  (T+1)*M 0-q*M 1-h*M 2

def exteriorDelta6412Wide (tag : Bool) (q H h : ℕ) : ℤ :=
  let p := selectedPlan12Wide tag
  let T : ℤ := q*p.seed
  1456*(exteriorSlope6412Wide (sourceMoments12Wide tag) T q h -
       exteriorSlope6412Wide (cofactorMoments12Wide tag) (T-H) q h) -
  2*(exteriorUnits6412Wide tag:ℤ)*(T+(p.s:ℤ)*H+1)

def exteriorRaw6412Wide (tag : Bool) (q H h : ℕ) (a : ProfileWide) (r : ℤ) : ℤ :=
  rawMargin12Wide tag q H h a + exteriorDelta6412Wide tag q H h * r

def ExteriorLowerPass6412Wide (tag : Bool) (a : ProfileWide) (r:ℤ) : Prop :=
  let p:=selectedPlan12Wide tag
  let W:=planWidth12Wide tag a.counts+1456*r
  1048575*((p.J:ℤ)+p.s)+a.tau*p.s≤W ∧
  1048575*((p.J:ℤ)+p.s-5)+a.tau*(p.s-1)≤W-a.wf ∧
  ∀ q : ℕ,q=1 ∨ q=2 → ∀ c : Fin 3, 0<exteriorRaw6412Wide tag q (cornerHeightWide q c) (cornerSpectralWide q c) a r
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
