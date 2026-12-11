import ProximityPrize.SubmissionBinaryLower.ZeroMiddleHybridAffine6407
import ProximityPrize.SubmissionBinaryLower.ExteriorShapes6412
import ProximityPrize.SubmissionBinaryLower.ExteriorRemainder6411
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open B6407GradedShear B6401ContactKerD B6402LocalMoments B6402ExceptionalSystem
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 4500000

abbrev plan6412 : Plan := ⟨7470,3950,1470,17930,0,1000000000,0,0,0⟩
abbrev selectedPlan12 (_ : Bool) : Plan := plan6412
def planWidth12 (tag : Bool) (n : Fin 6→ℤ) : ℤ :=
  let p := selectedPlan12 tag
  2*(p.base*1481948+∑ c,n c*classMiss p c+(p.b+p.boost)*n 5)-1

def sourceMoments12 (_ : Bool) : Fin 8→ℕ := ![70836416,774932685165,10275547775,812574900462674150,10976107679553340123425,214472721624343917275,204537350274775,20296778669025]

def cofactorMoments12 (_ : Bool) : Fin 8→ℕ := ![70802687,774386691619,10267746525,812002385382184887,10965884627829264619519,214261443551847338625,204335859581875,20276235374725]
def primaryCoeff12 (_ : Bool) (c : Fin 6) : ℤ×ℤ×ℤ := ![(20105275,105673892900,-154287541900),(59700000,105634298175,-438611947175),(59700000,105634298175,-438611947175),(136505756,172316014354,-1169504039848),(99286826,105594711349,-722841580248),(187696213,172264823897,-1609988167967)] c
def regularUnits12 (_ : Bool) : Fin 6→ℤ := ![0,0,0,12362700,0,0]
def debtFormula12 (tag : Bool) (q H : ℕ) (n : Fin 6→ℤ) : ℤ :=
  let p := selectedPlan12 tag
  let T : ℤ := q*p.seed
  ∑ c,(n c*((primaryCoeff12 tag c).1*(T+1)+(primaryCoeff12 tag c).2.1*H+(primaryCoeff12 tag c).2.2*q+
    regularUnits12 tag c*(T+(p.s:ℤ)*H+1)+tailColumns tag c*(T+1)+tailSpectral tag c*H))

def rawMargin12 (tag : Bool) (q H h : ℕ) (a : Profile) : ℤ :=
  let p := selectedPlan12 tag
  let W := planWidth12 tag a.counts
  let T : ℤ := q*p.seed
  momentFormula (sourceMoments12 tag) W T q h a.tau 1-
    momentFormula (cofactorMoments12 tag) (W-a.wf) (T-H) q h a.tau 2-2*debtFormula12 tag q H a.counts

def exteriorUnits6412 (tag : Bool) : ℕ := 16294400

theorem exteriorUnits_eq6412 (tag : Bool) :
    (∑ i : Fin 512, ((selectedPlan12 tag).J+3*(selectedPlan12 tag).s+8*i.val+1)) = exteriorUnits6412 tag := by
  have total (a : ℕ) : (∑ i : Fin 512, (a+8*i.val+1)) = 512*(a+1)+8*(512*511/2) := by
    have eq (i : Fin 512) : a+8*i.val+1 = (a+1)+8*i.val := by omega
    simp only [eq,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    rw [Finset.sum_fin_eq_sum_range]
    have cut : (∑ i ∈ Finset.range 512, if h : i<512 then (⟨i,h⟩ : Fin 512).val else 0) =
        ∑ i ∈ Finset.range 512, i := by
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
  1024*(exteriorSlope6412 (sourceMoments12 tag) T q h -
       exteriorSlope6412 (cofactorMoments12 tag) (T-H) q h) -
  2*(exteriorUnits6412 tag:ℤ)*(T+(p.s:ℤ)*H+1)

def exteriorRaw6412 (tag : Bool) (q H h : ℕ) (a : Profile) (r : ℤ) : ℤ :=
  rawMargin12 tag q H h a + exteriorDelta6412 tag q H h * r

def ExteriorLowerPass6412 (tag : Bool) (a : Profile) (r:ℤ) : Prop :=
  let p:=selectedPlan12 tag
  let W:=planWidth12 tag a.counts+1024*r
  1048575*((p.J:ℤ)+p.s)+a.tau*p.s≤W ∧
  1048575*((p.J:ℤ)+p.s-5)+a.tau*(p.s-1)≤W-a.wf ∧
  ∀ q : ℕ,q=1 ∨ q=2 → ∀ c : Fin 3, 0<exteriorRaw6412 tag q (cornerHeight q c) (cornerSpectral q c) a r
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
