import ProximityPrize.SubmissionLower.CP_MidJoinStockWindow
import ProximityPrize.SubmissionLower.Z6969PoleFast
set_option Elab.async false

-- merge9 module CP_MidJoinStockGrade
section Merged_CP_MidJoinStockGrade

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.MidJoinStockGrade

open Research6966
open Research6969.SpreadCatalogue (shape)
open K1_14 (L Equation SeedBound)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField Surface Parent)
open K1_14_2_2_2_1 (seedDegree)
open MidJoinStockWindow

private def row (i : Fin 2) : Request := ![
  ⟨⟨⟨1000,1387,310,9763⟩,30783290736640,104562377615⟩,38,2,1,256983,57⟩,
  ⟨⟨⟨2800,3901,868,35655⟩,673724585476096,6495179396324⟩,119,3,1,385475,48⟩] i

private def ends (i : Fin 2) : List ℕ :=
  ![[2436,2447,2477,2559,2579], [2433,2436,2443,2462,2511,2579]] i

private theorem checks (i : Fin 2) : Cover (Triangular (row i)) 2579 2433 (ends i) := by
  fin_cases i
  · exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
      by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
      by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
      by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
      by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩
  · exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
      by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
      by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
      by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
      by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
      by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

private theorem fits (i : Fin 2) : TerminalWitness.Fits (row i) 2433 2579 shape := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · have core := P1_7_1_2.six_nodeRows (row i).shape
      (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    have n : 262144*P1_7_1_2.sixPerNode ((row i).shape.m-2*(row i).shape.J)
        (row i).shape.J = 6*(row i).bank.nodeRows := by fin_cases i <;> decide
    rw [n] at core
    change P1_7_1.nodeRows (row i).shape = (row i).bank.nodeRows
    omega
  · fin_cases i <;> exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · fin_cases i <;> decide
  · unfold TerminalBanks.inside; fin_cases i <;> decide
  · fin_cases i <;> decide
  · fin_cases i <;> rfl
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · unfold Lower6960.HelperSource.WidthGuard; fin_cases i <;> decide

/-- These two rows replace the three marked cells that formerly required
the short-word, degree-under-64 branch. At height 2579 the ordinary tariff
can therefore use the existing wider tame band with degree under 48. -/
theorem bound {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : K1.I → L)
    (lo : 2433 ≤ h) (hi : h ≤ 2579)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (phys : HelperPhysicalModel.Model crt N.poly) (i : Fin 2)
    (degree : G.graphDegree = i.val+2)
    (low : (![57,48] : Fin 2 → ℕ) i ≤ seedDegree N.poly)
    (high : ∀ j, SeedBound (N.poly.coeff j) 64)
    {S : Finset Surface} {H : Equation} (project : NativeWitnessBank.witnessed N S H)
    (geo : ∀ q∈S, Parent q) (pass : ∀ q∈S, TerminalBanks.Pass crt word 179720 shape q) :
    H.natDegree ≤ (![43,46] : Fin 2 → ℕ) i ∧
      K1_14_4.seedDegree H ≤ (![759,760] : Fin 2 → ℕ) i := by
  have degree' : G.graphDegree=(row i).jet := degree.trans (by fin_cases i <;> rfl)
  have low' : (row i).seed≤seedDegree N.poly := by
    have same : (row i).seed = (![57,48] : Fin 2 → ℕ) i := by fin_cases i <;> rfl
    rwa [same]
  have seeded : K1_14_2.UsesSeed N.poly := by
    have pos := (show 0<(row i).seed by fin_cases i <;> decide).trans_le low'
    unfold K1_14_2.UsesSeed
    by_contra! lost
    exact (Nat.not_le_of_lt pos) ((K1_14_2_2_2_1.seedDegree_le N.poly 0).mpr lost)
  have raw := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-h) (by omega)
  rw [HelperWeightCap.native_degree N gp, NativeGraphMarks.slope_degree N gp, degree] at raw
  have floor : (row i).weight ≤ (131071-2579)*(i.val+2)-1 := by fin_cases i <;> decide
  have grow := Nat.mul_le_mul_right (i.val+2) (Nat.sub_le_sub_left hi 131071)
  have physFit : (131071-h)*(i.val+2)-1 ≤
      RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw := by omega
  have physical := floor.trans ((Nat.sub_le_sub_right grow _).trans physFit)
  obtain ⟨ord,seed⟩ := TerminalWitness.triangular (fits i) (checks i) lo hi (by omega) (by omega)
    crt word N gp phys project degree' seeded physical low' high geo pass
  have ordBound : H.natDegree ≤
      ((row i).shape.B+(G.graphDegree-1)*(row i).shape.J)/((row i).reserve+1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos (row i).reserve)).mpr
    (by simpa only [Nat.mul_comm H.natDegree] using ord)
  have seedBound : K1_14_4.seedDegree H ≤
      ((row i).shape.U+(row i).shape.J*64)/((row i).reserve+1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos (row i).reserve)).mpr
    (by simpa only [Nat.mul_comm (K1_14_4.seedDegree H)] using seed)
  rw [degree'] at ordBound
  exact ⟨ordBound.trans (by fin_cases i <;> decide),seedBound.trans (by fin_cases i <;> decide)⟩

#print axioms bound

end Checkpoint.MidJoinStockGrade

end Merged_CP_MidJoinStockGrade

-- merge9 module CP_MidJoinStockBounds
section Merged_CP_MidJoinStockBounds

set_option Elab.async false

namespace Checkpoint.MidJoinStockBounds
noncomputable section
open Research6966 Research6969
open K1_14 (L FX Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_2_2_2_1 (seedDegree)
open K1_14_3 (Surface Parent SeedField)
open PadeNativeQuotient (Native)
open Checkpoint.MidJoinStockWindow
open Finset
set_option maxRecDepth 8500
set_option maxHeartbeats 1300000

structure Source (first last:ℕ) where
  row:Request
  fits:TerminalWitness.Fits row first last SpreadCatalogue.shape
  cover:∃endpoints,Cover (Triangular row) last first endpoints

structure Cap where
  grade:ℕ
  seed:ℕ

def step {first last} (c:Cap) (t:Source first last) (a l wt:ℕ) (high:Option ℕ):Cap:=
  if t.row.jet=a ∧ 0<t.row.seed ∧ t.row.seed≤l ∧ t.row.weight≤wt then
    ⟨min c.grade ((t.row.shape.B+(a-1)*t.row.shape.J)/(t.row.reserve+1)),
     match high with
     | some v=>min c.seed ((t.row.shape.U+t.row.shape.J*v)/(t.row.reserve+1))
     | none=>c.seed⟩
  else c

def run {first last:ℕ} (a l wt:ℕ) (high:Option ℕ):List (Source first last)→Cap→Cap
  | [],c=>c
  | t::ts,c=>run a l wt high ts (step c t a l wt high)

theorem sound {first last:ℕ} (ts:List (Source first last)) {a lo wt h:ℕ} {high:Option ℕ} {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L) (hp:0<h) (hl:h≤131070) (earlier:first≤h) (later:h≤last)
    {S:Finset Surface} (geo:∀q∈S,Parent q) (pass:∀q∈S,TerminalBanks.Pass Crt word 179720 SpreadCatalogue.shape q)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (deg:G.graphDegree=a)
    {H:Equation} (on:NativeWitnessBank.witnessed N S H) (low:lo≤seedDegree N.poly)
    (up:∀v,high=some v→seedDegree N.poly≤v)
    (phys:HelperPhysicalModel.Model Crt N.poly) (physical:wt≤RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw)
    (c:Cap) (grade:H.natDegree≤c.grade) (seed:K1_14_4.seedDegree H≤c.seed):
    H.natDegree≤(run a lo wt high ts c).grade ∧ K1_14_4.seedDegree H≤(run a lo wt high ts c).seed:=by
  induction ts generalizing c with
  | nil=>exact ⟨grade,seed⟩
  | cons t ts ih=>
    have all (fits:t.row.jet=a ∧ 0<t.row.seed ∧ t.row.seed≤lo ∧ t.row.weight≤wt) (v:ℕ) (cap:seedDegree N.poly≤v):
        H.natDegree≤(t.row.shape.B+(a-1)*t.row.shape.J)/(t.row.reserve+1) ∧
        K1_14_4.seedDegree H≤(t.row.shape.U+t.row.shape.J*v)/(t.row.reserve+1):=by
      obtain ⟨ends,cert⟩:=t.cover
      obtain ⟨same,pos,floor,weight⟩:=fits
      have lower:=floor.trans low
      have use : K1_14_2.UsesSeed N.poly := by
        unfold K1_14_2.UsesSeed
        by_contra! lost
        exact (Nat.not_le_of_lt (pos.trans_le lower))
          ((K1_14_2_2_2_1.seedDegree_le N.poly 0).mpr lost)
      obtain ⟨g,s⟩:=TerminalWitness.triangular t.fits cert earlier later hp hl Crt word N gp phys on
        (deg.trans same.symm) use (weight.trans physical) lower (fun j i=>(K1_14_2_2_2_1.seedDegree_le ..).mp cap j i) geo pass
      rw [deg] at g
      exact ⟨(Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by simpa only [Nat.mul_comm H.natDegree] using g),
        (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by simpa only [Nat.mul_comm (K1_14_4.seedDegree H)] using s)⟩
    apply ih
    · dsimp only [step];split
      · rename_i h;exact le_min grade (all h _ le_rfl).1
      · exact grade
    · dsimp only [step];split
      · rename_i h
        cases hh:high with
        | none=>exact seed
        | some v=>exact le_min seed (all h v (up v hh)).2
      · exact seed

end
end Checkpoint.MidJoinStockBounds

end Merged_CP_MidJoinStockBounds

-- merge9 module CP_Batch_MidJoinStockRows0_c77cf7ce9225d969
section Merged_CP_Batch_MidJoinStockRows0_c77cf7ce9225d969

/- Transported from Checkpoint.MidJoinStockRows0. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.MidJoinStockRows
open Research6966
open Research6969.SpreadCatalogue (shape)
open MidJoinStockWindow

private def req_row136 : Request :=
  ⟨⟨⟨2800,3906,882,28173⟩,681932636815360,6603573924229⟩,32,1,1,128491,36⟩

private theorem fits_row136 : TerminalWitness.Fits req_row136 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row136.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row136.shape.m-2*req_row136.shape.J) req_row136.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row136.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row136.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row136 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row136, fits_row136, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row137 : Request :=
  ⟨⟨⟨2600,3626,793,28173⟩,532875289296896,4784491173220⟩,63,1,1,128491,48⟩

private theorem fits_row137 : TerminalWitness.Fits req_row137 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row137.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row137.shape.m-2*req_row137.shape.J) req_row137.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row137.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row137.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row137 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row137, fits_row137, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row138 : Request :=
  ⟨⟨⟨2600,3626,819,25043⟩,546063062138880,4905972788959⟩,63,1,1,128491,48⟩

private theorem fits_row138 : TerminalWitness.Fits req_row138 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row138.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row138.shape.m-2*req_row138.shape.J) req_row138.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row138.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row138.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row138 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row138, fits_row138, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row139 : Request :=
  ⟨⟨⟨2300,3207,702,25043⟩,369170633195520,2930605494152⟩,85,1,1,128491,65⟩

private theorem fits_row139 : TerminalWitness.Fits req_row139 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row139.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row139.shape.m-2*req_row139.shape.J) req_row139.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row139.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row139.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row139 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row139, fits_row139, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row140 : Request :=
  ⟨⟨⟨2800,3902,854,35655⟩,665461916958720,6418829718882⟩,150,1,1,128491,97⟩

private theorem fits_row140 : TerminalWitness.Fits req_row140 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row140.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row140.shape.m-2*req_row140.shape.J) req_row140.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row140.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row140.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row140 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row140, fits_row140, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row141 : Request :=
  ⟨⟨⟨2800,3901,834,45081⟩,653560508579840,6296101689637⟩,195,1,1,128491,161⟩

private theorem fits_row141 : TerminalWitness.Fits req_row141 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row141.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row141.shape.m-2*req_row141.shape.J) req_row141.shape.J = 6*653560508579840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row141.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row141.shape = 653560508579840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row141 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row141, fits_row141, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row142 : Request :=
  ⟨⟨⟨2300,3203,724,45124⟩,377903408742400,2989680899568⟩,195,1,1,128491,257⟩

private theorem fits_row142 : TerminalWitness.Fits req_row142 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row142.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row142.shape.m-2*req_row142.shape.J) req_row142.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row142.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row142.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row142 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row142, fits_row142, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row143 : Request :=
  ⟨⟨⟨2000,2784,610,50419⟩,242679148707840,1666247886835⟩,195,1,1,128491,513⟩

private theorem fits_row143 : TerminalWitness.Fits req_row143 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row143.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row143.shape.m-2*req_row143.shape.J) req_row143.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row143.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row143.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row143 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row143, fits_row143, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row144 : Request :=
  ⟨⟨⟨2600,3620,775,63811⟩,523640687820800,4674619806217⟩,250,1,1,128491,513⟩

private theorem fits_row144 : TerminalWitness.Fits req_row144 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row144.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row144.shape.m-2*req_row144.shape.J) req_row144.shape.J = 6*523640687820800 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row144.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row144.shape = 523640687820800
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row144 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row144, fits_row144, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row145 : Request :=
  ⟨⟨⟨2300,3201,702,79852⟩,369170633195520,2912992731804⟩,250,1,1,128491,1025⟩

private theorem fits_row145 : TerminalWitness.Fits req_row145 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row145.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row145.shape.m-2*req_row145.shape.J) req_row145.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row145.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row145.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row145 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row145, fits_row145, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row146 : Request :=
  ⟨⟨⟨2800,3896,854,112233⟩,665461916958720,6387110095257⟩,325,1,1,128491,2049⟩

private theorem fits_row146 : TerminalWitness.Fits req_row146 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row146.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row146.shape.m-2*req_row146.shape.J) req_row146.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row146.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row146.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row146 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row146, fits_row146, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row147 : Request :=
  ⟨⟨⟨1000,1391,305,54645⟩,30406634373120,104212783664⟩,115,1,1,128491,4097⟩

private theorem fits_row147 : TerminalWitness.Fits req_row147 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row147.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row147.shape.m-2*req_row147.shape.J) req_row147.shape.J = 6*30406634373120 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row147.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row147.shape = 30406634373120
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row147 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row147, fits_row147, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row148 : Request :=
  ⟨⟨⟨1000,1391,298,53925⟩,29875017875456,102347572200⟩,115,1,1,128491,8193⟩

private theorem fits_row148 : TerminalWitness.Fits req_row148 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row148.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row148.shape.m-2*req_row148.shape.J) req_row148.shape.J = 6*29875017875456 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row148.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row148.shape = 29875017875456
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row148 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row148, fits_row148, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row149 : Request :=
  ⟨⟨⟨720,1001,220,67332⟩,11385734430720,28064233768⟩,85,1,1,128491,16385⟩

private theorem fits_row149 : TerminalWitness.Fits req_row149 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row149.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row149.shape.m-2*req_row149.shape.J) req_row149.shape.J = 6*11385734430720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row149.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row149.shape = 11385734430720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row149 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row149, fits_row149, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row150 : Request :=
  ⟨⟨⟨720,1001,215,94584⟩,11188961280000,27567674131⟩,85,1,1,128491,32769⟩

private theorem fits_row150 : TerminalWitness.Fits req_row150 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row150.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row150.shape.m-2*req_row150.shape.J) req_row150.shape.J = 6*11188961280000 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row150.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row150.shape = 11188961280000
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row150 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row150, fits_row150, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row151 : Request :=
  ⟨⟨⟨2600,3628,793,45124⟩,532875289296896,4792991160379⟩,15,2,1,256983,25⟩

private theorem fits_row151 : TerminalWitness.Fits req_row151 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row151.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row151.shape.m-2*req_row151.shape.J) req_row151.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row151.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row151.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row151 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row151, fits_row151, [2563, 2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row152 : Request :=
  ⟨⟨⟨2800,3907,854,115771⟩,665461916958720,6445344460182⟩,22,2,1,256983,25⟩

private theorem fits_row152 : TerminalWitness.Fits req_row152 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row152.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row152.shape.m-2*req_row152.shape.J) req_row152.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row152.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row152.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row152 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row152, fits_row152, [2539, 2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row153 : Request :=
  ⟨⟨⟨2800,3907,854,45124⟩,665461916958720,6445344460182⟩,15,2,1,256983,27⟩

private theorem fits_row153 : TerminalWitness.Fits req_row153 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row153.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row153.shape.m-2*req_row153.shape.J) req_row153.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row153.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row153.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row153 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row153, fits_row153, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row154 : Request :=
  ⟨⟨⟨2800,3907,854,45124⟩,665461916958720,6445344460182⟩,22,2,1,256983,27⟩

private theorem fits_row154 : TerminalWitness.Fits req_row154 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row154.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row154.shape.m-2*req_row154.shape.J) req_row154.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row154.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row154.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row154 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row154, fits_row154, [2569, 2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row155 : Request :=
  ⟨⟨⟨2800,3907,854,45124⟩,665461916958720,6445344460182⟩,22,2,1,256983,29⟩

private theorem fits_row155 : TerminalWitness.Fits req_row155 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row155.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row155.shape.m-2*req_row155.shape.J) req_row155.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row155.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row155.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row155 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row155, fits_row155, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row156 : Request :=
  ⟨⟨⟨2600,3627,819,31694⟩,546063062138880,4910333421859⟩,32,2,1,256983,33⟩

private theorem fits_row156 : TerminalWitness.Fits req_row156 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row156.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row156.shape.m-2*req_row156.shape.J) req_row156.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row156.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row156.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row156 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row156, fits_row156, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row157 : Request :=
  ⟨⟨⟨2800,3906,882,28173⟩,681932636815360,6603573924229⟩,32,2,1,256983,33⟩

private theorem fits_row157 : TerminalWitness.Fits req_row157 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row157.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row157.shape.m-2*req_row157.shape.J) req_row157.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row157.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row157.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row157 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row157, fits_row157, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row158 : Request :=
  ⟨⟨⟨2800,3906,882,31694⟩,681932636815360,6603573924229⟩,45,2,1,256983,36⟩

private theorem fits_row158 : TerminalWitness.Fits req_row158 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row158.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row158.shape.m-2*req_row158.shape.J) req_row158.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row158.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row158.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row158 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row158, fits_row158, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row159 : Request :=
  ⟨⟨⟨2300,3208,702,25043⟩,369170633195520,2933547980091⟩,45,2,1,256983,41⟩

private theorem fits_row159 : TerminalWitness.Fits req_row159 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row159.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row159.shape.m-2*req_row159.shape.J) req_row159.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row159.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row159.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row159 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row159, fits_row159, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

end Checkpoint.MidJoinStockRows

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockRows1. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.MidJoinStockRows
open Research6966
open Research6969.SpreadCatalogue (shape)
open MidJoinStockWindow

private def req_row160 : Request :=
  ⟨⟨⟨2300,3208,724,22261⟩,377903408742400,3004743122568⟩,45,2,1,256983,41⟩

private theorem fits_row160 : TerminalWitness.Fits req_row160 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row160.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row160.shape.m-2*req_row160.shape.J) req_row160.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row160.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row160.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row160 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row160, fits_row160, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row161 : Request :=
  ⟨⟨⟨2300,3207,702,28173⟩,369170633195520,2930605494152⟩,63,2,1,256983,48⟩

private theorem fits_row161 : TerminalWitness.Fits req_row161 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row161.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row161.shape.m-2*req_row161.shape.J) req_row161.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row161.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row161.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row161 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row161, fits_row161, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row162 : Request :=
  ⟨⟨⟨2300,3207,724,25043⟩,377903408742400,3001726552718⟩,63,2,1,256983,48⟩

private theorem fits_row162 : TerminalWitness.Fits req_row162 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row162.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row162.shape.m-2*req_row162.shape.J) req_row162.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row162.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row162.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row162 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row162, fits_row162, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row163 : Request :=
  ⟨⟨⟨2800,3905,854,31694⟩,665461916958720,6434729640882⟩,85,2,1,256983,51⟩

private theorem fits_row163 : TerminalWitness.Fits req_row163 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row163.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row163.shape.m-2*req_row163.shape.J) req_row163.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row163.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row163.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row163 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row163, fits_row163, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row164 : Request :=
  ⟨⟨⟨2600,3625,775,31694⟩,523640687820800,4695421657977⟩,85,2,1,256983,57⟩

private theorem fits_row164 : TerminalWitness.Fits req_row164 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row164.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row164.shape.m-2*req_row164.shape.J) req_row164.shape.J = 6*523640687820800 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row164.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row164.shape = 523640687820800
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row164 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row164, fits_row164, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row165 : Request :=
  ⟨⟨⟨2600,3625,819,25043⟩,546063062138880,4901614794409⟩,85,2,1,256983,57⟩

private theorem fits_row165 : TerminalWitness.Fits req_row165 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row165.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row165.shape.m-2*req_row165.shape.J) req_row165.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row165.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row165.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row165 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row165, fits_row165, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row166 : Request :=
  ⟨⟨⟨2300,3207,702,28173⟩,369170633195520,2930605494152⟩,85,2,1,256983,61⟩

private theorem fits_row166 : TerminalWitness.Fits req_row166 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row166.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row166.shape.m-2*req_row166.shape.J) req_row166.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row166.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row166.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row166 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row166, fits_row166, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row167 : Request :=
  ⟨⟨⟨2300,3207,724,25043⟩,377903408742400,3001726552718⟩,85,2,1,256983,61⟩

private theorem fits_row167 : TerminalWitness.Fits req_row167 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row167.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row167.shape.m-2*req_row167.shape.J) req_row167.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row167.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row167.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row167 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row167, fits_row167, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row168 : Request :=
  ⟨⟨⟨2800,3903,854,35655⟩,665461916958720,6424126719762⟩,115,2,1,256983,65⟩

private theorem fits_row168 : TerminalWitness.Fits req_row168 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row168.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row168.shape.m-2*req_row168.shape.J) req_row168.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row168.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row168.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row168 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row168, fits_row168, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row169 : Request :=
  ⟨⟨⟨2800,3903,882,31694⟩,681932636815360,6587245977411⟩,115,2,1,256983,65⟩

private theorem fits_row169 : TerminalWitness.Fits req_row169 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row169.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row169.shape.m-2*req_row169.shape.J) req_row169.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row169.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row169.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row169 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row169, fits_row169, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row170 : Request :=
  ⟨⟨⟨2300,3206,724,31694⟩,377903408742400,2998712046218⟩,115,2,1,256983,81⟩

private theorem fits_row170 : TerminalWitness.Fits req_row170 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row170.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row170.shape.m-2*req_row170.shape.J) req_row170.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row170.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row170.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row170 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row170, fits_row170, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row171 : Request :=
  ⟨⟨⟨2800,3902,834,40111⟩,653560508579840,6301295063987⟩,150,2,1,256983,97⟩

private theorem fits_row171 : TerminalWitness.Fits req_row171 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row171.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row171.shape.m-2*req_row171.shape.J) req_row171.shape.J = 6*653560508579840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row171.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row171.shape = 653560508579840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row171 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row171, fits_row171, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row172 : Request :=
  ⟨⟨⟨2800,3902,854,31694⟩,665461916958720,6418829718882⟩,150,2,1,256983,97⟩

private theorem fits_row172 : TerminalWitness.Fits req_row172 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row172.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row172.shape.m-2*req_row172.shape.J) req_row172.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row172.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row172.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row172 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row172, fits_row172, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row173 : Request :=
  ⟨⟨⟨1450,2020,432,25043⟩,90926432911360,453693330393⟩,85,2,1,256983,121⟩

private theorem fits_row173 : TerminalWitness.Fits req_row173 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row173.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row173.shape.m-2*req_row173.shape.J) req_row173.shape.J = 6*90926432911360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row173.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row173.shape = 90926432911360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row173 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row173, fits_row173, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row174 : Request :=
  ⟨⟨⟨2600,3623,793,28173⟩,532875289296896,4771760428124⟩,150,2,1,256983,121⟩

private theorem fits_row174 : TerminalWitness.Fits req_row174 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row174.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row174.shape.m-2*req_row174.shape.J) req_row174.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row174.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row174.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row174 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row174, fits_row174, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row175 : Request :=
  ⟨⟨⟨2800,3901,834,45081⟩,653560508579840,6296101689637⟩,195,2,1,256983,161⟩

private theorem fits_row175 : TerminalWitness.Fits req_row175 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row175.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row175.shape.m-2*req_row175.shape.J) req_row175.shape.J = 6*653560508579840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row175.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row175.shape = 653560508579840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row175 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row175, fits_row175, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row176 : Request :=
  ⟨⟨⟨2300,3203,702,50764⟩,369170633195520,2918855628076⟩,195,2,1,256983,257⟩

private theorem fits_row176 : TerminalWitness.Fits req_row176 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row176.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row176.shape.m-2*req_row176.shape.J) req_row176.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row176.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row176.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row176 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row176, fits_row176, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row177 : Request :=
  ⟨⟨⟨3000,4178,894,64247⟩,804053213511680,8288484232853⟩,250,2,1,256983,257⟩

private theorem fits_row177 : TerminalWitness.Fits req_row177 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row177.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row177.shape.m-2*req_row177.shape.J) req_row177.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row177.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row177.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row177 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row177, fits_row177, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row178 : Request :=
  ⟨⟨⟨2600,3620,775,63811⟩,523640687820800,4674619806217⟩,250,2,1,256983,513⟩

private theorem fits_row178 : TerminalWitness.Fits req_row178 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row178.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row178.shape.m-2*req_row178.shape.J) req_row178.shape.J = 6*523640687820800 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row178.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row178.shape = 523640687820800
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row178 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row178, fits_row178, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row179 : Request :=
  ⟨⟨⟨2300,3201,702,79852⟩,369170633195520,2912992731804⟩,250,2,1,256983,1025⟩

private theorem fits_row179 : TerminalWitness.Fits req_row179 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row179.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row179.shape.m-2*req_row179.shape.J) req_row179.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row179.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row179.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row179 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row179, fits_row179, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row180 : Request :=
  ⟨⟨⟨3000,4175,894,127905⟩,804053213511680,8269353083383⟩,325,2,1,256983,1025⟩

private theorem fits_row180 : TerminalWitness.Fits req_row180 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row180.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row180.shape.m-2*req_row180.shape.J) req_row180.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row180.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row180.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row180 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row180, fits_row180, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row181 : Request :=
  ⟨⟨⟨2800,3896,854,112233⟩,665461916958720,6387110095257⟩,325,2,1,256983,2049⟩

private theorem fits_row181 : TerminalWitness.Fits req_row181 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row181.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row181.shape.m-2*req_row181.shape.J) req_row181.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row181.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row181.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row181 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row181, fits_row181, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row182 : Request :=
  ⟨⟨⟨1000,1391,305,54645⟩,30406634373120,104212783664⟩,115,2,1,256983,4097⟩

private theorem fits_row182 : TerminalWitness.Fits req_row182 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row182.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row182.shape.m-2*req_row182.shape.J) req_row182.shape.J = 6*30406634373120 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row182.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row182.shape = 30406634373120
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row182 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row182, fits_row182, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row183 : Request :=
  ⟨⟨⟨2000,2782,610,175105⟩,242679148707840,1662397981334⟩,250,2,1,256983,8193⟩

private theorem fits_row183 : TerminalWitness.Fits req_row183 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row183.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row183.shape.m-2*req_row183.shape.J) req_row183.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row183.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row183.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row183 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row183, fits_row183, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

end Checkpoint.MidJoinStockRows

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockRows2. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.MidJoinStockRows
open Research6966
open Research6969.SpreadCatalogue (shape)
open MidJoinStockWindow

private def req_row184 : Request :=
  ⟨⟨⟨1200,1669,378,121332⟩,53798525730816,221264762670⟩,150,2,1,256983,16385⟩

private theorem fits_row184 : TerminalWitness.Fits req_row184 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row184.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row184.shape.m-2*req_row184.shape.J) req_row184.shape.J = 6*53798525730816 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row184.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row184.shape = 53798525730816
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row184 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row184, fits_row184, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row185 : Request :=
  ⟨⟨⟨1200,1669,366,119707⟩,52501327642624,215795999824⟩,150,2,1,256983,32769⟩

private theorem fits_row185 : TerminalWitness.Fits req_row185 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row185.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row185.shape.m-2*req_row185.shape.J) req_row185.shape.J = 6*52501327642624 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row185.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row185.shape = 52501327642624
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row185 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row185, fits_row185, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row186 : Request :=
  ⟨⟨⟨2600,3628,793,115771⟩,532875289296896,4792991160379⟩,22,3,1,385475,13⟩

private theorem fits_row186 : TerminalWitness.Fits req_row186 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row186.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row186.shape.m-2*req_row186.shape.J) req_row186.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row186.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row186.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row186 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row186, fits_row186, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row187 : Request :=
  ⟨⟨⟨2600,3628,793,102908⟩,532875289296896,4792991160379⟩,22,3,1,385475,15⟩

private theorem fits_row187 : TerminalWitness.Fits req_row187 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row187.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row187.shape.m-2*req_row187.shape.J) req_row187.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row187.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row187.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row187 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row187, fits_row187, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row188 : Request :=
  ⟨⟨⟨2600,3628,793,81311⟩,532875289296896,4792991160379⟩,22,3,1,385475,17⟩

private theorem fits_row188 : TerminalWitness.Fits req_row188 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row188.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row188.shape.m-2*req_row188.shape.J) req_row188.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row188.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row188.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row188 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row188, fits_row188, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row189 : Request :=
  ⟨⟨⟨2800,3907,854,72277⟩,665461916958720,6445344460182⟩,22,3,1,385475,18⟩

private theorem fits_row189 : TerminalWitness.Fits req_row189 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row189.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row189.shape.m-2*req_row189.shape.J) req_row189.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row189.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row189.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row189 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row189, fits_row189, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row190 : Request :=
  ⟨⟨⟨2600,3628,793,57109⟩,532875289296896,4792991160379⟩,22,3,1,385475,21⟩

private theorem fits_row190 : TerminalWitness.Fits req_row190 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row190.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row190.shape.m-2*req_row190.shape.J) req_row190.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row190.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row190.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row190 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row190, fits_row190, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row191 : Request :=
  ⟨⟨⟨2800,3906,854,64247⟩,665461916958720,6440035562832⟩,32,3,1,385475,24⟩

private theorem fits_row191 : TerminalWitness.Fits req_row191 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row191.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row191.shape.m-2*req_row191.shape.J) req_row191.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row191.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row191.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row191 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row191, fits_row191, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row192 : Request :=
  ⟨⟨⟨2800,3906,854,40111⟩,665461916958720,6440035562832⟩,32,3,1,385475,27⟩

private theorem fits_row192 : TerminalWitness.Fits req_row192 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row192.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row192.shape.m-2*req_row192.shape.J) req_row192.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row192.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row192.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row192 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row192, fits_row192, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row193 : Request :=
  ⟨⟨⟨2800,3906,854,35655⟩,665461916958720,6440035562832⟩,45,3,1,385475,32⟩

private theorem fits_row193 : TerminalWitness.Fits req_row193 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row193.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row193.shape.m-2*req_row193.shape.J) req_row193.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row193.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row193.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row193 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row193, fits_row193, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row194 : Request :=
  ⟨⟨⟨2300,3208,724,28173⟩,377903408742400,3004743122568⟩,45,3,1,385475,36⟩

private theorem fits_row194 : TerminalWitness.Fits req_row194 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row194.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row194.shape.m-2*req_row194.shape.J) req_row194.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row194.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row194.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row194 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row194, fits_row194, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row195 : Request :=
  ⟨⟨⟨2600,3626,793,28173⟩,532875289296896,4784491173220⟩,63,3,1,385475,42⟩

private theorem fits_row195 : TerminalWitness.Fits req_row195 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row195.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row195.shape.m-2*req_row195.shape.J) req_row195.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row195.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row195.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row195 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row195, fits_row195, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row196 : Request :=
  ⟨⟨⟨2800,3905,854,31694⟩,665461916958720,6434729640882⟩,85,3,1,385475,48⟩

private theorem fits_row196 : TerminalWitness.Fits req_row196 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row196.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row196.shape.m-2*req_row196.shape.J) req_row196.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row196.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row196.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row196 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row196, fits_row196, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row197 : Request :=
  ⟨⟨⟨2000,2788,630,28173⟩,248682526801920,1716449496361⟩,85,3,1,385475,65⟩

private theorem fits_row197 : TerminalWitness.Fits req_row197 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row197.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row197.shape.m-2*req_row197.shape.J) req_row197.shape.J = 6*248682526801920 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row197.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row197.shape = 248682526801920
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row197 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row197, fits_row197, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row198 : Request :=
  ⟨⟨⟨2800,3903,854,31694⟩,665461916958720,6424126719762⟩,115,3,1,385475,65⟩

private theorem fits_row198 : TerminalWitness.Fits req_row198 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row198.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row198.shape.m-2*req_row198.shape.J) req_row198.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row198.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row198.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row198 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row198, fits_row198, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row199 : Request :=
  ⟨⟨⟨2000,2787,630,31694⟩,248682526801920,1714466862180⟩,115,3,1,385475,97⟩

private theorem fits_row199 : TerminalWitness.Fits req_row199 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row199.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row199.shape.m-2*req_row199.shape.J) req_row199.shape.J = 6*248682526801920 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row199.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row199.shape = 248682526801920
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row199 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row199, fits_row199, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row200 : Request :=
  ⟨⟨⟨2600,3623,819,35655⟩,546063062138880,4892906717079⟩,150,3,1,385475,97⟩

private theorem fits_row200 : TerminalWitness.Fits req_row200 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row200.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row200.shape.m-2*req_row200.shape.J) req_row200.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row200.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row200.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row200 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row200, fits_row200, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row201 : Request :=
  ⟨⟨⟨2800,3901,834,45081⟩,653560508579840,6296101689637⟩,195,3,1,385475,161⟩

private theorem fits_row201 : TerminalWitness.Fits req_row201 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row201.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row201.shape.m-2*req_row201.shape.J) req_row201.shape.J = 6*653560508579840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row201.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row201.shape = 653560508579840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row201 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row201, fits_row201, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row202 : Request :=
  ⟨⟨⟨2300,3203,702,50764⟩,369170633195520,2918855628076⟩,195,3,1,385475,257⟩

private theorem fits_row202 : TerminalWitness.Fits req_row202 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row202.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row202.shape.m-2*req_row202.shape.J) req_row202.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row202.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row202.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row202 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row202, fits_row202, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row203 : Request :=
  ⟨⟨⟨3000,4178,894,64247⟩,804053213511680,8288484232853⟩,250,3,1,385475,257⟩

private theorem fits_row203 : TerminalWitness.Fits req_row203 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row203.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row203.shape.m-2*req_row203.shape.J) req_row203.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row203.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row203.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row203 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row203, fits_row203, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row204 : Request :=
  ⟨⟨⟨2600,3620,775,63811⟩,523640687820800,4674619806217⟩,250,3,1,385475,513⟩

private theorem fits_row204 : TerminalWitness.Fits req_row204 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row204.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row204.shape.m-2*req_row204.shape.J) req_row204.shape.J = 6*523640687820800 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row204.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row204.shape = 523640687820800
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row204 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row204, fits_row204, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row205 : Request :=
  ⟨⟨⟨2300,3201,702,79852⟩,369170633195520,2912992731804⟩,250,3,1,385475,1025⟩

private theorem fits_row205 : TerminalWitness.Fits req_row205 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row205.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row205.shape.m-2*req_row205.shape.J) req_row205.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row205.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row205.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row205 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row205, fits_row205, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row206 : Request :=
  ⟨⟨⟨3000,4175,894,127905⟩,804053213511680,8269353083383⟩,325,3,1,385475,1025⟩

private theorem fits_row206 : TerminalWitness.Fits req_row206 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row206.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row206.shape.m-2*req_row206.shape.J) req_row206.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row206.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row206.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row206 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row206, fits_row206, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row207 : Request :=
  ⟨⟨⟨1750,2435,522,70068⟩,159899889172480,959076692411⟩,195,3,1,385475,2049⟩

private theorem fits_row207 : TerminalWitness.Fits req_row207 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row207.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row207.shape.m-2*req_row207.shape.J) req_row207.shape.J = 6*159899889172480 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row207.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row207.shape = 159899889172480
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row207 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row207, fits_row207, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

end Checkpoint.MidJoinStockRows

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockRows3. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.MidJoinStockRows
open Research6966
open Research6969.SpreadCatalogue (shape)
open MidJoinStockWindow

private def req_row208 : Request :=
  ⟨⟨⟨2800,3896,812,157727⟩,640331821875200,6140432144913⟩,325,3,1,385475,4097⟩

private theorem fits_row208 : TerminalWitness.Fits req_row208 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row208.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row208.shape.m-2*req_row208.shape.J) req_row208.shape.J = 6*640331821875200 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row208.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row208.shape = 640331821875200
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row208 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row208, fits_row208, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row209 : Request :=
  ⟨⟨⟨2000,2782,610,175105⟩,242679148707840,1662397981334⟩,250,3,1,385475,8193⟩

private theorem fits_row209 : TerminalWitness.Fits req_row209 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row209.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row209.shape.m-2*req_row209.shape.J) req_row209.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row209.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row209.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row209 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row209, fits_row209, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row210 : Request :=
  ⟨⟨⟨2000,2782,596,194349⟩,238428431581184,1632591172707⟩,250,3,1,385475,16385⟩

private theorem fits_row210 : TerminalWitness.Fits req_row210 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row210.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row210.shape.m-2*req_row210.shape.J) req_row210.shape.J = 6*238428431581184 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row210.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row210.shape = 238428431581184
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row210 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row210, fits_row210, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row211 : Request :=
  ⟨⟨⟨1200,1669,366,119707⟩,52501327642624,215795999824⟩,150,3,1,385475,32769⟩

private theorem fits_row211 : TerminalWitness.Fits req_row211 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row211.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row211.shape.m-2*req_row211.shape.J) req_row211.shape.J = 6*52501327642624 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row211.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row211.shape = 52501327642624
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row211 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row211, fits_row211, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row212 : Request :=
  ⟨⟨⟨2800,3906,854,130242⟩,665461916958720,6440035562832⟩,45,4,1,513967,1⟩

private theorem fits_row212 : TerminalWitness.Fits req_row212 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row212.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row212.shape.m-2*req_row212.shape.J) req_row212.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row212.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row212.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row212 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row212, fits_row212, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row213 : Request :=
  ⟨⟨⟨2300,3209,702,91474⟩,369170633195520,2936492475204⟩,32,4,1,513967,3⟩

private theorem fits_row213 : TerminalWitness.Fits req_row213 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row213.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row213.shape.m-2*req_row213.shape.J) req_row213.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row213.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row213.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row213 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row213, fits_row213, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row214 : Request :=
  ⟨⟨⟨2300,3209,702,81311⟩,369170633195520,2936492475204⟩,32,4,1,513967,6⟩

private theorem fits_row214 : TerminalWitness.Fits req_row214 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row214.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row214.shape.m-2*req_row214.shape.J) req_row214.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row214.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row214.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row214 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row214, fits_row214, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row215 : Request :=
  ⟨⟨⟨2800,3906,854,91474⟩,665461916958720,6440035562832⟩,45,4,1,513967,10⟩

private theorem fits_row215 : TerminalWitness.Fits req_row215 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row215.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row215.shape.m-2*req_row215.shape.J) req_row215.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row215.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row215.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row215 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row215, fits_row215, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row216 : Request :=
  ⟨⟨⟨2800,3906,854,72277⟩,665461916958720,6440035562832⟩,45,4,1,513967,15⟩

private theorem fits_row216 : TerminalWitness.Fits req_row216 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row216.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row216.shape.m-2*req_row216.shape.J) req_row216.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row216.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row216.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row216 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row216, fits_row216, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row217 : Request :=
  ⟨⟨⟨2800,3906,854,50764⟩,665461916958720,6440035562832⟩,45,4,1,513967,21⟩

private theorem fits_row217 : TerminalWitness.Fits req_row217 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row217.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row217.shape.m-2*req_row217.shape.J) req_row217.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row217.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row217.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row217 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row217, fits_row217, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row218 : Request :=
  ⟨⟨⟨2600,3627,793,35655⟩,532875289296896,4788739883894⟩,45,4,1,513967,27⟩

private theorem fits_row218 : TerminalWitness.Fits req_row218 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row218.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row218.shape.m-2*req_row218.shape.J) req_row218.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row218.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row218.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row218 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row218, fits_row218, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row219 : Request :=
  ⟨⟨⟨2600,3626,793,31694⟩,532875289296896,4784491173220⟩,63,4,1,513967,36⟩

private theorem fits_row219 : TerminalWitness.Fits req_row219 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row219.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row219.shape.m-2*req_row219.shape.J) req_row219.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row219.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row219.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row219 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row219, fits_row219, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row220 : Request :=
  ⟨⟨⟨2600,3625,819,28173⟩,546063062138880,4901614794409⟩,85,4,1,513967,48⟩

private theorem fits_row220 : TerminalWitness.Fits req_row220 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row220.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row220.shape.m-2*req_row220.shape.J) req_row220.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row220.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row220.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row220 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row220, fits_row220, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row221 : Request :=
  ⟨⟨⟨2600,3624,819,31694⟩,546063062138880,4897259437389⟩,115,4,1,513967,65⟩

private theorem fits_row221 : TerminalWitness.Fits req_row221 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row221.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row221.shape.m-2*req_row221.shape.J) req_row221.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row221.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row221.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row221 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row221, fits_row221, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row222 : Request :=
  ⟨⟨⟨2000,2787,610,31694⟩,242679148707840,1672034111214⟩,115,4,1,513967,97⟩

private theorem fits_row222 : TerminalWitness.Fits req_row222 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row222.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row222.shape.m-2*req_row222.shape.J) req_row222.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row222.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row222.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row222 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row222, fits_row222, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row223 : Request :=
  ⟨⟨⟨2600,3623,793,35655⟩,532875289296896,4771760428124⟩,150,4,1,513967,97⟩

private theorem fits_row223 : TerminalWitness.Fits req_row223 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row223.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row223.shape.m-2*req_row223.shape.J) req_row223.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row223.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row223.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row223 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row223, fits_row223, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row224 : Request :=
  ⟨⟨⟨2600,3621,819,45081⟩,546063062138880,4884209183309⟩,195,4,1,513967,161⟩

private theorem fits_row224 : TerminalWitness.Fits req_row224 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row224.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row224.shape.m-2*req_row224.shape.J) req_row224.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row224.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row224.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row224 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row224, fits_row224, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row225 : Request :=
  ⟨⟨⟨2800,3901,834,40072⟩,653560508579840,6296101689637⟩,195,4,1,513967,161⟩

private theorem fits_row225 : TerminalWitness.Fits req_row225 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row225.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row225.shape.m-2*req_row225.shape.J) req_row225.shape.J = 6*653560508579840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row225.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row225.shape = 653560508579840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row225 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row225, fits_row225, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row226 : Request :=
  ⟨⟨⟨2300,3203,702,45124⟩,369170633195520,2918855628076⟩,195,4,1,513967,257⟩

private theorem fits_row226 : TerminalWitness.Fits req_row226 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row226.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row226.shape.m-2*req_row226.shape.J) req_row226.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row226.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row226.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row226 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row226, fits_row226, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row227 : Request :=
  ⟨⟨⟨3000,4178,894,57109⟩,804053213511680,8288484232853⟩,250,4,1,513967,257⟩

private theorem fits_row227 : TerminalWitness.Fits req_row227 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row227.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row227.shape.m-2*req_row227.shape.J) req_row227.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row227.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row227.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row227 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row227, fits_row227, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row228 : Request :=
  ⟨⟨⟨2000,2784,610,50419⟩,242679148707840,1666247886835⟩,195,4,1,513967,513⟩

private theorem fits_row228 : TerminalWitness.Fits req_row228 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row228.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row228.shape.m-2*req_row228.shape.J) req_row228.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row228.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row228.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row228 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row228, fits_row228, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row229 : Request :=
  ⟨⟨⟨2600,3620,775,63811⟩,523640687820800,4674619806217⟩,250,4,1,513967,513⟩

private theorem fits_row229 : TerminalWitness.Fits req_row229 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row229.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row229.shape.m-2*req_row229.shape.J) req_row229.shape.J = 6*523640687820800 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row229.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row229.shape = 523640687820800
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row229 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row229, fits_row229, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row230 : Request :=
  ⟨⟨⟨1450,2018,432,49853⟩,90926432911360,452250342305⟩,150,4,1,513967,1025⟩

private theorem fits_row230 : TerminalWitness.Fits req_row230 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row230.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row230.shape.m-2*req_row230.shape.J) req_row230.shape.J = 6*90926432911360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row230.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row230.shape = 90926432911360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row230 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row230, fits_row230, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row231 : Request :=
  ⟨⟨⟨3000,4175,894,113694⟩,804053213511680,8269353083383⟩,325,4,1,513967,1025⟩

private theorem fits_row231 : TerminalWitness.Fits req_row231 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row231.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row231.shape.m-2*req_row231.shape.J) req_row231.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row231.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row231.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row231 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row231, fits_row231, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

end Checkpoint.MidJoinStockRows

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockRows4. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.MidJoinStockRows
open Research6966
open Research6969.SpreadCatalogue (shape)
open MidJoinStockWindow

private def req_row232 : Request :=
  ⟨⟨⟨2800,3896,854,112233⟩,665461916958720,6387110095257⟩,325,4,1,513967,2049⟩

private theorem fits_row232 : TerminalWitness.Fits req_row232 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row232.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row232.shape.m-2*req_row232.shape.J) req_row232.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row232.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row232.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row232 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row232, fits_row232, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row233 : Request :=
  ⟨⟨⟨1000,1391,305,54645⟩,30406634373120,104212783664⟩,115,4,1,513967,4097⟩

private theorem fits_row233 : TerminalWitness.Fits req_row233 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row233.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row233.shape.m-2*req_row233.shape.J) req_row233.shape.J = 6*30406634373120 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row233.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row233.shape = 30406634373120
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row233 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row233, fits_row233, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row234 : Request :=
  ⟨⟨⟨2000,2782,610,175105⟩,242679148707840,1662397981334⟩,250,4,1,513967,8193⟩

private theorem fits_row234 : TerminalWitness.Fits req_row234 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row234.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row234.shape.m-2*req_row234.shape.J) req_row234.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row234.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row234.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row234 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row234, fits_row234, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row235 : Request :=
  ⟨⟨⟨1200,1669,378,121332⟩,53798525730816,221264762670⟩,150,4,1,513967,16385⟩

private theorem fits_row235 : TerminalWitness.Fits req_row235 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row235.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row235.shape.m-2*req_row235.shape.J) req_row235.shape.J = 6*53798525730816 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row235.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row235.shape = 53798525730816
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row235 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row235, fits_row235, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row236 : Request :=
  ⟨⟨⟨1200,1669,366,119707⟩,52501327642624,215795999824⟩,150,4,1,513967,32769⟩

private theorem fits_row236 : TerminalWitness.Fits req_row236 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row236.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row236.shape.m-2*req_row236.shape.J) req_row236.shape.J = 6*52501327642624 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row236.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row236.shape = 52501327642624
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row236 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row236, fits_row236, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row237 : Request :=
  ⟨⟨⟨2300,3208,702,64247⟩,369170633195520,2933547980091⟩,45,5,1,642459,1⟩

private theorem fits_row237 : TerminalWitness.Fits req_row237 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row237.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row237.shape.m-2*req_row237.shape.J) req_row237.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row237.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row237.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row237 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row237, fits_row237, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row238 : Request :=
  ⟨⟨⟨2800,3905,854,81311⟩,665461916958720,6434729640882⟩,63,5,1,642459,3⟩

private theorem fits_row238 : TerminalWitness.Fits req_row238 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row238.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row238.shape.m-2*req_row238.shape.J) req_row238.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row238.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row238.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row238 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row238, fits_row238, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row239 : Request :=
  ⟨⟨⟨2300,3208,702,57109⟩,369170633195520,2933547980091⟩,45,5,1,642459,6⟩

private theorem fits_row239 : TerminalWitness.Fits req_row239 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row239.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row239.shape.m-2*req_row239.shape.J) req_row239.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row239.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row239.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row239 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row239, fits_row239, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row240 : Request :=
  ⟨⟨⟨2600,3626,793,72277⟩,532875289296896,4784491173220⟩,63,5,1,642459,10⟩

private theorem fits_row240 : TerminalWitness.Fits req_row240 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row240.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row240.shape.m-2*req_row240.shape.J) req_row240.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row240.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row240.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row240 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row240, fits_row240, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row241 : Request :=
  ⟨⟨⟨2800,3905,854,57109⟩,665461916958720,6434729640882⟩,63,5,1,642459,15⟩

private theorem fits_row241 : TerminalWitness.Fits req_row241 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row241.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row241.shape.m-2*req_row241.shape.J) req_row241.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row241.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row241.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row241 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row241, fits_row241, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row242 : Request :=
  ⟨⟨⟨2800,3905,854,45124⟩,665461916958720,6434729640882⟩,63,5,1,642459,21⟩

private theorem fits_row242 : TerminalWitness.Fits req_row242 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row242.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row242.shape.m-2*req_row242.shape.J) req_row242.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row242.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row242.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row242 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row242, fits_row242, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row243 : Request :=
  ⟨⟨⟨2600,3626,819,35655⟩,546063062138880,4905972788959⟩,63,5,1,642459,27⟩

private theorem fits_row243 : TerminalWitness.Fits req_row243 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row243.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row243.shape.m-2*req_row243.shape.J) req_row243.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row243.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row243.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row243 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row243, fits_row243, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row244 : Request :=
  ⟨⟨⟨2800,3905,882,35655⟩,681932636815360,6598128215989⟩,85,5,1,642459,36⟩

private theorem fits_row244 : TerminalWitness.Fits req_row244 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row244.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row244.shape.m-2*req_row244.shape.J) req_row244.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row244.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row244.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row244 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row244, fits_row244, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row245 : Request :=
  ⟨⟨⟨2300,3207,724,28173⟩,377903408742400,3001726552718⟩,85,5,1,642459,48⟩

private theorem fits_row245 : TerminalWitness.Fits req_row245 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row245.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row245.shape.m-2*req_row245.shape.J) req_row245.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row245.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row245.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row245 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row245, fits_row245, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row246 : Request :=
  ⟨⟨⟨2600,3624,819,28173⟩,546063062138880,4897259437389⟩,115,5,1,642459,65⟩

private theorem fits_row246 : TerminalWitness.Fits req_row246 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row246.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row246.shape.m-2*req_row246.shape.J) req_row246.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row246.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row246.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row246 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row246, fits_row246, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row247 : Request :=
  ⟨⟨⟨2600,3623,793,35655⟩,532875289296896,4771760428124⟩,150,5,1,642459,97⟩

private theorem fits_row247 : TerminalWitness.Fits req_row247 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row247.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row247.shape.m-2*req_row247.shape.J) req_row247.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row247.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row247.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row247 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row247, fits_row247, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row248 : Request :=
  ⟨⟨⟨2800,3901,834,40072⟩,653560508579840,6296101689637⟩,195,5,1,642459,161⟩

private theorem fits_row248 : TerminalWitness.Fits req_row248 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row248.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row248.shape.m-2*req_row248.shape.J) req_row248.shape.J = 6*653560508579840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row248.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row248.shape = 653560508579840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row248 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row248, fits_row248, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row249 : Request :=
  ⟨⟨⟨3000,4178,894,57109⟩,804053213511680,8288484232853⟩,250,5,1,642459,257⟩

private theorem fits_row249 : TerminalWitness.Fits req_row249 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row249.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row249.shape.m-2*req_row249.shape.J) req_row249.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row249.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row249.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row249 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row249, fits_row249, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row250 : Request :=
  ⟨⟨⟨2000,2784,610,50419⟩,242679148707840,1666247886835⟩,195,5,1,642459,513⟩

private theorem fits_row250 : TerminalWitness.Fits req_row250 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row250.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row250.shape.m-2*req_row250.shape.J) req_row250.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row250.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row250.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row250 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row250, fits_row250, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row251 : Request :=
  ⟨⟨⟨2600,3620,775,63811⟩,523640687820800,4674619806217⟩,250,5,1,642459,513⟩

private theorem fits_row251 : TerminalWitness.Fits req_row251 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row251.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row251.shape.m-2*req_row251.shape.J) req_row251.shape.J = 6*523640687820800 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row251.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row251.shape = 523640687820800
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row251 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row251, fits_row251, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row252 : Request :=
  ⟨⟨⟨3000,4175,894,113694⟩,804053213511680,8269353083383⟩,325,5,1,642459,1025⟩

private theorem fits_row252 : TerminalWitness.Fits req_row252 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row252.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row252.shape.m-2*req_row252.shape.J) req_row252.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row252.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row252.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row252 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row252, fits_row252, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row253 : Request :=
  ⟨⟨⟨2800,3896,812,157727⟩,640331821875200,6140432144913⟩,325,5,1,642459,4097⟩

private theorem fits_row253 : TerminalWitness.Fits req_row253 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row253.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row253.shape.m-2*req_row253.shape.J) req_row253.shape.J = 6*640331821875200 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row253.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row253.shape = 640331821875200
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row253 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row253, fits_row253, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row254 : Request :=
  ⟨⟨⟨2000,2782,610,175105⟩,242679148707840,1662397981334⟩,250,5,1,642459,8193⟩

private theorem fits_row254 : TerminalWitness.Fits req_row254 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row254.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row254.shape.m-2*req_row254.shape.J) req_row254.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row254.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row254.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row254 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row254, fits_row254, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row255 : Request :=
  ⟨⟨⟨2000,2782,596,194349⟩,238428431581184,1632591172707⟩,250,5,1,642459,16385⟩

private theorem fits_row255 : TerminalWitness.Fits req_row255 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row255.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row255.shape.m-2*req_row255.shape.J) req_row255.shape.J = 6*238428431581184 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row255.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row255.shape = 238428431581184
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row255 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row255, fits_row255, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

end Checkpoint.MidJoinStockRows

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockRows5. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.MidJoinStockRows
open Research6966
open Research6969.SpreadCatalogue (shape)
open MidJoinStockWindow

private def req_row256 : Request :=
  ⟨⟨⟨1200,1669,366,119707⟩,52501327642624,215795999824⟩,150,5,1,642459,32769⟩

private theorem fits_row256 : TerminalWitness.Fits req_row256 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row256.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row256.shape.m-2*req_row256.shape.J) req_row256.shape.J = 6*52501327642624 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row256.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row256.shape = 52501327642624
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row256 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row256, fits_row256, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row257 : Request :=
  ⟨⟨⟨2800,3905,854,72277⟩,665461916958720,6434729640882⟩,85,6,1,770951,1⟩

private theorem fits_row257 : TerminalWitness.Fits req_row257 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row257.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row257.shape.m-2*req_row257.shape.J) req_row257.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row257.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row257.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row257 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row257, fits_row257, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row258 : Request :=
  ⟨⟨⟨2300,3207,724,50764⟩,377903408742400,3001726552718⟩,63,6,1,770951,3⟩

private theorem fits_row258 : TerminalWitness.Fits req_row258 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row258.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row258.shape.m-2*req_row258.shape.J) req_row258.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row258.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row258.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row258 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row258, fits_row258, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row259 : Request :=
  ⟨⟨⟨2800,3905,882,64247⟩,681932636815360,6598128215989⟩,85,6,1,770951,6⟩

private theorem fits_row259 : TerminalWitness.Fits req_row259 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row259.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row259.shape.m-2*req_row259.shape.J) req_row259.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row259.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row259.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row259 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row259, fits_row259, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row260 : Request :=
  ⟨⟨⟨2300,3207,702,45124⟩,369170633195520,2930605494152⟩,63,6,1,770951,10⟩

private theorem fits_row260 : TerminalWitness.Fits req_row260 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row260.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row260.shape.m-2*req_row260.shape.J) req_row260.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row260.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row260.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row260 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row260, fits_row260, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row261 : Request :=
  ⟨⟨⟨2300,3207,702,40111⟩,369170633195520,2930605494152⟩,63,6,1,770951,15⟩

private theorem fits_row261 : TerminalWitness.Fits req_row261 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row261.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row261.shape.m-2*req_row261.shape.J) req_row261.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row261.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row261.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row261 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row261, fits_row261, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row262 : Request :=
  ⟨⟨⟨2800,3905,882,45124⟩,681932636815360,6598128215989⟩,85,6,1,770951,21⟩

private theorem fits_row262 : TerminalWitness.Fits req_row262 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row262.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row262.shape.m-2*req_row262.shape.J) req_row262.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row262.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row262.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row262 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row262, fits_row262, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row263 : Request :=
  ⟨⟨⟨2600,3625,819,40111⟩,546063062138880,4901614794409⟩,85,6,1,770951,27⟩

private theorem fits_row263 : TerminalWitness.Fits req_row263 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row263.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row263.shape.m-2*req_row263.shape.J) req_row263.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row263.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row263.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row263 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row263, fits_row263, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row264 : Request :=
  ⟨⟨⟨2300,3207,702,35655⟩,369170633195520,2930605494152⟩,85,6,1,770951,36⟩

private theorem fits_row264 : TerminalWitness.Fits req_row264 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row264.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row264.shape.m-2*req_row264.shape.J) req_row264.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row264.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row264.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row264 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row264, fits_row264, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row265 : Request :=
  ⟨⟨⟨2800,3903,882,35655⟩,681932636815360,6587245977411⟩,115,6,1,770951,48⟩

private theorem fits_row265 : TerminalWitness.Fits req_row265 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row265.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row265.shape.m-2*req_row265.shape.J) req_row265.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row265.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row265.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row265 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row265, fits_row265, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row266 : Request :=
  ⟨⟨⟨2300,3206,724,31694⟩,377903408742400,2998712046218⟩,115,6,1,770951,65⟩

private theorem fits_row266 : TerminalWitness.Fits req_row266 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row266.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row266.shape.m-2*req_row266.shape.J) req_row266.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row266.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row266.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row266 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row266, fits_row266, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row267 : Request :=
  ⟨⟨⟨2600,3623,793,31694⟩,532875289296896,4771760428124⟩,150,6,1,770951,97⟩

private theorem fits_row267 : TerminalWitness.Fits req_row267 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row267.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row267.shape.m-2*req_row267.shape.J) req_row267.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row267.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row267.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row267 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row267, fits_row267, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row268 : Request :=
  ⟨⟨⟨2600,3621,793,45081⟩,532875289296896,4763286079225⟩,195,6,1,770951,161⟩

private theorem fits_row268 : TerminalWitness.Fits req_row268 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row268.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row268.shape.m-2*req_row268.shape.J) req_row268.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row268.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row268.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row268 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row268, fits_row268, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row269 : Request :=
  ⟨⟨⟨3000,4178,894,57109⟩,804053213511680,8288484232853⟩,250,6,1,770951,257⟩

private theorem fits_row269 : TerminalWitness.Fits req_row269 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row269.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row269.shape.m-2*req_row269.shape.J) req_row269.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row269.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row269.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row269 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row269, fits_row269, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row270 : Request :=
  ⟨⟨⟨2600,3620,775,63811⟩,523640687820800,4674619806217⟩,250,6,1,770951,513⟩

private theorem fits_row270 : TerminalWitness.Fits req_row270 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row270.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row270.shape.m-2*req_row270.shape.J) req_row270.shape.J = 6*523640687820800 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row270.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row270.shape = 523640687820800
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row270 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row270, fits_row270, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row271 : Request :=
  ⟨⟨⟨3000,4175,894,113694⟩,804053213511680,8269353083383⟩,325,6,1,770951,1025⟩

private theorem fits_row271 : TerminalWitness.Fits req_row271 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row271.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row271.shape.m-2*req_row271.shape.J) req_row271.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row271.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row271.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row271 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_row271, fits_row271, [2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_reduced2 : Request :=
  ⟨⟨⟨1000,1387,310,9763⟩,30783290736640,104562377615⟩,38,2,1,256983,57⟩

private theorem fits_reduced2 : TerminalWitness.Fits req_reduced2 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_reduced2.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_reduced2.shape.m-2*req_reduced2.shape.J) req_reduced2.shape.J = 6*30783290736640 := by decide +kernel
    change 6*P1_7_1.nodeRows req_reduced2.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_reduced2.shape = 30783290736640
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def reduced2 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_reduced2, fits_reduced2, [2436, 2447, 2477, 2559, 2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_reduced3 : Request :=
  ⟨⟨⟨2800,3901,868,35655⟩,673724585476096,6495179396324⟩,119,3,1,385475,48⟩

private theorem fits_reduced3 : TerminalWitness.Fits req_reduced3 2433 2579 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_reduced3.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_reduced3.shape.m-2*req_reduced3.shape.J) req_reduced3.shape.J = 6*673724585476096 := by decide +kernel
    change 6*P1_7_1.nodeRows req_reduced3.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_reduced3.shape = 673724585476096
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def reduced3 : MidJoinStockBounds.Source 2433 2579 :=
  ⟨req_reduced3, fits_reduced3, [2433, 2436, 2443, 2462, 2511, 2579], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

end Checkpoint.MidJoinStockRows

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinOrdSources0. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.EarlyJoinOrdSources
open Research6966
open Research6969.SpreadCatalogue (shape)
open MidJoinStockWindow

private def req_row0 : Request :=
  ⟨⟨⟨2800,3906,882,28173⟩,681932636815360,6603573924229⟩,32,1,1,128659,36⟩

private theorem fits_row0 : TerminalWitness.Fits req_row0 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row0.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row0.shape.m-2*req_row0.shape.J) req_row0.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row0.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row0.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row0 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row0, fits_row0, [2344, 2374, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row1 : Request :=
  ⟨⟨⟨2600,3626,793,28173⟩,532875289296896,4784491173220⟩,63,1,1,128659,48⟩

private theorem fits_row1 : TerminalWitness.Fits req_row1 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row1.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row1.shape.m-2*req_row1.shape.J) req_row1.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row1.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row1.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row1 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row1, fits_row1, [2349, 2394, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row2 : Request :=
  ⟨⟨⟨2600,3626,819,25043⟩,546063062138880,4905972788959⟩,63,1,1,128659,48⟩

private theorem fits_row2 : TerminalWitness.Fits req_row2 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row2.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row2.shape.m-2*req_row2.shape.J) req_row2.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row2.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row2.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row2 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row2, fits_row2, [2345, 2379, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row3 : Request :=
  ⟨⟨⟨2300,3207,702,25043⟩,369170633195520,2930605494152⟩,85,1,1,128659,65⟩

private theorem fits_row3 : TerminalWitness.Fits req_row3 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row3.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row3.shape.m-2*req_row3.shape.J) req_row3.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row3.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row3.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row3 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row3, fits_row3, [2345, 2379, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row4 : Request :=
  ⟨⟨⟨2800,3902,854,35655⟩,665461916958720,6418829718882⟩,150,1,1,128659,97⟩

private theorem fits_row4 : TerminalWitness.Fits req_row4 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row4.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row4.shape.m-2*req_row4.shape.J) req_row4.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row4.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row4.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row4 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row4, fits_row4, [2352, 2406, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row5 : Request :=
  ⟨⟨⟨2800,3901,834,45081⟩,653560508579840,6296101689637⟩,195,1,1,128659,161⟩

private theorem fits_row5 : TerminalWitness.Fits req_row5 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row5.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row5.shape.m-2*req_row5.shape.J) req_row5.shape.J = 6*653560508579840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row5.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row5.shape = 653560508579840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row5 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row5, fits_row5, [2336, 2345, 2371, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row6 : Request :=
  ⟨⟨⟨2300,3203,724,45124⟩,377903408742400,2989680899568⟩,195,1,1,128659,257⟩

private theorem fits_row6 : TerminalWitness.Fits req_row6 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row6.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row6.shape.m-2*req_row6.shape.J) req_row6.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row6.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row6.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row6 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row6, fits_row6, [2339, 2356, 2404, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row7 : Request :=
  ⟨⟨⟨2000,2784,610,50419⟩,242679148707840,1666247886835⟩,195,1,1,128659,513⟩

private theorem fits_row7 : TerminalWitness.Fits req_row7 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row7.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row7.shape.m-2*req_row7.shape.J) req_row7.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row7.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row7.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row7 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row7, fits_row7, [2336, 2344, 2367, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row8 : Request :=
  ⟨⟨⟨2600,3620,775,63811⟩,523640687820800,4674619806217⟩,250,1,1,128659,513⟩

private theorem fits_row8 : TerminalWitness.Fits req_row8 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row8.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row8.shape.m-2*req_row8.shape.J) req_row8.shape.J = 6*523640687820800 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row8.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row8.shape = 523640687820800
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row8 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row8, fits_row8, [2339, 2356, 2405, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row9 : Request :=
  ⟨⟨⟨2300,3201,702,79852⟩,369170633195520,2912992731804⟩,250,1,1,128659,1025⟩

private theorem fits_row9 : TerminalWitness.Fits req_row9 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row9.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row9.shape.m-2*req_row9.shape.J) req_row9.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row9.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row9.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row9 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row9, fits_row9, [2339, 2356, 2405, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row10 : Request :=
  ⟨⟨⟨2800,3896,854,112233⟩,665461916958720,6387110095257⟩,325,1,1,128659,2049⟩

private theorem fits_row10 : TerminalWitness.Fits req_row10 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row10.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row10.shape.m-2*req_row10.shape.J) req_row10.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row10.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row10.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row10 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row10, fits_row10, [2340, 2359, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row11 : Request :=
  ⟨⟨⟨1000,1391,305,54645⟩,30406634373120,104212783664⟩,115,1,1,128659,4097⟩

private theorem fits_row11 : TerminalWitness.Fits req_row11 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row11.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row11.shape.m-2*req_row11.shape.J) req_row11.shape.J = 6*30406634373120 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row11.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row11.shape = 30406634373120
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row11 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row11, fits_row11, [2344, 2377, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row12 : Request :=
  ⟨⟨⟨1000,1391,298,53925⟩,29875017875456,102347572200⟩,115,1,1,128659,8193⟩

private theorem fits_row12 : TerminalWitness.Fits req_row12 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row12.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row12.shape.m-2*req_row12.shape.J) req_row12.shape.J = 6*29875017875456 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row12.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row12.shape = 29875017875456
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row12 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row12, fits_row12, [2344, 2377, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row13 : Request :=
  ⟨⟨⟨720,1001,220,67332⟩,11385734430720,28064233768⟩,85,1,1,128659,16385⟩

private theorem fits_row13 : TerminalWitness.Fits req_row13 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row13.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row13.shape.m-2*req_row13.shape.J) req_row13.shape.J = 6*11385734430720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row13.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row13.shape = 11385734430720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row13 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row13, fits_row13, [2340, 2361, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row14 : Request :=
  ⟨⟨⟨720,1001,215,94584⟩,11188961280000,27567674131⟩,85,1,1,128659,32769⟩

private theorem fits_row14 : TerminalWitness.Fits req_row14 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row14.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row14.shape.m-2*req_row14.shape.J) req_row14.shape.J = 6*11188961280000 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row14.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row14.shape = 11188961280000
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row14 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row14, fits_row14, [2346, 2387, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row15 : Request :=
  ⟨⟨⟨2800,3907,854,45124⟩,665461916958720,6445344460182⟩,15,2,1,257319,27⟩

private theorem fits_row15 : TerminalWitness.Fits req_row15 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row15.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row15.shape.m-2*req_row15.shape.J) req_row15.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row15.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row15.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row15 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row15, fits_row15, [2338, 2352, 2391, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row16 : Request :=
  ⟨⟨⟨2800,3907,854,45124⟩,665461916958720,6445344460182⟩,22,2,1,257319,29⟩

private theorem fits_row16 : TerminalWitness.Fits req_row16 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row16.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row16.shape.m-2*req_row16.shape.J) req_row16.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row16.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row16.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row16 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row16, fits_row16, [2336, 2344, 2366, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row17 : Request :=
  ⟨⟨⟨2600,3627,819,31694⟩,546063062138880,4910333421859⟩,32,2,1,257319,33⟩

private theorem fits_row17 : TerminalWitness.Fits req_row17 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row17.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row17.shape.m-2*req_row17.shape.J) req_row17.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row17.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row17.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row17 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row17, fits_row17, [2335, 2341, 2357, 2402, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row18 : Request :=
  ⟨⟨⟨2800,3906,882,28173⟩,681932636815360,6603573924229⟩,32,2,1,257319,33⟩

private theorem fits_row18 : TerminalWitness.Fits req_row18 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row18.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row18.shape.m-2*req_row18.shape.J) req_row18.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row18.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row18.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row18 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row18, fits_row18, [2335, 2341, 2358, 2405, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row19 : Request :=
  ⟨⟨⟨2800,3906,882,31694⟩,681932636815360,6603573924229⟩,45,2,1,257319,36⟩

private theorem fits_row19 : TerminalWitness.Fits req_row19 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row19.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row19.shape.m-2*req_row19.shape.J) req_row19.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row19.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row19.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row19 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row19, fits_row19, [2337, 2348, 2379, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row20 : Request :=
  ⟨⟨⟨2300,3208,702,25043⟩,369170633195520,2933547980091⟩,45,2,1,257319,41⟩

private theorem fits_row20 : TerminalWitness.Fits req_row20 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row20.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row20.shape.m-2*req_row20.shape.J) req_row20.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row20.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row20.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row20 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row20, fits_row20, [2347, 2387, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row21 : Request :=
  ⟨⟨⟨2300,3208,724,22261⟩,377903408742400,3004743122568⟩,45,2,1,257319,41⟩

private theorem fits_row21 : TerminalWitness.Fits req_row21 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row21.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row21.shape.m-2*req_row21.shape.J) req_row21.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row21.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row21.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row21 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row21, fits_row21, [2339, 2356, 2404, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row22 : Request :=
  ⟨⟨⟨2300,3207,702,28173⟩,369170633195520,2930605494152⟩,63,2,1,257319,48⟩

private theorem fits_row22 : TerminalWitness.Fits req_row22 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row22.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row22.shape.m-2*req_row22.shape.J) req_row22.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row22.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row22.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row22 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row22, fits_row22, [2340, 2360, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row23 : Request :=
  ⟨⟨⟨2300,3207,724,25043⟩,377903408742400,3001726552718⟩,63,2,1,257319,48⟩

private theorem fits_row23 : TerminalWitness.Fits req_row23 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row23.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row23.shape.m-2*req_row23.shape.J) req_row23.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row23.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row23.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row23 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row23, fits_row23, [2343, 2371, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

end Checkpoint.EarlyJoinOrdSources

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinOrdSources1. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.EarlyJoinOrdSources
open Research6966
open Research6969.SpreadCatalogue (shape)
open MidJoinStockWindow

private def req_row24 : Request :=
  ⟨⟨⟨2800,3905,854,31694⟩,665461916958720,6434729640882⟩,85,2,1,257319,51⟩

private theorem fits_row24 : TerminalWitness.Fits req_row24 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row24.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row24.shape.m-2*req_row24.shape.J) req_row24.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row24.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row24.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row24 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row24, fits_row24, [2339, 2356, 2404, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row25 : Request :=
  ⟨⟨⟨2600,3625,775,31694⟩,523640687820800,4695421657977⟩,85,2,1,257319,57⟩

private theorem fits_row25 : TerminalWitness.Fits req_row25 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row25.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row25.shape.m-2*req_row25.shape.J) req_row25.shape.J = 6*523640687820800 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row25.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row25.shape = 523640687820800
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row25 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row25, fits_row25, [2348, 2391, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row26 : Request :=
  ⟨⟨⟨2600,3625,819,25043⟩,546063062138880,4901614794409⟩,85,2,1,257319,57⟩

private theorem fits_row26 : TerminalWitness.Fits req_row26 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row26.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row26.shape.m-2*req_row26.shape.J) req_row26.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row26.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row26.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row26 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row26, fits_row26, [2350, 2398, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row27 : Request :=
  ⟨⟨⟨2300,3207,702,28173⟩,369170633195520,2930605494152⟩,85,2,1,257319,61⟩

private theorem fits_row27 : TerminalWitness.Fits req_row27 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row27.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row27.shape.m-2*req_row27.shape.J) req_row27.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row27.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row27.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row27 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row27, fits_row27, [2347, 2387, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row28 : Request :=
  ⟨⟨⟨2300,3207,724,25043⟩,377903408742400,3001726552718⟩,85,2,1,257319,61⟩

private theorem fits_row28 : TerminalWitness.Fits req_row28 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row28.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row28.shape.m-2*req_row28.shape.J) req_row28.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row28.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row28.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row28 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row28, fits_row28, [2346, 2382, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row29 : Request :=
  ⟨⟨⟨2800,3903,854,35655⟩,665461916958720,6424126719762⟩,115,2,1,257319,65⟩

private theorem fits_row29 : TerminalWitness.Fits req_row29 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row29.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row29.shape.m-2*req_row29.shape.J) req_row29.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row29.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row29.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row29 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row29, fits_row29, [2336, 2345, 2370, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row30 : Request :=
  ⟨⟨⟨2800,3903,882,31694⟩,681932636815360,6587245977411⟩,115,2,1,257319,65⟩

private theorem fits_row30 : TerminalWitness.Fits req_row30 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row30.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row30.shape.m-2*req_row30.shape.J) req_row30.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row30.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row30.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row30 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row30, fits_row30, [2339, 2356, 2403, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row31 : Request :=
  ⟨⟨⟨2300,3206,724,31694⟩,377903408742400,2998712046218⟩,115,2,1,257319,81⟩

private theorem fits_row31 : TerminalWitness.Fits req_row31 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row31.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row31.shape.m-2*req_row31.shape.J) req_row31.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row31.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row31.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row31 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row31, fits_row31, [2336, 2344, 2367, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row32 : Request :=
  ⟨⟨⟨2800,3902,834,40111⟩,653560508579840,6301295063987⟩,150,2,1,257319,97⟩

private theorem fits_row32 : TerminalWitness.Fits req_row32 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row32.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row32.shape.m-2*req_row32.shape.J) req_row32.shape.J = 6*653560508579840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row32.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row32.shape = 653560508579840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row32 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row32, fits_row32, [2348, 2391, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row33 : Request :=
  ⟨⟨⟨2800,3902,854,31694⟩,665461916958720,6418829718882⟩,150,2,1,257319,97⟩

private theorem fits_row33 : TerminalWitness.Fits req_row33 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row33.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row33.shape.m-2*req_row33.shape.J) req_row33.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row33.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row33.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row33 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row33, fits_row33, [2337, 2348, 2380, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row34 : Request :=
  ⟨⟨⟨1450,2020,432,25043⟩,90926432911360,453693330393⟩,85,2,1,257319,121⟩

private theorem fits_row34 : TerminalWitness.Fits req_row34 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row34.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row34.shape.m-2*req_row34.shape.J) req_row34.shape.J = 6*90926432911360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row34.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row34.shape = 90926432911360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row34 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row34, fits_row34, [2337, 2349, 2384, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row35 : Request :=
  ⟨⟨⟨2600,3623,793,28173⟩,532875289296896,4771760428124⟩,150,2,1,257319,121⟩

private theorem fits_row35 : TerminalWitness.Fits req_row35 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row35.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row35.shape.m-2*req_row35.shape.J) req_row35.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row35.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row35.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row35 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row35, fits_row35, [2346, 2383, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row36 : Request :=
  ⟨⟨⟨2800,3901,834,45081⟩,653560508579840,6296101689637⟩,195,2,1,257319,161⟩

private theorem fits_row36 : TerminalWitness.Fits req_row36 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row36.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row36.shape.m-2*req_row36.shape.J) req_row36.shape.J = 6*653560508579840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row36.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row36.shape = 653560508579840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row36 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row36, fits_row36, [2346, 2384, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row37 : Request :=
  ⟨⟨⟨2300,3203,702,50764⟩,369170633195520,2918855628076⟩,195,2,1,257319,257⟩

private theorem fits_row37 : TerminalWitness.Fits req_row37 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row37.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row37.shape.m-2*req_row37.shape.J) req_row37.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row37.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row37.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row37 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row37, fits_row37, [2335, 2341, 2358, 2406, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row38 : Request :=
  ⟨⟨⟨3000,4178,894,64247⟩,804053213511680,8288484232853⟩,250,2,1,257319,257⟩

private theorem fits_row38 : TerminalWitness.Fits req_row38 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row38.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row38.shape.m-2*req_row38.shape.J) req_row38.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row38.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row38.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row38 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row38, fits_row38, [2339, 2357, 2408, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row39 : Request :=
  ⟨⟨⟨2600,3620,775,63811⟩,523640687820800,4674619806217⟩,250,2,1,257319,513⟩

private theorem fits_row39 : TerminalWitness.Fits req_row39 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row39.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row39.shape.m-2*req_row39.shape.J) req_row39.shape.J = 6*523640687820800 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row39.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row39.shape = 523640687820800
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row39 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row39, fits_row39, [2341, 2364, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row40 : Request :=
  ⟨⟨⟨2300,3201,702,79852⟩,369170633195520,2912992731804⟩,250,2,1,257319,1025⟩

private theorem fits_row40 : TerminalWitness.Fits req_row40 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row40.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row40.shape.m-2*req_row40.shape.J) req_row40.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row40.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row40.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row40 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row40, fits_row40, [2341, 2363, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row41 : Request :=
  ⟨⟨⟨3000,4175,894,127905⟩,804053213511680,8269353083383⟩,325,2,1,257319,1025⟩

private theorem fits_row41 : TerminalWitness.Fits req_row41 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row41.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row41.shape.m-2*req_row41.shape.J) req_row41.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row41.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row41.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row41 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row41, fits_row41, [2337, 2348, 2380, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row42 : Request :=
  ⟨⟨⟨2800,3896,854,112233⟩,665461916958720,6387110095257⟩,325,2,1,257319,2049⟩

private theorem fits_row42 : TerminalWitness.Fits req_row42 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row42.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row42.shape.m-2*req_row42.shape.J) req_row42.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row42.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row42.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row42 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row42, fits_row42, [2340, 2360, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row43 : Request :=
  ⟨⟨⟨1000,1391,305,54645⟩,30406634373120,104212783664⟩,115,2,1,257319,4097⟩

private theorem fits_row43 : TerminalWitness.Fits req_row43 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row43.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row43.shape.m-2*req_row43.shape.J) req_row43.shape.J = 6*30406634373120 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row43.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row43.shape = 30406634373120
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row43 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row43, fits_row43, [2344, 2377, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row44 : Request :=
  ⟨⟨⟨2000,2782,610,175105⟩,242679148707840,1662397981334⟩,250,2,1,257319,8193⟩

private theorem fits_row44 : TerminalWitness.Fits req_row44 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row44.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row44.shape.m-2*req_row44.shape.J) req_row44.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row44.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row44.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row44 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row44, fits_row44, [2339, 2356, 2404, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row45 : Request :=
  ⟨⟨⟨1200,1669,378,121332⟩,53798525730816,221264762670⟩,150,2,1,257319,16385⟩

private theorem fits_row45 : TerminalWitness.Fits req_row45 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row45.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row45.shape.m-2*req_row45.shape.J) req_row45.shape.J = 6*53798525730816 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row45.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row45.shape = 53798525730816
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row45 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row45, fits_row45, [2338, 2353, 2397, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row46 : Request :=
  ⟨⟨⟨1200,1669,366,119707⟩,52501327642624,215795999824⟩,150,2,1,257319,32769⟩

private theorem fits_row46 : TerminalWitness.Fits req_row46 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row46.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row46.shape.m-2*req_row46.shape.J) req_row46.shape.J = 6*52501327642624 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row46.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row46.shape = 52501327642624
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row46 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row46, fits_row46, [2337, 2348, 2380, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row47 : Request :=
  ⟨⟨⟨2800,3907,854,45124⟩,665461916958720,6445344460182⟩,22,2,1,299354,27⟩

private theorem fits_row47 : TerminalWitness.Fits req_row47 2334 2411 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row47.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row47.shape.m-2*req_row47.shape.J) req_row47.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row47.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row47.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row47 : MidJoinStockBounds.Source 2334 2411 :=
  ⟨req_row47, fits_row47, [2335, 2341, 2357, 2402, 2411], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

end Checkpoint.EarlyJoinOrdSources

end PackedOriginalSource

end Merged_CP_Batch_MidJoinStockRows0_c77cf7ce9225d969
