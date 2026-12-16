import ProximityPrize.SubmissionLower.AxisLedger90
import ProximityPrize.SubmissionLower.Axis88Base

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {parents:Finset Surface} {H F : Equation} {P Q : Jet} {G:Pade.Row SeedField} {i k t:ℕ}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

def Covered (c n e x y:ℕ) : Prop :=
  ∃ (s:Slice) (m nodes moment:ℕ) (lite:Bool),
    s.c=c ∧ s.n=n ∧ s.e=e ∧
    Bank s.width m nodes moment ∧ s.ux+s.uy≤491000 ∧
    s.a≤x ∧ s.d≤y ∧ (lite=false→x≤s.p∧y≤s.q) ∧ check s m nodes moment lite=true

theorem deposit {c n e x y:ℕ} (a d p q ux uy:ℕ) (lite:Bool)
    {b m rows pole:ℕ} (bank:Bank b m rows pole)
    (room:ux+uy≤491000)
    (lo:a≤x) (lo':d≤y) (hi:lite=false→x≤p∧y≤q)
    (bill:check ⟨b,ux,uy,c,n,e,a,d,p,q⟩ m rows pole lite=true) :
    Covered c n e x y :=
  ⟨⟨b,ux,uy,c,n,e,a,d,p,q⟩,m,rows,pole,lite,rfl,rfl,rfl,bank,room,lo,lo',hi,bill⟩

theorem spend {h:ℕ} (left:2402≤h) (right:h≤2619)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    (geo:∀q∈parents,Parent q) (pass:∀q∈parents,TerminalBanks.Pass Crt word 179536 envelope q)
    (gp:G.primitive) {N:Native G} (wh:NativeWitnessBank.witnessed N parents H)
    {n e c:ℕ} (order:n≤H.natDegree) (axisH:e≤axisDegree H 1)
    (grade:G.graphDegree=c) (cp:0<c) (nf:34≤n) (nc:2*c≤n)
    (cover:Covered c n e (axis N.poly 0) (axis N.poly 1)) : False := by
  obtain ⟨s,m,nodes,moment,lite,cc,nn,ee,bank,room,a,d,hi,bill⟩:=cover
  have r:Ready s N H := ⟨grade.trans cc.symm,a,d,nn.le.trans order,ee.le.trans axisH⟩
  have ok:lite=false → Within s N:=fun h=>⟨(hi h).1,(hi h).2⟩
  exact close left right Crt word geo pass gp wh s bank room (by omega) (by omega)
    (by omega) r lite ok bill

theorem bank2888 : Bank 4029 2888 742177286651904 7412574847437 := by
  refine ⟨?_,?_,by decide,by decide,by decide,by decide,by unfold TerminalBanks.inside;decide,by decide⟩
  · let s:Shape:=⟨2888,4029,900,491000⟩
    have eq:=P1_7_1_2.six_nodeRows s (by decide) (by decide)
    have closed : 262144 * P1_7_1_2.sixPerNode (s.m - 2*s.J) s.J = 6 * 742177286651904 := by decide
    rw [closed] at eq
    change P1_7_1.nodeRows s≤_
    omega
  · exact _root_.ZPoleFast.certified_of_fast 4029 900 7412574847437 (by decide) (by decide +kernel)

theorem bank2916 : Bank 4068 2916 758396573712384 7646157426082 := by
  refine ⟨?_,?_,by decide,by decide,by decide,by decide,by unfold TerminalBanks.inside;decide,by decide⟩
  · let s:Shape:=⟨2916,4068,900,491000⟩
    have eq:=P1_7_1_2.six_nodeRows s (by decide) (by decide)
    have closed : 262144 * P1_7_1_2.sixPerNode (s.m - 2*s.J) s.J = 6 * 758396573712384 := by decide
    rw [closed] at eq
    change P1_7_1.nodeRows s≤_
    omega
  · exact _root_.ZPoleFast.certified_of_fast 4068 900 7646157426082 (by decide) (by decide +kernel)

theorem bank2965 : Bank 4137 2965 787225901793280 8071601921631 := by
  refine ⟨?_,?_,by decide,by decide,by decide,by decide,by unfold TerminalBanks.inside;decide,by decide⟩
  · let s:Shape:=⟨2965,4137,900,491000⟩
    have eq:=P1_7_1_2.six_nodeRows s (by decide) (by decide)
    have closed : 262144 * P1_7_1_2.sixPerNode (s.m - 2*s.J) s.J = 6 * 787225901793280 := by decide
    rw [closed] at eq
    change P1_7_1.nodeRows s≤_
    omega
  · exact _root_.ZPoleFast.certified_of_fast 4137 900 8071601921631 (by decide) (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end

