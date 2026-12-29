import ProximityPrize.SubmissionBinaryLower.BlendStamp60
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open FifthJet
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {dL:Hasse (FractionRing L[X])}
namespace Sheet
variable {w G J m e H:ℕ} {g B h:L[X][X]} {P Q:I-> L[X]}
  (v:Sheet w G J m e g B P Q) (N:Native (F:=L) dL)
  (hd:h.natDegree<=4)
  (eq:∀i,let y:=(algebraMap L[X] (FractionRing L[X])) (P i)/(algebraMap L[X] (FractionRing L[X])) (Q i);
      eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y B=(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y g)^2*(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y h)^3*dL.d2 y)
include v N hd eq in
theorem uDQC (i:I) (hc:WeightedCap w H h)
  (bj:2*G+3*H+w<= J+2)
  (bn:form B e (P i) (Q i)≠0):
  (form B e (P i) (Q i)).natDegree+2*(G+m*(Q i).natDegree)+3*(H+4*(Q i).natDegree) <=
   J+e*(Q i).natDegree+2*(form g m (P i) (Q i)).natDegree+3*(form h 4 (P i) (Q i)).natDegree:=by
 have r:=v.cleared N hd eq i
 have nz:=mul_ne_zero bn (pow_ne_zero (2*m+15) (v.qn i))
 rw[r] at nz
 have nz':=left_ne_zero_of_mul nz
 have nz'':=left_ne_zero_of_mul nz'
 have d0:=congrArg natDegree r
 rw[natDegree_mul bn (pow_ne_zero _ (v.qn i)),
  natDegree_mul nz' (pow_ne_zero _ (v.qn i)),
  natDegree_mul nz'' (right_ne_zero_of_mul nz'),
  natDegree_mul (left_ne_zero_of_mul nz'') (right_ne_zero_of_mul nz''),
  natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
  Nat.add_mul,Nat.mul_assoc] at d0
 have f:=form_deg (d:=4) hc (v.pd i)
 have f2:=uBDb _ _ (right_ne_zero_of_mul nz')
 have f3:=v.pd i
 omega
include v N hd eq in
theorem uDQE (i:I) (hc:WeightedCap w H h)
  (bj:2*G+3*H+w<= J+2) (hn:form h 4 (P i) (Q i)≠0):
  X^(3*valueG w H 4 h P Q none i+2*valueG w G m g P Q none i)∣
  form (chart w J B none) e (up w P Q none i) (dn Q none i):=by
 rw[valueG,valueG,up,dn,form_place e v.bc (v.pd i),
  form_place m v.gc (v.pd i),form_place 4 hc (v.pd i)]
 simp only[uni]
 by_cases bn:form B e (P i) (Q i)=0
 .simp[bn,reflect_eq_zero_iff.mpr (rfl:(0:L[X])=0)]
 have n:=uni_ne bn (J+e*(Q i).natDegree) none
 rw[uni] at n
 rw[<-sub_zero (X:L[X]),<-C_0 (R:=L)]
 apply (le_rootMultiplicity_iff (a:=0) n).mp
 have a:=form_deg (d:=m) v.gc (v.pd i)
 have b:=form_deg (d:=4) hc (v.pd i)
 rw[uuo _ _ (v.fn i) a,uuo _ _ hn b,
  uuo _ _ bn (form_deg v.bc (v.pd i))]
 have de:=v.uDQC N hd eq i hc bj bn
 omega
include v N hd eq in
theorem uDQD (hc:WeightedCap w H h) (bj:2*G+3*H+w<= J+2)
  (hn:∀i,form h 4 (P i) (Q i)≠0) {k:Option L-> I->ℕ}
  (small:∀i,k none i<=3*valueG w H 4 h P Q none i):
  fixes w G J m e g B P Q k none:=by
 intro i
 refine ⟨chart w J B none,(uuZ _ _ _).trans v.bd,by simp,fun _=>rfl,?_⟩
 intro j _
 exact (pow_dvd_pow _ (show 2*valueG w G m g P Q none j+k none j<=
   3*valueG w H 4 h P Q none j+2*valueG w G m g P Q none j by have:=small j;omega)).trans
   (v.uDQE N hd eq j hc bj (hn j))
end Sheet
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open ucH.uco.ug1
open ucH.Push
open ucH.Push.Blend
variable {U:Finset K} {w H G J m e:ℕ} {h f g A:BiPoly L} {P Q:K-> L[X]}
local notation "p₀" => (fun i:↥U=>P i)
local notation "q₀" => (fun i:↥U=>Q i)
def uAB5 (H:ℕ) (h:BiPoly L) (P Q:L[X]):ℕ:=H+4*Q.natDegree-(Push.form h 4 P Q).natDegree
include NL in
theorem uBT9 (v:Curve L) (prim:v.Prim) (an:v.a≠0) (rn:resultant v.f v.h 5 4≠0)
 (view:View w H h f v.h v.f)
 (sh:Sheet w G J m e g A p₀ q₀) (hd:h.natDegree<=4)
 (eq:∀i:↥U,let y:=ψ (P i)/ψ (Q i)
    V(y) f=V(y) h*dL.d1 y/\V(y) A=(V(y) g)^2*(V(y) h)^3*dL.d2 y)
 (hn:∀i:↥U,Push.form h 4 (P i) (Q i)≠0)
 (bj:2*G+3*H+w<=J+2)
 (k:Option L→↥U->ℕ) (ke:∀i:↥U,k none i=2*uAB5 H h (P i) (Q i)):
 fixes w G J m e g A p₀ q₀ k none /\
 covers w G m g p₀ q₀ k none (4*((resultant v.f v.h 5 4).rootMultiplicity 0:ℝ)):=by
 constructor
 .apply sh.uDQD NL hd (fun i=>(eq i).2) view.hc bj hn
  intro i
  rw[ke,valueG,up,dn,form_place 4 view.hc (sh.pd i)]
  simp only[uni]
  rw[uuo _ _ (hn i) (form_deg (d:=4) view.hc (sh.pd i))]
  unfold uAB5
  omega
 let y (i:K):=ψ (P i)/ψ (Q i)
 let z (i:K):=revTag w (y i)
 let r (i:K):=uAB5 H h (P i) (Q i)
 let B:=U.sup r
 have rep (i:↥U):ψ (P i)=ψ (Q i)*y i:=by
  have q:ψ (Q i)≠0:=(_root_.map_ne_zero_iff ψ (IsFractionRing.injective _ _)).mpr (sh.qn i)
  exact (mul_div_cancel₀ _ q).symm
 have reg (i:K) (hi:i∈U):high 0 (z i):=uBPo (rep ⟨i,hi⟩) (sh.qn _) (sh.pd _)
 have graph (i:K) (hi:i∈U):V(z i) v.f=V(z i) v.h*dL.d1 (z i):=view.dir NL (y i) (eq ⟨i,hi⟩).1
 have ex (i:K) (hi:i∈U):high (r i) (V(z i) v.h)/\¬high (r i+1) (V(z i) v.h):=by
  let j:↥U:=⟨i,hi⟩
  exact (uAuY (formFrac h (P i) (Q i) (sh.qn j) hd) (sh.qn j) (hn j) (view.hEq (y i))
   ((reg i hi).ev v.h)).2
 obtain ⟨u,ua,up',un,mul,_,_,a⟩:=uBDh NL v prim an rn U z r B reg graph
  (fun i hi=>(ex i hi).1) (fun i hi=>(ex i hi).2) (fun i hi=>Finset.le_sup (f:=r) hi)
 choose s sr sy using fun i:↥U=>a i i.property
 have inp:Scene.inputs u false 0 false:=⟨ua,up',un,by intro h;contradiction⟩
 refine Blend.span inp s _ _ (fun i:↥U=>z i) 0 (fun i=>atZero _ (sh.qn i)) ?_ ?_ _ _ ?_ ?_ _ ?_
 .intro i
  have t:=turn44 (m:=1) (by rw[pow_one];exact rep i:ψ (P i)=ψ (Q i)^1*y i) w
  rw[pow_one,one_mul,revMap] at t
  change ψ (reflect (Q i).natDegree (Q i))*revTag w (y i)=ψ (reflect (w+(Q i).natDegree) (P i))
  rw[invRefl _ (sh.pd i)]
  exact t
 .intro i;rw[zero_add];exact sy i
 .intro i
  rw[ke,sr]
  simp[fee0,r]
 .intro i;exact Nat.le_add_left _ _
 .rw[mul];simp[allowance]
