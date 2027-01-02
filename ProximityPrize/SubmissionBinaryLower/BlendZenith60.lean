import ProximityPrize.SubmissionBinaryLower.BlendStamp60
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open ubi Ew Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open Gj
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {dL:Om (FractionRing L[X])}
namespace aoV
variable {w G J m e H:ℕ} {g B h:L[X][X]} {P Q:I->L[X]}
  (v:aoV w G J m e g B P Q) (N:Ra (F:=L) dL)
  (hd:h.natDegree≤4)
  (eq:∀i,let y:=(algebraMap L[X] (FractionRing L[X])) (P i)/(algebraMap L[X] (FractionRing L[X])) (Q i);
      eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y B=(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y g)^2*(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y h)^3*dL.d2 y)
include v N hd eq in
lemma mri (i:I) (l:amw w H h)
  (n:2*G+3*H+w≤ J+2)
  (c:form B e (P i) (Q i)≠0):
  (form B e (P i) (Q i)).natDegree+2*(G+m*(Q i).natDegree)+3*(H+4*(Q i).natDegree) ≤
   J+e*(Q i).natDegree+2*(form g m (P i) (Q i)).natDegree+3*(form h 4 (P i) (Q i)).natDegree:=by
 have r:=v.bPu N hd eq i
 have j:=mul_ne_zero c (pow_ne_zero (2*m+15) (v.qn i))
 rw[r] at j
 have b:=left_ne_zero_of_mul j
 have a:=left_ne_zero_of_mul b
 have k:=congrArg natDegree r
 rw[natDegree_mul c (pow_ne_zero _ (v.qn i)),
  natDegree_mul b (pow_ne_zero _ (v.qn i)),
  natDegree_mul a (right_ne_zero_of_mul b),
  natDegree_mul (left_ne_zero_of_mul a) (right_ne_zero_of_mul a),
  natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
  Nat.add_mul,Nat.mul_assoc] at k
 have f:=bGp (d:=4) l (v.pd i)
 have o:=hPK _ _ (right_ne_zero_of_mul b)
 have p:=v.pd i
 omega
include v N hd eq in
lemma mrk (i:I) (f:amw w H h)
  (j:2*G+3*H+w≤ J+2) (k:form h 4 (P i) (Q i)≠0):
  X^(3*agb w H 4 h P Q none i+2*agb w G m g P Q none i)∣
  form (RG w J B none) e (up w P Q none i) (dn Q none i):=by
 rw[agb,agb,up,dn,aIo e v.bc (v.pd i),
  aIo m v.gc (v.pd i),aIo 4 f (v.pd i)]
 simp only[uni]
 by_cases c:form B e (P i) (Q i)=0
 ·simp[c,reflect_eq_zero_iff.mpr (rfl:(0:L[X])=0)]
 have n:=ay3 c (J+e*(Q i).natDegree) none
 rw[uni] at n
 rw[←sub_zero (X:L[X]),←C_0 (R:=L)]
 apply(le_rootMultiplicity_iff (a:=0) n).mp
 have a:=bGp (d:=m) v.gc (v.pd i)
 have b:=bGp (d:=4) f (v.pd i)
 rw[uuo _ _ (v.fn i) a,uuo _ _ k b,
  uuo _ _ c (bGp v.bc (v.pd i))]
 have l:=v.mri N hd eq i f j c
 omega
include v N hd eq in
lemma mrj (c:amw w H h) (b:2*G+3*H+w≤ J+2)
  (d:∀i,form h 4 (P i) (Q i)≠0) {k:Option L->I->ℕ}
  (a:∀i,k none i≤3*agb w H 4 h P Q none i):
  bWN w G J m e g B P Q k none:=by
 intro i
 refine⟨RG w J B none,(uuZ _ _ _).trans v.bd,by simp,fun _=>rfl,?_⟩
 intro j _
 exact(pow_dvd_pow _ (show 2*agb w G m g P Q none j+k none j≤
   3*agb w H 4 h P Q none j+2*agb w G m g P Q none j by have:=a j;omega)).trans
   (v.mrk N hd eq j c b (d j))
end aoV
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open Polynomial NQ ubi lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open TK ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:= high) "X" => Polynomial.X
noncomputable section
variable {D:kA}
open afk
open Gy.Od.SV Gy.Od.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ Gy Gj Gy.Od
open DF.acG.acd.afC
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
variable {d:Om (FractionRing K[X])} (N:Ra (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Gy.Od.ug1
open Gy.Push
open Gy.Push.a2E
variable {U:Finset K} {w H G J m e:ℕ} {h f g A:BiPoly L} {P Q:K->L[X]}
local notation "p₀" => (fun i:↥U=>P i)
local notation "q₀" => (fun i:↥U=>Q i)
def cLA (H:ℕ) (h:BiPoly L) (P Q:L[X]):ℕ:=H+4*Q.natDegree-(Push.form h 4 P Q).natDegree
include NL in
lemma lg4 (v:Nx L) (n:v.asD) (T:v.a≠0) (F:resultant v.f v.h 5 4≠0)
 (b:View w H h f v.h v.f)
 (sh:aoV w G J m e g A p₀ q₀) (R:h.natDegree≤4)
 (N:∀i:↥U,let y:=ψ (P i)/ψ (Q i)
    V(y) f=V(y) h*dL.d1 y/\V(y) A=(V(y) g)^2*(V(y) h)^3*dL.d2 y)
 (x:∀i:↥U,Push.form h 4 (P i) (Q i)≠0)
 (W:2*G+3*H+w≤J+2)
 (k:Option L→↥U->ℕ) (S:∀i:↥U,k none i=2*cLA H h (P i) (Q i)):
 bWN w G J m e g A p₀ q₀ k none ∧
 bHH w G m g p₀ q₀ k none (4*((resultant v.f v.h 5 4).rootMultiplicity 0:ℝ)):=by
 constructor
 ·apply sh.mrj NL R (fun i=>(N i).2) b.hc W x
  intro i
  rw[S,agb,up,dn,aIo 4 b.hc (sh.pd i)]
  simp only[uni]
  rw[uuo _ _ (x i) (bGp (d:=4) b.hc (sh.pd i))]
  unfold cLA
  omega
 let y (i:K):=ψ (P i)/ψ (Q i)
 let z (i:K):=aul w (y i)
 let r (i:K):=cLA H h (P i) (Q i)
 let B:=U.sup r
 have p (i:↥U):ψ (P i)=ψ (Q i)*y i:=by
  have q:ψ (Q i)≠0:=(_root_.map_ne_zero_iff ψ (IsFractionRing.injective _ _)).mpr (sh.qn i)
  exact(mul_div_cancel₀ _ q).symm
 have o (i:K) (c:i∈U):high 0 (z i):=hUc (p ⟨i,c⟩) (sh.qn _) (sh.pd _)
 have l (i:K) (c:i∈U):V(z i) v.f=V(z i) v.h*dL.d1 (z i):=b.dir NL (y i) (N ⟨i,c⟩).1
 have O (i:K) (c:i∈U):high (r i) (V(z i) v.h)∧¬high (r i+1) (V(z i) v.h):=by
  let j:↥U:=⟨i,c⟩
  exact(hJJ (cqj h (P i) (Q i) (sh.qn j) R) (sh.qn j) (x j) (b.hEq (y i))
   ((o i c).ev v.h)).2
 obtain⟨u,ua,M,un,D,_,_,a⟩:=hPP NL v n T F U z r B o l
  (fun i c=>(O i c).1) (fun i c=>(O i c).2) (fun i c=>Finset.le_sup (f:=r) c)
 choose s sr sy using fun i:↥U=>a i i.property
 have C:asa.inputs u false 0 false:=⟨ua,M,un,by intro h;contradiction⟩
 refine a2E.span C s _ _ (fun i:↥U=>z i) 0 (fun i=>aW6 _ (sh.qn i)) ?_ ?_ _ _ ?_ ?_ _ ?_
 ·intro i
  have t:=eDi (m:=1) (by rw[pow_one];exact p i:ψ (P i)=ψ (Q i)^1*y i) w
  rw[pow_one,one_mul,ceQ] at t
  change ψ (reflect (Q i).natDegree (Q i))*aul w (y i)=ψ (reflect (w+(Q i).natDegree) (P i))
  rw[cvE _ (sh.pd i)]
  exact t
 ·intro i;rw[zero_add];exact sy i
 ·intro i
  rw[S,sr]
  simp[bjQ,r]
 ·intro i;exact Nat.le_add_left _ _
 ·rw[D];simp[ail]
