import ProximityPrize.SubmissionBinaryLower.BlendPatch60
import ProximityPrize.SubmissionBinaryLower.BlendStamp60
set_option linter.all false

set_option Elab.async false
section
set_option maxHeartbeats 1120000
set_option maxRecDepth 6800
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD B6407Prefix B6407Prefix.Jet49 FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Blend
local notation "Fr" => FractionRing L[X]
local notation "φ" => algebraMap L[X] Fr
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f B g:BiPoly L} {a b c:L[X]} {m e:ℕ}
include N in
theorem markPaid [Fintype I] (α:L) (P Q:I→ L[X]) (y:I→ Fr) (r:I→ℕ) (w:ℕ)
 (src:h=C a*X^4+C b*X^2+C c) (hd:h.natDegree≤4) (fd:f.natDegree≤5)
 (qn:∀i,(Q i).eval 0≠0) (rep:∀i,φ (Q i)*y i=φ (P i))
 (slo:∀i,V(y i) h*d.d1 (y i)=V(y i) f)
 (val:∀i,high (r i) (V(y i) h)) (top:∀i,¬ high (r i+1) (V(y i) h))
 (wd:w=0∨w=2∨w=4∧X∣b)
 (win:∀i,(P i).eval 0=α*(Q i).eval 0→ w≤r i+1):
 ∃J:BiPoly L,J.natDegree≤13∧∀i,(P i).eval 0=α*(Q i).eval 0→
  high (2*r i+w) (V(y i) h^3*d.d2 (y i)+V(y i) J):=by
 let tag:=fun i=>(P i).eval 0=α*(Q i).eval 0
 have hy (i:I) (hi:tag i):high 0 (y i)∧high 1 (y i+φ (C α)):=finiteHit (Or.inr (qn i)) hi (rep i)
 by_cases ex:∃i,tag i∧r i<w
 case neg=>
  refine ⟨0,by simp,fun i hi=>?_⟩
  have h:w≤r i:=le_of_not_gt (fun t=>ex ⟨i,hi,t⟩)
  rw[map_zero,add_zero]
  exact (((val i).pow 3).mul (regular12 N (hy i hi).1).2).down (by omega)
 obtain ⟨i,hi,lt⟩:=ex
 have u:=win i hi
 have patch:∃A J:BiPoly L,A.natDegree≤4∧h=C X*A+J∧∀j,tag j→ high (r j+1) (V(y j) J):=by
  rcases wd with rfl|rfl|⟨rfl,b0⟩
  ·omega
  ·exact peak1 src hd tag y r hy (fun j _=>val j) (fun j ht=>by have:=win j ht;omega) i hi
    (by simpa only [show r i+1=2 by omega] using top i)
  ·exact peak3 src hd b0 tag y r hy (fun j _=>val j) (fun j ht=>by have:=win j ht;omega) i hi
    (by simpa only [show r i+1=4 by omega] using top i)
 obtain ⟨A,J,ad,eq,res⟩:=patch
 refine ⟨_,modQ_degree α ad fd hd,?_⟩
 intro j hj
 have z:=win j hj
 have lo:2≤w:=by rcases wd with h|h|h<;>omega
 exact (jetVar N (r j-1) α eq (hy j hj).1 (hy j hj).2 ((val j).down (by omega))
    ((res j hj).down (by omega)) (slo j)).down (by omega)
include N in
theorem corr [Fintype I] (α:L) (P Q:I→ L[X]) (y:I→ Fr) (r k:I→ℕ) (w:ℕ)
 (src:h=C a*X^4+C b*X^2+C c) (hd:h.natDegree≤4) (fd:f.natDegree≤5)
 (gd:g.natDegree≤m) (bd:B.natDegree≤e) (room:2*m+14≤e)
 (qn:∀i,(Q i).eval 0≠0) (rep:∀i,φ (Q i)*y i=φ (P i))
 (slo:∀i,V(y i) h*d.d1 (y i)=V(y i) f)
 (recov:∀i,V(y i) B=V(y i) g^2*(V(y i) h^3*d.d2 (y i)))
 (val:∀i,high (r i) (V(y i) h)) (top:∀i,¬ high (r i+1) (V(y i) h))
 (wd:w=0∨w=2∨w=4∧X∣b)
 (win:∀i,(P i).eval 0=α*(Q i).eval 0→ w≤r i+1)
 (ke:∀i,k i=2*r i+(if (P i).eval 0=α*(Q i).eval 0 then w else 0)):
 Corrections g B m e P Q (fun i=>rootMultiplicity 0 (form g m (P i) (Q i))) k:=by
 obtain ⟨J,jd,bill⟩:=markPaid N α P Q y r w src hd fd qn rep slo val top wd win
 have hn (i:I):Q i≠0:=by intro z;exact qn i (by rw[z,eval_zero])
 have dv (i:I):X^(rootMultiplicity 0 (form g m (P i) (Q i)))∣form g m (P i) (Q i):=by
  simpa only [map_zero,sub_zero] using pow_rootMultiplicity_dvd (form g m (P i) (Q i)) 0
 intro i
 by_cases hit:(P i).eval 0=α*(Q i).eval 0
 ·obtain ⟨sz,dv1,be⟩:=patchSize gd bd room jd
  refine ⟨_,sz,dv1,be,?_⟩
  intro j cr
  have h:=sameHit (Or.inr (qn i)) hit cr
  rw[ke,ite_eq_left h]
  exact chargeBound gd bd room jd (hn j) (rep j) (recov j) (dv j) (bill _ h)
 have zd:(0:BiPoly L).natDegree≤13:=by simp
 obtain ⟨sz,dv1,be⟩:=patchSize gd bd room zd
 refine ⟨_,sz,dv1,be,?_⟩
 intro j cr
 have h:(P j).eval 0≠α*(Q j).eval 0:=by
  intro u
  refine hit (sameHit (Or.inr (qn j)) u ?_)
  rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at cr ⊢
  rw[mul_comm,←cr,mul_comm]
 have h0:high 0 (y j):=by apply divreg (qn j);rw[rep];exact high.basic _
 rw[ke,ite_eq_right h,add_zero]
 apply chargeBound gd bd room zd (hn j) (rep j) (recov j) (dv j)
 rw[map_zero,add_zero]
 exact (((val j).pow 3).mul (regular12 N h0).2).down (by omega)
end Blend
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
open Jet49
open Darboux51.Sections51.Grove Darboux51.Sections51.Move51
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open B6407NativePlace Darboux51 FifthJet Darboux51.Sections51
open Twin.Cool.Link.Root
namespace Crop51
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Darboux51.Sections51.Mirror51
open Darboux51.Push
open Darboux51.Push.Blend
local notation "μ" => mapRingHom ι
variable {U:Finset K} {w H G J m e:ℕ} {g A:BiPoly L} {P Q:K→ K[X]}
local notation "p₀" => (fun i:↥U=>μ (P i))
local notation "q₀" => (fun i:↥U=>μ (Q i))
def bill60 (D:KerD45Data) (P Q:K[X]) (v:L):ℕ:=
  2*r51 D P Q v+(if (μ P).eval v=centre60 D v*(μ Q).eval v then feeAt60 D v else 0)
theorem image60 (D:KerD45Data) (P Q:K[X]) (qn:Q≠0):
 Push.form (h D) 4 (μ P) (μ Q)=μ (liftH D P Q):=by
 have q:φ Q≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr qn
 have b:φ Q*(φ P/φ Q)=φ P:=mul_div_cancel₀ _ q
 have k:Push.form D.f1 4 P Q=liftH D P Q:=by
  apply IsFractionRing.injective K[X] EK
  rw[frmRat _ _ D.f1_natDegree_eq.le qn b,(hom51 D _ _ _ b.symm).1]
 rw[←k,Push.form_map]
theorem quotient60 (P Q:K[X]):
 liftRat K L (φ P/φ Q)=ψ (μ P)/ψ (μ Q):=by
 rw[map_div₀,liftRat_map,liftRat_map]
theorem order60 (D:KerD45Data) (P Q:K[X]) (v:L) (qn:(μ Q).eval v≠0)
 (nn:liftH D P Q≠0) (hd:(h D).natDegree≤4):
 let y:=move v (ψ (μ P)/ψ (μ Q))
 let z:=V(y) ((h D).map (shifted v))
 high (r51 D P Q v) z∧¬high (r51 D P Q v+1) z:=by
 intro y z
 have n:μ Q≠0:=fun e=>qn (by rw[e,eval_zero])
 have b:Q≠0:=fun e=>n (by rw[e,map_zero])
 have nv:μ (liftH D P Q)≠0:=Graph47.mapped nn
 have a:=congrArg (move v) (formFrac (h D) (μ P) (μ Q) n hd)
 rw[image60 _ _ _ b,map_mul,map_pow,move_eval,move_map v (μ Q),←map_pow ψ] at a
 change move v (ψ (μ (liftH D P Q)))=ψ ((taylor v (μ Q))^4)*z at a
 constructor
 ·apply divreg (Q:=(taylor v (μ Q))^4) (by rw[eval_pow,taylor_eval,zero_add];exact pow_ne_zero _ qn)
  rw[←a,move_map]
  exact hpoly ((taylor_power_dvd _ _ _).mpr (pow_rootMultiplicity_dvd _ _))
 intro r
 have h₁:=high.mul (high.basic ((taylor v (μ Q))^4)) r
 rw[zero_add,←a] at h₁
 have ord:rootMultiplicity v (μ (liftH D P Q))+1≤rootMultiplicity v (μ (liftH D P Q)):=
  (le_rootMultiplicity_iff nv).mpr (high_power v h₁)
 omega
