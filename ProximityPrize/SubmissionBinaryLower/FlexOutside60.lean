import ProximityPrize.SubmissionBinaryLower.FlexOutsideBound63
import ProximityPrize.SubmissionBinaryLower.FlexGrid60
set_option linter.all false
set_option Elab.async false
section
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Outside
variable {h B:L[X][X]} {e c v t:ℕ} {P Q:I→ L[X]}
section
theorem billed60 [Fintype I] [Infinite L] {z:ℝ} (pos:0< Fintype.card I)
  (ze:z=zFlex60 e) (lo:13≤ e) (hi:e≤15) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=capV a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+recovery60 e*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    ≤(if e=13 then 30 else 28)*(c:ℝ)+19*t:=by
  exact billed63 pos (.inl ⟨ze,rfl⟩) lo hi hd bd rn hn vp qn pq fn raw
end
end Outside
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Frame
variable {w G H J e:ℕ} {g h B:L[X][X]} {P Q:I→ L[X]} (f:Frame w G H J e g h B P Q)
include f
theorem unmarked60 [Fintype I] [Infinite L] {z:ℝ}
  (pos:0< Fintype.card I) (ze:z=zFlex60 e)
  (lo:13≤ e) (hi:e≤15) (x:Option L) (T:L[X])
  (raw:∀i,X^(3*valueG w H 4 h P Q x i+2*varG w G g x) ∣
   X^(2*tord T x)*form (chart w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0):
  ∃c:ℕ,(C (X^c):L[X][X])∣chart w H h x ∧
  let n:ℝ:=Fintype.card I
  6*(z/n)*(∑i,(valueG w H 4 h P Q x i:ℝ))+recovery60 e*varG w G g x-
   varRes w H J e h B x-3*(z/n)^2*(∑i,∑j,metric w G H g h P Q p x i j)
    ≤(if e=13 then 30 else 28)*(c:ℝ)+19*tord T x:=by
  have n:=chart_ne f.hSheet.gn w H x
  obtain ⟨c,u,v,pr⟩:=primitiveFactor n.1
  have bd:(chart w J B x).natDegree≤ e:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (infinity_ordinate _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact (chart_ne bn w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have rn:=f.chart_rn x
  have fn (i:I):form (chart w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,form_place 4 f.hc (f.sheet.pd i)]
   exact uni_ne (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  rw[v] at hd
  rw[v] at rn
  unfold valueG at raw
  rw[v] at fn raw
  unfold metric valueG varRes
  rw[pe,v]
  have pay:=Outside.billed60 (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=chart w J B x) (v:=varG w G g x) (t:=tord T x) pos ze lo hi hd bd rn pr (f.posPrim x)
   (fun i=>uni_ne (f.sheet.qn i) _ _) (f.sheet.local_pair x) fn raw
  exact pay
end Frame
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
include NL in
theorem unsite60 (x:Option L) (hx:¬token D x=1)
  (zero:∀y,x=some y→ marksLow D T y=0):
  ∃c:ℕ,(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ x∧t.excess60 x≤(if t.tier.e=13 then 30 else 28)*(c:ℝ)+19*tord (μ T) x:=by
  have tx:token D x=0:=by have:=token_le D x;omega
  let p:=wage t.P t.Q (target D) (marksLow D T)
  have px:p x=fun _=>0:=by
   funext i
   cases x with
   | none=>rfl
   | some y=>simp only[p,wage,zero y rfl,ite_self]
  have n:0< Fintype.card (↥t.labels):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  obtain ⟨c,div,fee⟩:=t.frame.unmarked60 n rfl t.tier.low t.tier.high x (μ T) (t.raw NL x) p px
  refine ⟨c,div,?_⟩
  unfold excess60
  simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,tx,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[metric,px] at fee
  exact fee
