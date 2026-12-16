import ProximityPrize.SubmissionBinaryLower.FourthAbFlux49
import ProximityPrize.SubmissionBinaryLower.PackOfFourthAbTransfer47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthSquareR47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthGHard47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthVWidth47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthAbFibre47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMatrixJets47

-- Source unit FourthAbPierce47.lean
section UnitOfFourthAbPierce47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
noncomputable section
namespace Span47
variable {s : f.Span47}
namespace Square
variable (g : s.Square) {r : f.Rich} (p : Parts (s:=s) r)

open B6407NativeLabelAssembly

namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i : K →+* F}
variable {g : s.Square} {p : Parts (s:=s) r} (b : Batch g p i)

namespace Pen
variable {b : Batch g p i} (l : Pen b)

theorem nonconstant (hq:q=1∨q=2) (ok:l.a0*l.c1+l.a1*l.c0≠0) : False := by
  have size := l.size
  obtain ⟨z,hz,maxb⟩:=Finset.exists_max_image l.V (fun z=>(b.β z).natDegree)
    (Finset.card_pos.mp (by omega))
  have card0 := Finset.card_erase_of_mem hz
  obtain ⟨y,h⟩:=Finset.card_pos.mp (by omega : 0<(l.V.erase z).card)
  have card1 := Finset.card_erase_of_mem h
  obtain ⟨ne,hy⟩:=Finset.mem_erase.mp h
  obtain ⟨U,sub,card⟩:=Finset.exists_subset_card_eq
    (by omega : 100≤((l.V.erase z).erase y).card)
  have dn:=l.cross_ne hq ok hz hy ne
  have pay:=l.bound49 hq hz hy dn U card sub
  have dr:=b.cross_degree (l.sub hz) (l.sub hy) (maxb y hy)
  have cap:=(b.row z (l.sub hz)).acaps
  have bill:=measure_stage2 (b.meas z (l.sub hz))
  omega

end Pen
end Batch

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbPierce47

-- Source unit FourthAbConstant47.lean
section UnitOfFourthAbConstant47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
noncomputable section
namespace Span47
variable {s : f.Span47}
namespace Square
variable (g : s.Square) {r : f.Rich} (p : Parts (s:=s) r)

open B6407NativeLabelAssembly

namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i : K →+* F}
variable {g : s.Square} {p : Parts (s:=s) r} (b : Batch g p i)

namespace Pen
variable {b : Batch g p i} (l : Pen b)

def cost := (l.a0^4+Ndom*l.c0^4)*r.l

theorem fee (k:l.a1=0 ∧ l.c1=0) {z:K} (hz:z∈l.V) :
    f.a z*b.m z^2=f.b z*l.L z^4*l.cost := by
  have ae:=(b.row _ (l.sub hz)).aeq
  have be:=(b.row _ (l.sub hz)).beq
  rw [←b.ae (l.sub hz),←b.βe (l.sub hz),l.ae z hz,l.ce z hz,k.1,k.2,mul_zero,
    add_zero,add_zero] at ae
  rw [←b.me (l.sub hz)] at be
  unfold cost
  linear_combination f.b z*r.l*ae+f.a z*be

theorem dependent (hq:q=1∨q=2) : (f.restrict (l.sub.trans b.sub)).Dependent := by
  rcases l.kind with k|non
  case inr => exact (l.nonconstant hq non).elim
  obtain ⟨R,U,V,rn,eq⟩:=l.interpolation hq k
  refine ⟨U^2,V^2,R^2*l.cost*(p.B 0)^2,R^2*l.cost*(p.B 1)^2,?_,?_⟩
  · have :=l.size
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0< l.V.card)
    have nz:=mul_ne_zero rn (mul_ne_zero (b.mn (l.sub hz)) (b.row z (l.sub hz)).bb)
    by_cases u:U=0
    · have v:V≠0 := by
        intro e
        apply nz
        rw [eq z hz,e,u,mul_zero,add_zero,mul_zero]
      exact Or.inr (Or.inl (pow_ne_zero _ v))
    · exact Or.inl (pow_ne_zero _ u)
  · intro z hz
    change f.a z*(U^2+C (z^q)^4*V^2)=f.b z*_
    have e:=congrArg (fun x:K[X]=>x^2) (eq z hz)
    change (R*(b.m z*p.BB z))^2=(l.L z^2*(U+C (z^q)^2*V))^2 at e
    rw [mul_pow (l.L z^2),add_pow_char _ _ 2] at e
    have dd:=l.fee k hz
    apply mul_left_cancel₀ (pow_ne_zero 4 (l.ln hz))
    unfold Parts.BB part at e
    rw [mul_pow,mul_pow,add_pow_char _ _ 2] at e
    linear_combination -f.a z*e+R^2*((p.B 0)^2+C (z^q)^2*(p.B 1)^2)*dd
end Pen
end Batch

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbConstant47

-- Source unit FourthAbBoth47.lean
section UnitOfFourthAbBoth47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
noncomputable section
namespace Span47
variable {s : f.Span47}
namespace Square
variable (g : s.Square) {r : f.Rich} (p : Parts (s:=s) r)

open B6407NativeLabelAssembly

end Square
theorem abBothFlat (s:f.Span47) (hard:f.Hard) (ab:f.AbHard47)
    (hq:q=1∨q=2) (hs:10000000000≤ S.card) (flat:∀j,s.T j=0) :
    ∃U:Finset K,∃sub:U⊆S,500000000≤ U.card ∧ (f.restrict sub).Dependent := by
  rcases s.primitiveSquare hq hs flat with dep|⟨t,g,U,sub,sz,det⟩
  · exact dep
  by_cases e:(f.restrict sub).Dependent
  · exact ⟨U,sub,by omega,e⟩
  obtain ⟨r,h⟩:=g.abRows47 hard.1 ab
  obtain ⟨x,hx,y,hy,ne⟩:=Finset.one_lt_card.mp (show 1< S.card by omega)
  obtain ⟨wide,_,_,rows⟩:=hard
  have bn (z:K) (hz:z∈S) := (rows z hz).1
  obtain ⟨p⟩:=g.parts r (g.zero_both r wide hq hx hy (bn x hx) (bn y hy) ne)
  let data (z:K) (hz:z∈S) : Square.AbRow g p z := Classical.choice (h p z hz)
  obtain ⟨b⟩:=g.batch47 p (algebraMap K (AlgebraicClosure K)) U sub sz det e ab.1 ab.2.1 data
  obtain ⟨l⟩:=b.pencil hq
  have :=l.size
  exact ⟨l.V,l.sub.trans b.sub,by omega,l.dependent hq⟩
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbBoth47

-- Source unit FourthAbReduction47.lean
section UnitOfFourthAbReduction47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

namespace Family47
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

theorem abReduction47 (hard : f.Hard) (_wider : f.Wider) (ab : f.AbHard47)
    (hq : q=1∨q=2) (hs : 10000000000≤ S.card) :
    ∃U : Finset K,∃sub:U⊆S,100000000≤ U.card ∧ (f.restrict sub).Dependent := by
  apply f.spanReduce47 hard hq hs
  intro s flat
  obtain ⟨U,sub,sz,dep⟩:=s.abBothFlat hard ab hq hs flat
  exact ⟨U,sub,by omega,dep⟩

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbReduction47

-- Source unit FourthExtend47.lean
section UnitOfFourthExtend47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



namespace Family47
open Span47
variable {S : Finset K} {q : ℕ} (f:Family47 S q)

theorem extend_eq47 {u v:K→ K[X]} {i j:ℕ} (hu:Param47 S i u) (hv:Param47 S j v)
    {U:Finset K} (sub:U⊆S) (su:i< U.card) (sv:j< U.card)
    (e:∀z∈U,u z=v z) : ∀z∈S,u z=v z := by
  intro z hz
  rw [hu.interpolate sub su z hz,hv.interpolate sub sv z hz]
  exact Finset.sum_congr rfl fun y hy=>by rw [e _ hy]

theorem extendDependent47 (pa : Param47 S 84 f.a) (pb : Param47 S 84 (fun z=>f.H*f.b z))
    (hq:q=1∨q=2) {U:Finset K} (sub:U⊆S) (hs:100≤ U.card)
    (dep:(f.restrict sub).Dependent) : f.Dependent := by
  obtain ⟨A,B,C0,D0,n,e⟩:=dep
  have x:=Param47.scalar (S:=S) q
  have u:=(Param47.const (S:=S) f.H).mul (pa.mul ((Param47.const A).add
     ((x.pow 4).mul (Param47.const B))))
  have v:=pb.mul ((Param47.const C0).add ((x.pow 2).mul (Param47.const D0)))
  refine ⟨A,B,C0,D0,n,?_⟩
  have r:=extend_eq47 u v sub (by omega) (by omega)
  intro z hz
  apply mul_left_cancel₀ f.hn
  rw [←mul_assoc f.H (f.b z)]
  apply r _ z hz
  intro y hy
  rw [mul_assoc f.H (f.b y)]
  exact congrArg (fun x:K[X]=>f.H*x) (e y hy)

theorem extendLinear47 (pa : Param47 S 84 f.a) (pb : Param47 S 84 (fun z=>f.H*f.b z))
    (hq:q=1∨q=2) {U:Finset K} (sub:U⊆S) (hs:100≤ U.card)
    (lin:(f.restrict sub).Linear) : f.Linear := by
  obtain ⟨A,B,C0,n,e⟩:=lin
  have x:=Param47.scalar (S:=S) q
  have u:=(Param47.const (S:=S) f.H).mul (pa.mul ((Param47.const A).add
     ((x.pow 2).mul (Param47.const B))))
  have v:=pb.mul (Param47.const C0)
  refine ⟨A,B,C0,n,?_⟩
  have r:=extend_eq47 u v sub (by omega) (by omega)
  intro z hz
  apply mul_left_cancel₀ f.hn
  rw [←mul_assoc f.H (f.b z)]
  apply r _ z hz
  intro y hy
  rw [mul_assoc f.H (f.b y)]
  exact congrArg (fun x:K[X]=>f.H*x) (e y hy)
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthExtend47

-- Source unit FourthAllLinear47.lean
section UnitOfFourthAllLinear47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
set_option maxHeartbeats 960000
namespace Family47
open V47
variable {S : Finset K} {q : ℕ} (f : Family47 S q)
theorem fullLinear47 (hard:f.Hard) (wide:f.Wider) (ready:f.GHard47 ∨ f.AbHard47)
    (hq:q=1∨q=2) (hs : 10000000000≤ S.card)
    (stable49 : ∃den:ℕ,∀z∈S,(B6407ScaledShearPullback.denominator (f.a z)).natDegree=den) : f.Linear := by
  have data : Span47.Param47 S 84 f.a ∧ Span47.Param47 S 84 (fun z=>f.H*f.b z) :=
    ready.elim (fun h => ⟨h.1,h.2.1⟩) (fun h => ⟨h.1,h.2.1⟩)
  have part := ready.elim (fun g => f.gReduction47 hard wide g hq hs)
    (fun ab => f.abReduction47 hard wide ab hq hs)
  obtain ⟨U,sub,sz,dep⟩ := part
  have d := f.extendDependent47 data.1 data.2 hq sub (by omega) dep
  obtain ⟨J,k,s,_,_,_,lin⟩ := f.lower47 hq (by omega) d hard wide ready stable49
  exact f.extendLinear47 data.1 data.2 hq k (by omega) lin
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAllLinear47

-- Source unit FourthLinear47.lean
section UnitOfFourthLinear47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 850000

namespace Family47
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

theorem normLinear (hq:q=1∨q=2) (hs:100000000≤ S.card) (lin:f.Linear) :
    ∃ U⊆S, S.card ≤ U.card + 30000000 ∧ ∃ A B0 B1 C0 C1 C2 C3 : K[X],
      A≠0 ∧ A.natDegree≤308000 ∧ B0.natDegree≤308000 ∧ B1.natDegree≤308000 ∧
      C0.natDegree≤4502300 ∧ C1.natDegree≤4502300 ∧ C2.natDegree≤4502300 ∧ C3.natDegree≤4502300 ∧
      ∀ z∈U, (∃ h : K[X], f.a z=h*A ∧ f.b z=h*(B0+zc47 q z*B1) ∧
        f.c z=h*cubic47 (zc47 q z) C0 C1 C2 C3) ∧
        f.H^3 ∣ cubic47 (zc47 q z) C0 C1 C2 C3+A*(f.Y0+C (z^q)*f.Y1)^4+
        f.H*(B0+zc47 q z*B1)*(f.Y0+C (z^q)*f.Y1)^2 := by
  obtain ⟨u,v,r,rn,h⟩ := lin
  have pair : Pair47 f True r 0 u v 0 := by
    refine ⟨?_,?_,fun _ => ⟨rfl,rfl⟩,fun n => (n trivial).elim⟩
    · intro z hz;simpa only [ax47,mul_zero,add_zero] using rn
    · intro z hz;simpa only [ax47,bx47,mul_zero,add_zero,zc47] using h z hz
  obtain ⟨p⟩ := pair.pack hq hs
  obtain ⟨t,w⟩ := p.low trivial
  have sz := p.card
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0< p.I₀.card)
  refine ⟨p.I₀,p.sub,by omega,p.R,p.U,p.V,p.c₀,p.c₁,p.c₂,p.c₃,?_,p.rd,p.ud,p.vd,
    p.c0d,p.c1d,p.c2d,p.c3d,?_⟩
  · simpa only [ax47,t,mul_zero,add_zero] using p.active i hi
  intro z hz
  simpa only [ax47,bx47,t,w,mul_zero,add_zero] using And.intro (p.factor z hz) (p.contact z)

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinear47

-- Source unit FourthLinearJet47.lean
section UnitOfFourthLinearJet47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

structure LinearJet where
  A : K[X]
  B₀ : K[X]
  B₁ : K[X]
  C₀ : K[X]
  C₁ : K[X]
  P : K[X]
  h : K → K[X]
  an : A≠0
  ad : A.natDegree≤308000
  b0d : B₀.natDegree≤308000
  b1d : B₁.natDegree≤308000
  c0d : C₀.natDegree≤4502300
  c1d : C₁.natDegree≤4502300
  pd : P.natDegree≤2414298
  ea : ∀z∈S,f.a z=h z*A
  eb : ∀z∈S,f.b z=h z*(B₀+zc47 q z*B₁)
  ec : ∀z∈S,f.c z=h z*(C₀+zc47 q z*f.H*P+zc47 q z^2*C₁)
  j0 : f.H^3∣C₀+A*f.Y0^4+f.H*B₀*f.Y0^2
  j1 : f.H^3∣C₁+A*f.Y1^4+f.H*B₁*f.Y1^2
  j2 : f.H^2∣P+(B₀*f.Y1^2+B₁*f.Y0^2)

theorem linearJet (hq:q=1∨q=2) (hs:100000000≤ S.card) (lin:f.Linear) :
    ∃ U : Finset K,∃sub:U⊆S,70000000≤ U.card ∧ S.card≤ U.card+30000000 ∧ Nonempty (f.restrict sub).LinearJet := by
  obtain ⟨U,sub,sz,A,B0,B1,C0,C1,C2,C3,an,ad,d0,d1,e0,e1,e2,e3,h⟩ :=
    f.normLinear hq hs lin
  let D0 := C0+A*f.Y0^4+f.H*B0*f.Y0^2
  let D1 := C1+f.H*(B0*f.Y1^2+B1*f.Y0^2)
  let D2 := C2+A*f.Y1^4+f.H*B1*f.Y1^2
  have div (z : K) (hz : z∈U) : f.H^3∣cubic47 (zc47 q z) D0 D1 D2 C3 := by
    convert (h z hz).2 using 1
    unfold cubic47 D0 D1 D2 zc47
    rw [show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
    ring
  obtain ⟨j0,j2,j1,h3⟩ := cubic47_dvd hq (by omega : 4≤ U.card) div
  have z3 : C3=0 := by
    by_contra n
    have := natDegree_le_of_dvd h3 n
    rw [natDegree_pow] at this
    have := f.hd
    omega
  have hp : f.H∣C1 := by
    have v := (dvd_pow_self f.H (by decide : 3≠0)).trans j2
    have dv := dvd_sub v (dvd_mul_right f.H (B0*f.Y1^2+B1*f.Y0^2))
    rw [show D1-f.H*(B0*f.Y1^2+B1*f.Y0^2)=C1 by unfold D1;ring] at dv
    exact dv
  obtain ⟨P,ep⟩ := hp
  have pd : P.natDegree≤2414298 := by
    by_cases pn : P=0
    · simp [pn]
    rw [ep,natDegree_mul f.hn pn] at e1
    have := f.hd
    omega
  have jP : f.H^2∣P+(B0*f.Y1^2+B1*f.Y0^2) := by
    unfold D1 at j2
    rw [ep,←mul_add,pow_succ' f.H 2,mul_dvd_mul_iff_left f.hn] at j2
    exact j2
  choose! g ga gb gc using fun z hz => (h z hz).1
  refine ⟨U,sub,by omega,sz,A,B0,B1,C0,C2,P,g,an,ad,d0,d1,e0,e2,pd,ga,gb,?_,j0,j1,jP⟩
  intro z hz
  change f.c z=g z*(C0+zc47 q z*f.H*P+zc47 q z^2*C2)
  rw [gc z hz,cubic47,z3,ep]
  ring

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearJet47
