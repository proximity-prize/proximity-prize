import ProximityPrize.SubmissionBinaryLower.FourthPrRate48
import ProximityPrize.SubmissionBinaryLower.PayShape68
import ProximityPrize.SubmissionBinaryLower.ActiveShape68
set_option Elab.async false

set_option linter.all false

section UnitBlockInfNatPartition51
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open AlphaTerminalLog6430
open B6407H16Total (nativeExceptional)
open B6407GateOrdinary
open B6407MixedTotal (regular three)
open B6407HybridP64 (linePow)
open B6430StrongFourthGates.Motion48 (Pressure Toll effective workload gate2Weight A48)
open Family47.LinearJet.Pencil.Reduced
open Family47.LinearJet.Pencil.Reduced.Equiv
open B6407Prefix.Sphere47 (Tloss47)
open Tangent47 (fit_unit)
section
variable (u:v.Equiv w) (x:Pin f w g P Az)
def Plan51 (u:v.Equiv w) (x:Pin f w g P Az) (lite:Bool) (V:Finset K) (o d β:ℕ) (tax:K→ℕ):Prop:=
 β≤1∧(β=0→p.r₀.derivative=0∧p.r₁.derivative=0) ∧
 (∀y∈V,tax y≤10240*(p.r u.z).natDegree) ∧
 ((o=0∧d=0∧tax=0∧((β=0∧(p.r u.z).natDegree≤36) ∨
  β=1∧∀y∈V,(gap u y).natDegree=(p.r u.z).natDegree)) ∨
  (o=1∧d=(p.r u.z).natDegree∧36≤ d∧tax=gain u lite∧β=0 ∧
  ∀y∈V,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY))
theorem prepare51 (lite:Bool) (hq:q=1∨q=2) (wh:g.WF≤5604747) {U:Finset K} {B:K→ K[X]}
  (ok:∀y∈U,u.Admit B g y):
  ∃V⊆U,U.card≤ V.card+30000000∧∃o d β:ℕ,∃tax:K→ℕ,Plan51 u x lite V o d β tax:=by
 by_cases z:(p.r₀*p.r₁).derivative=0
 ·have flat:=split_flat z
  by_cases sm:(p.r u.z).natDegree≤36
  ·exact ⟨U,Finset.Subset.refl U,by omega,0,0,0,0,by decide,fun _=>flat,fun _ _=>Nat.zero_le _,
    .inl ⟨rfl,rfl,rfl,.inl ⟨rfl,sm⟩⟩⟩
  let a:=x.d u.z u.hz.mem
  obtain ⟨V,sub,sz,cl⟩:=p.clean hq U _ a.D.ResY_ne_zero
  have ub:=a.D.natDegree_ResY_le
  rw[a.weight] at ub
  norm_num[wY] at ub
  exact ⟨V,sub,by omega,1,_,0,gain u lite,by decide,fun _=>flat,fun y _=>by unfold gain;cases lite<;>norm_num[Pole48.Count.factor53]<;>omega,
   .inr ⟨rfl,rfl,by omega,rfl,rfl,cl⟩⟩
 obtain ⟨V,sub,sz,cl⟩:=p.clean hq U _ z
 have wd:=derivative_size (p:=p)
 exact ⟨V,sub,by omega,0,0,1,0,by decide,by intro h;contradiction,fun _ _=>Nat.zero_le _,
  .inl ⟨rfl,rfl,rfl,.inr ⟨rfl,fun y h=>full_gap u x (ok y (sub h)) (cl y h)⟩⟩⟩
end

end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitBlockInfNatPartition51

section UnitSplitShape68
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open Family47.LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w) (x:Pin f w g P Az)
section
def gain68 (lite:Bool) (y:K):=5*Pole48.Count68.factor53 lite*(p.r u.z).natDegree -
    4*Pole48.Count68.factor53 lite*(gap u y).natDegree
def gain71 (lite:Bool) (y:K):=(5*Pole48.Count68.factor53 lite+620)*(p.r u.z).natDegree -
    (4*Pole48.Count68.factor53 lite+620)*(gap u y).natDegree
def gainCold71 (lite:Bool) (y:K):=(5*Pole48.Count.factor53 lite+620)*(p.r u.z).natDegree -
    (4*Pole48.Count.factor53 lite+620)*(gap u y).natDegree
theorem composeFor71 {B:K→ K[X]} {y:K} (hy:u.Admit B g y)
  (clean:IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY)
  (dr:(p.r y).derivative=0) (dz:(p.r u.z).derivative=0):
  ∃μ e h:K[X],Nonempty (Pole48.Frame (p.r y) (f.a u.z) μ (evalZContact g.F y)) ∧
  p.r y=gap u y*e∧gap u y∣P y-μ∧IsCoprime (p.r y) h ∧
  ((evalZContact g.F y).coeff 1).eval (P y)=gap u y^4*h:=by
 have s:=bridge u x hy clean dr
 obtain ⟨μ,V,vm⟩:=s.fit_mu
 have af:=fa u hy.mem dr dz
 have ca:=hy.sa
 rw[j.ea _ u.hz.mem] at ca
 have ac:=s.jcop.mul_right ca.of_mul_right_right
 rw[←j.ea _ hy.good.mem,x.a _ hy.good.mem] at ac
 rw[x.a _ hy.good.mem] at af
 have fr:=s.frame vm ac af
 have ct:=u.imagecon x hy.mem
 rw[x.cform p _ u.hz.mem,image u x hy.mem] at ct
 obtain ⟨n,e,cp,re,ne⟩:=split_gap u hy.mem
 rw[image u x hy.mem] at ne
 obtain ⟨hit,h,hc,he⟩:=s.journey vm cp re ne ct
 rw[←(x.d y hy.good.mem).contact]
 rw[(x.d y hy.good.mem).message] at hit he
 refine ⟨μ,e,h,fr,re,hit,hc,?_⟩
 ·rw[←KerD45Data.f1]
  exact he
end
section
theorem route71 (lite:Bool) (hq:q=1∨q=2) (hd:0<(p.r u.z).natDegree) (m:p.r₀.derivative=0)
  (n:p.r₁.derivative=0) {U:Finset K} {B:K→ K[X]} (ok:∀y∈U,u.Admit B g y)
  (clean:∀y∈U,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY) {V:Finset K} (pk:ResiduePacket71 u V):
  ∃G:Pole48.Graph K q (p.r u.z).natDegree,G.S=U ∧
   ∃A:K[X],A≠0∧A.natDegree≤361873 ∧
   G.Passage71 A g.F BinaryIRSProfile.domain P (normalize v.t) (Pole48.Count68.factor53 lite) (fun y=>if y∈V then gain71 u lite y else gain68 u lite y):=by
 refine ⟨path u hq hd m n (show U⊆u.V from fun y h=>(ok y h).mem),rfl,
  f.a u.z,f.an _ u.hz.mem,(f.ad _ u.hz.mem).trans (by decide),?_⟩
 obtain ⟨N,H,nd,hd₁,test⟩:=pk
 refine ⟨N,H,nd,hd₁,?_⟩
 intro y hy
 have d (z:K):(p.r z).derivative=0:=by
  rw[LinearJet.Pencil.r,LinearJet.x,derivative_add,derivative_mul,m,n,derivative_C]
  ring
 obtain ⟨μ,e,h,fr,re,hit,hc,he⟩:=composeFor71 u x (ok y hy) (clean y hy) (d y) (d _)
 refine ⟨μ,gap u y,e,h,fr,?_,?_,re,hit,hc,he,?_⟩
 ·exact subcop (ok y hy).st (normalize_associated v.t).dvd
 ·intro i
  have h:(X-C (BinaryIRSProfile.domain i))∣Ndom:=by
   unfold Ndom
   exact Finset.dvd_prod_of_mem (fun j:I=>X-C (BinaryIRSProfile.domain j)) (Finset.mem_univ i)
  exact (subcop (ok y hy).sn h).symm
 ·have eq:=congrArg Polynomial.natDegree re
  have hn:gap u y*e≠0:=by rw[←re];exact (ok y hy).good.rn
  rw[natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at eq
  by_cases pos:y∈V
  ·obtain ⟨be,eh,dv⟩:=test y pos e re
   rw[x.msg _ (ok y hy).good.mem,(x.d y _).message] at dv
   refine Or.inl ⟨be,eh,dv,?_⟩
   dsimp only
   rw[if_pos pos,gain71,u.same _ (ok y hy).mem]
   clear * - eq
   cases lite<;>norm_num[Pole48.Count68.factor53]<;>omega
  right
  dsimp only
  rw[if_neg pos,gain68,u.same _ (ok y hy).mem]
  clear * - eq
  cases lite<;>norm_num[Pole48.Count68.factor53]<;>omega
end
section
theorem routeCold71 (lite:Bool) (hq:q=1∨q=2) (hd:0<(p.r u.z).natDegree) (m:p.r₀.derivative=0)
  (n:p.r₁.derivative=0) {U:Finset K} {B:K→ K[X]} (ok:∀y∈U,u.Admit B g y)
  (clean:∀y∈U,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY) {V:Finset K} (pk:ResiduePacket71 u V):
  ∃G:Pole48.Graph K q (p.r u.z).natDegree,G.S=U ∧
   ∃A:K[X],A≠0∧A.natDegree≤361873 ∧
   G.Passage71 A g.F BinaryIRSProfile.domain P (normalize v.t) (Pole48.Count.factor53 lite) (fun y=>if y∈V then gainCold71 u lite y else gain u lite y):=by
 refine ⟨path u hq hd m n (show U⊆u.V from fun y h=>(ok y h).mem),rfl,
  f.a u.z,f.an _ u.hz.mem,(f.ad _ u.hz.mem).trans (by decide),?_⟩
 obtain ⟨N,H,nd,hd₁,test⟩:=pk
 refine ⟨N,H,nd,hd₁,?_⟩
 intro y hy
 have d (z:K):(p.r z).derivative=0:=by
  rw[LinearJet.Pencil.r,LinearJet.x,derivative_add,derivative_mul,m,n,derivative_C]
  ring
 obtain ⟨μ,e,h,fr,re,hit,hc,he⟩:=composeFor71 u x (ok y hy) (clean y hy) (d y) (d _)
 refine ⟨μ,gap u y,e,h,fr,?_,?_,re,hit,hc,he,?_⟩
 ·exact subcop (ok y hy).st (normalize_associated v.t).dvd
 ·intro i
  have h:(X-C (BinaryIRSProfile.domain i))∣Ndom:=by
   unfold Ndom
   exact Finset.dvd_prod_of_mem (fun j:I=>X-C (BinaryIRSProfile.domain j)) (Finset.mem_univ i)
  exact (subcop (ok y hy).sn h).symm
 ·have eq:=congrArg Polynomial.natDegree re
  have hn:gap u y*e≠0:=by rw[←re];exact (ok y hy).good.rn
  rw[natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at eq
  by_cases pos:y∈V
  ·obtain ⟨be,eh,dv⟩:=test y pos e re
   rw[x.msg _ (ok y hy).good.mem,(x.d y _).message] at dv
   refine Or.inl ⟨be,eh,dv,?_⟩
   dsimp only
   rw[if_pos pos,gainCold71,u.same _ (ok y hy).mem]
   clear * - eq
   cases lite<;>norm_num[Pole48.Count.factor53]<;>omega
  right
  dsimp only
  rw[if_neg pos,gain,u.same _ (ok y hy).mem]
  clear * - eq
  cases lite<;>norm_num[Pole48.Count.factor53]<;>omega
end
section
theorem compose68 (lite:Bool) {B:K→ K[X]} {y:K} (hy:u.Admit B g y)
  (clean:IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY)
  (dr:(p.r y).derivative=0) (dz:(p.r u.z).derivative=0):
  ∃μ b e h:K[X],Nonempty (Pole48.Frame (p.r y) (f.a u.z) μ (evalZContact g.F y)) ∧
  p.r y=b*e∧b∣P y-μ∧IsCoprime (p.r y) h ∧
  ((evalZContact g.F y).coeff 1).eval (P y)=b^4*h ∧
  gain68 u lite y≤Pole48.Count68.factor53 lite*(p.r u.z).natDegree+4*Pole48.Count68.factor53 lite*e.natDegree:=by
 have s:=bridge u x hy clean dr
 obtain ⟨μ,V,vm⟩:=s.fit_mu
 have af:=fa u hy.mem dr dz
 have ca:=hy.sa
 rw[j.ea _ u.hz.mem] at ca
 have ac:=s.jcop.mul_right ca.of_mul_right_right
 rw[←j.ea _ hy.good.mem,x.a _ hy.good.mem] at ac
 rw[x.a _ hy.good.mem] at af
 have fr:=s.frame vm ac af
 have ct:=u.imagecon x hy.mem
 rw[x.cform p _ u.hz.mem,image u x hy.mem] at ct
 obtain ⟨n,e,cp,re,ne⟩:=split_gap u hy.mem
 rw[image u x hy.mem] at ne
 obtain ⟨hit,h,hc,he⟩:=s.journey vm cp re ne ct
 rw[←(x.d y hy.good.mem).contact]
 rw[(x.d y hy.good.mem).message] at hit he
 refine ⟨μ,gap u y,e,h,fr,re,hit,hc,?_,?_⟩
 ·rw[←KerD45Data.f1]
  exact he
 ·have eq:=congrArg Polynomial.natDegree re
  have hn:gap u y*e≠0:=by rw[←re];exact hy.good.rn
  rw[natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at eq
  rw[gain68,u.same _ hy.mem]
  cases lite<;>norm_num[Pole48.Count68.factor53]<;>omega
end
section
include x in
theorem route68 (lite:Bool) (hq:q=1∨q=2) (hd:0<(p.r u.z).natDegree) (m:p.r₀.derivative=0)
  (n:p.r₁.derivative=0) {U:Finset K} {B:K→ K[X]} (ok:∀y∈U,u.Admit B g y)
  (clean:∀y∈U,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY):
  ∃G:Pole48.Graph K q (p.r u.z).natDegree,G.S=U ∧
   ∃A:K[X],A≠0∧A.natDegree≤361873 ∧
   G.Passage A g.F BinaryIRSProfile.domain P (normalize v.t) (Pole48.Count68.factor53 lite) (gain68 u lite):=by
 refine ⟨path u hq hd m n (show U⊆u.V from fun y h=>(ok y h).mem),rfl,
  f.a u.z,f.an _ u.hz.mem,(f.ad _ u.hz.mem).trans (by decide),?_⟩
 intro y hy
 have d (z:K):(p.r z).derivative=0:=by
  rw[LinearJet.Pencil.r,LinearJet.x,derivative_add,derivative_mul,m,n,derivative_C]
  ring
 obtain ⟨μ,b,e,h,fr,re,hit,hc,he,gn⟩:=compose68 u x lite (ok y hy) (clean y hy) (d y) (d _)
 refine ⟨μ,b,e,h,fr,?_,?_,re,hit,hc,he,gn⟩
 ·exact subcop (ok y hy).st (normalize_associated v.t).dvd
 ·intro i
  have h:(X-C (BinaryIRSProfile.domain i))∣Ndom:=by
   unfold Ndom
   exact Finset.dvd_prod_of_mem (fun j:I=>X-C (BinaryIRSProfile.domain j)) (Finset.mem_univ i)
  exact (subcop (ok y hy).sn h).symm
end
end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open AlphaTerminalLog6430
open B6407H16Total (nativeExceptional)
open B6407GateOrdinary
open B6407MixedTotal (regular three)
open B6407HybridP64 (linePow)
section
open B6430StrongFourthGates.Motion68 (Toll effective workload gate2Weight A48)
open Family47.LinearJet.Pencil.Reduced
open Family47.LinearJet.Pencil.Reduced.Equiv
open B6407Prefix.Sphere47 (Tloss47)
open Tangent47 (fit_unit)
section
set_option maxHeartbeats 2000000
theorem payment68 (u:v.Equiv w) (x:Pin f w g P Az)
  (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5604747)
  {U₀:K[X]} {ix:ℕ} {eligible:ℕ→ℕ→Prop} {lite:Bool} {packet:ℕ→Prop} (led:Ledger68 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀ eligible lite packet)
  (safe:Bound68 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree ix lite)
  {W:Finset K} (sub:W⊆S) (sz:100000000000≤ W.card)
  (gap52:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<79501)
  (p0:B6430StrongFourthGates.Motion68.Data g (sites g (normalize v.t)) W P (normalize v.t))
  (ed:p0.E.natDegree=(sites g (normalize v.t)).card)
  (dd:p0.D.natDegree+p0.E.natDegree≤(normalize v.t).natDegree)
  (o d B:ℕ) (tax:K→ℕ)
  {β:ℕ} (bl:β≤1) (tight:β=0→ p0.tight=true)
  (ready:Pole48.Infinity51.Ready g.F W (g.WF-1048574) ix β)
  (pass:Pulse68 (x.d u.z u.hz.mem).D v.t B o (Pole48.Count68.charged53 lite d) ix β)
  (cost:B≤5580*(x.d u.z u.hz.mem).D.n0+8830*(p.r u.z).natDegree)
  (tl:8800*v.t.natDegree+B≤57000000 ∨
   2200*((x.d u.z u.hz.mem).D.W_F-5242874+4*(x.d u.z u.hz.mem).D.n0+2*(x.d u.z u.hz.mem).D.n1)+
   8800*v.t.natDegree+B≤2200*(237120+2*(x.d u.z u.hz.mem).D.n3)+231900000)
  (low:∀ z∈W,B≤5580*mass g Az z+tax z)
  (mode:(o=0∧d=0∧tax=0)∨(o=1∧36≤ d∧d≤8690 ∧
    ∃a:Pole48.Graph K q d,a.S=W∧∃A:K[X],A≠0∧A.natDegree≤361873 ∧
     a.Passage A g.F BinaryIRSProfile.domain P (normalize v.t) (Pole48.Count68.factor53 lite) tax)):
  FamilyPayment u₀ u₁ q W P Az (4282000000000000000*q):=by
 let a:=x.d u.z u.hz.mem
 have cap:∀ i,g.k i≤3:=by rw[←a.orders];exact x.kcap _ _
 obtain ⟨n0,n1,_,n3⟩:=same_counts a cap
 have ex:=nascent (P:=P) (Az:=Az) a
 have js:=joint_positions (P:=P) (Az:=Az) a v.t
 have small:=safe.marked B o _ β pass cost
 have high:B≤120000000:=by have:=led.room;omega
 have blend:=safe.blend
 have mid:=safe.mid
 have tr:=led.small
 have eff:=safe.eff
 unfold Pulse68 at pass
 rw[n0,n1,n3,a.weight,js] at pass
 rw[n0,n1,n3,a.weight] at tl
 rw[n0,n1,n3,ex,a.weight,js] at eff
 rw[n0,n1,n3,ex,a.weight,js] at blend
 rw[n0,n1,n3,ex,a.weight,js] at mid
 rw[n0,n1,n3,ex] at small
 rw[n0] at cost
 let pick (y:K) (hy:y∈W):NativeAt g y (P y) (Az y):=x.d y (sub hy)
 refine B6430StrongFourthGates.Motion68.pay51 g hq win.lower wh (by have:=win.height;omega) (quartic_lower _ _ g.quartic) cap
  _ W P _ p0 (fun i h=>(Finset.mem_filter.mp h).2.1) ed dd 0 B o d ix β lite bl
  (B6430StrongFourthGates.Motion68.charge50 g _ _ _ _ p0 ed dd bl tight) ⟨by rw[natDegree_normalize];exact small,high⟩ ready ?_ Az
  ?_ ?_ ?_ ?_ ?_ tax ?_ ?_ sz ?_ ?_ ?_ ?_ ?_ mode
 ·rw[natDegree_normalize]
  exact pass
 ·intro y hy
  rw[← (pick y hy).message]
  exact (pick y hy).D.hPdeg
 ·intro y hy
  have h:=(pick y hy).D.hFvan
  rw[←KerD45Data.F,(pick y hy).contact,(pick y hy).message] at h
  exact h
 ·intro y hy
  rw[←(pick y hy).fitSet]
  exact (show A48≤ B6407HybridP64.A by decide).trans (pick y hy).D.hAz_card
 ·intro y hy i
  have h:=(pick y hy).fullFits i
  rw[(pick y hy).fitSet,(pick y hy).message,(pick y hy).received] at h
  exact h
 ·intro y hy i hi
  rw[←(pick y hy).fitSet]
  exact (pick y hy).forcedFits i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2)
 ·simpa only [mul_zero,zero_add,mass] using low
 ·exact fun y hy i hk hit=>fit_unit (pick y hy) i hk hit
 ·intro y hy
  rw[natDegree_normalize]
  rcases tl with tl|tl
  ·have:=gap52 y hy
   omega
  exact B6430StrongFourthGates.Motion68.toll g win.lower cap _ _ (by unfold Toll;omega) _ (by
   rw[←(pick y hy).fitSet]
   exact (show A48≤ B6407HybridP64.A by decide).trans (pick y hy).D.hAz_card)
   (fun i hi=>by
    rw[←(pick y hy).fitSet]
    exact (pick y hy).forcedFits i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2))
 ·rw[natDegree_normalize]
  omega
 all_goals
  have eq:=B6430StrongFourthGates.Motion68.part g cap
  rw[show B6430StrongFourthGates.Motion68.exceptional g=B6430StrongFourthGates.Motion48.exceptional g from rfl] at eq
  have te:(three g).card=count g.k 3:=rfl
  unfold effective workload gate2Weight A48
  rw[natDegree_normalize,te]
  omega
theorem paymentHot71 (u:v.Equiv w) (x:Pin f w g P Az)
  (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5604747)
  {U₀:K[X]} {ix:ℕ} {eligible:ℕ→ℕ→Prop} {lite:Bool} {packet:ℕ→Prop} (led:Ledger68 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀ eligible lite packet)
  (safe:Bound68 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree ix lite)
  {W:Finset K} (sub:W⊆S) (sz:7000000000≤ W.card)
  (gap52:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<79501)
  (p0:B6430StrongFourthGates.Motion68.Data g (sites g (normalize v.t)) W P (normalize v.t))
  (ed:p0.E.natDegree=(sites g (normalize v.t)).card)
  (dd:p0.D.natDegree+p0.E.natDegree≤(normalize v.t).natDegree)
  (o d B:ℕ) (tax:K→ℕ)
  {β:ℕ} (bl:β≤1) (tight:β=0→ p0.tight=true)
  (ready:Pole48.Infinity51.Ready g.F W (g.WF-1048574) ix β)
  (pass:Pulse68 (x.d u.z u.hz.mem).D v.t B o (Pole48.Count68.charged53 lite d) ix β)
  (cost:B≤5580*(x.d u.z u.hz.mem).D.n0+8830*(p.r u.z).natDegree)
  (tl:8800*v.t.natDegree+B≤57000000 ∨
   2200*((x.d u.z u.hz.mem).D.W_F-5242874+4*(x.d u.z u.hz.mem).D.n0+2*(x.d u.z u.hz.mem).D.n1)+
   8800*v.t.natDegree+B≤2200*(237120+2*(x.d u.z u.hz.mem).D.n3)+231900000)
  (low:∀ z∈W,B≤5580*mass g Az z+tax z)
  (mode:(o=0∧d=0∧tax=0)∨(o=4∧36≤ d∧d≤8690 ∧
    ∃a:Pole48.Graph K q d,a.S=W∧∃A:K[X],A≠0∧A.natDegree≤361873 ∧
     a.Passage71 A g.F BinaryIRSProfile.domain P (normalize v.t) (Pole48.Count68.factor53 lite) tax)):
  FamilyPayment u₀ u₁ q W P Az (4282000000000000000*q):=by
 let a:=x.d u.z u.hz.mem
 have cap:∀ i,g.k i≤3:=by rw[←a.orders];exact x.kcap _ _
 obtain ⟨n0,n1,_,n3⟩:=same_counts a cap
 have ex:=nascent (P:=P) (Az:=Az) a
 have js:=joint_positions (P:=P) (Az:=Az) a v.t
 have small:=safe.marked B o _ β pass cost
 have high:B≤120000000:=by have:=led.room;omega
 have blend:=safe.blend
 have mid:=safe.mid
 have tr:=led.small
 have eff:=safe.eff
 unfold Pulse68 at pass
 rw[n0,n1,n3,a.weight,js] at pass
 rw[n0,n1,n3,a.weight] at tl
 rw[n0,n1,n3,ex,a.weight,js] at eff
 rw[n0,n1,n3,ex,a.weight,js] at blend
 rw[n0,n1,n3,ex,a.weight,js] at mid
 rw[n0,n1,n3,ex] at small
 rw[n0] at cost
 let pick (y:K) (hy:y∈W):NativeAt g y (P y) (Az y):=x.d y (sub hy)
 refine B6430StrongFourthGates.Motion68.pay71 g hq win.lower wh (by have:=win.height;omega) (quartic_lower _ _ g.quartic) cap
  _ W P _ p0 (fun i h=>(Finset.mem_filter.mp h).2.1) ed dd 0 B o d ix β lite bl
  (B6430StrongFourthGates.Motion68.charge50 g _ _ _ _ p0 ed dd bl tight) ⟨by rw[natDegree_normalize];exact small,high⟩ ready ?_ Az
  ?_ ?_ ?_ ?_ ?_ tax ?_ ?_ sz ?_ ?_ ?_ ?_ ?_ mode
 ·rw[natDegree_normalize]
  exact pass
 ·intro y hy
  rw[← (pick y hy).message]
  exact (pick y hy).D.hPdeg
 ·intro y hy
  have h:=(pick y hy).D.hFvan
  rw[←KerD45Data.F,(pick y hy).contact,(pick y hy).message] at h
  exact h
 ·intro y hy
  rw[←(pick y hy).fitSet]
  exact (show A48≤ B6407HybridP64.A by decide).trans (pick y hy).D.hAz_card
 ·intro y hy i
  have h:=(pick y hy).fullFits i
  rw[(pick y hy).fitSet,(pick y hy).message,(pick y hy).received] at h
  exact h
 ·intro y hy i hi
  rw[←(pick y hy).fitSet]
  exact (pick y hy).forcedFits i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2)
 ·simpa only [mul_zero,zero_add,mass] using low
 ·exact fun y hy i hk hit=>fit_unit (pick y hy) i hk hit
 ·intro y hy
  rw[natDegree_normalize]
  rcases tl with tl|tl
  ·have:=gap52 y hy
   omega
  exact B6430StrongFourthGates.Motion68.toll g win.lower cap _ _ (by unfold Toll;omega) _ (by
   rw[←(pick y hy).fitSet]
   exact (show A48≤ B6407HybridP64.A by decide).trans (pick y hy).D.hAz_card)
   (fun i hi=>by
    rw[←(pick y hy).fitSet]
    exact (pick y hy).forcedFits i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2))
 ·rw[natDegree_normalize]
  omega
 all_goals
  have eq:=B6430StrongFourthGates.Motion68.part g cap
  rw[show B6430StrongFourthGates.Motion68.exceptional g=B6430StrongFourthGates.Motion48.exceptional g from rfl] at eq
  have te:(three g).card=count g.k 3:=rfl
  unfold effective workload gate2Weight A48
  rw[natDegree_normalize,te]
  omega
end
end
end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end EarlierProof

section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open AlphaTerminalLog6430
open B6407H16Total (nativeExceptional)
open B6407GateOrdinary
open B6407MixedTotal (regular three)
open B6407HybridP64 (linePow)
open B6430StrongFourthGates.Motion68 (Toll effective workload gate2Weight A48)
open Family47.LinearJet.Pencil.Reduced
open Family47.LinearJet.Pencil.Reduced.Equiv
open B6407Prefix.Sphere47 (Tloss47)
open Tangent47 (fit_unit)
section
variable (u:v.Equiv w) (x:Pin f w g P Az)
def Plan68 (u:v.Equiv w) (x:Pin f w g P Az) (lite:Bool) (V:Finset K) (o d β:ℕ) (tax:K→ℕ):Prop:=
 β≤1∧(β=0→p.r₀.derivative=0∧p.r₁.derivative=0) ∧
 (∀y∈V,tax y≤8210*(p.r u.z).natDegree) ∧
 ((o=0∧d=0∧tax=0∧((β=0∧(p.r u.z).natDegree≤36) ∨
  β=1∧∀y∈V,(gap u y).natDegree=(p.r u.z).natDegree)) ∨
  (o=1∧d=(p.r u.z).natDegree∧36≤ d∧tax=gain68 u lite∧β=0 ∧
  ∀y∈V,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY))
theorem prepare68 (lite:Bool) (hq:q=1∨q=2) (wh:g.WF≤5604747) {U:Finset K} {B:K→ K[X]}
  (ok:∀y∈U,u.Admit B g y):
  ∃V⊆U,U.card≤ V.card+30000000∧∃o d β:ℕ,∃tax:K→ℕ,Plan68 u x lite V o d β tax:=by
 by_cases z:(p.r₀*p.r₁).derivative=0
 ·have flat:=split_flat z
  by_cases sm:(p.r u.z).natDegree≤36
  ·exact ⟨U,Finset.Subset.refl U,by omega,0,0,0,0,by decide,fun _=>flat,fun _ _=>Nat.zero_le _,
    .inl ⟨rfl,rfl,rfl,.inl ⟨rfl,sm⟩⟩⟩
  let a:=x.d u.z u.hz.mem
  obtain ⟨V,sub,sz,cl⟩:=p.clean hq U _ a.D.ResY_ne_zero
  have ub:=a.D.natDegree_ResY_le
  rw[a.weight] at ub
  norm_num[wY] at ub
  exact ⟨V,sub,by omega,1,_,0,gain68 u lite,by decide,fun _=>flat,fun y _=>by unfold gain68;cases lite<;>norm_num[Pole48.Count68.factor53]<;>omega,
   .inr ⟨rfl,rfl,by omega,rfl,rfl,cl⟩⟩
 obtain ⟨V,sub,sz,cl⟩:=p.clean hq U _ z
 have wd:=derivative_size (p:=p)
 exact ⟨V,sub,by omega,0,0,1,0,by decide,by intro h;contradiction,fun _ _=>Nat.zero_le _,
  .inl ⟨rfl,rfl,rfl,.inr ⟨rfl,fun y h=>full_gap u x (ok y (sub h)) (cl y h)⟩⟩⟩
end
def Pool71 (u:v.Equiv w) (W:Finset K) (c:ℕ):Prop:=
 (p.r₀*p.r₁).derivative=0 →
 ∀T₇₁⊆W,90000010000<(T₇₁.image u.tag47).card →
  (∀y∈T₇₁,c≤(gap u y).natDegree) →
  ∃V⊆T₇₁,T₇₁.card≤V.card+40000000∧ResiduePacket71 u V

section
set_option maxHeartbeats 2000000
variable (u:v.Equiv w) (x:Pin f w g P Az)
variable {U₀:K[X]} {ix:ℕ} {B:K→ K[X]} {U V:Finset K}
variable {W₇₁:Finset K} {eligible:ℕ→ℕ→Prop} {lite:Bool} (led:Ledger52 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀ eligible lite (Pool71 u W₇₁))
include led in
theorem escape51 (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5604747)
  (ceil:∀y∈U,eligible (mass g Az y) (gap u y).natDegree)
  (gap52:∀z∈U,B6401FactorBound.G_val g.WF g.k (Az z)<79501)
  (ok:∀y∈U,u.Admit B g y)
  (sz:100000000000≤ U.card)
  (p0:B6430StrongFourthGates.Motion48.Data g (sites g (normalize v.t)) U P (normalize v.t))
  (ed:p0.E.natDegree=(sites g (normalize v.t)).card)
  (dd:p0.D.natDegree+p0.E.natDegree≤(normalize v.t).natDegree)
  (tight:p.r₀.derivative=0→ p.r₁.derivative=0→ p0.tight=true)
  (pa:Span47.Param47 S 84 f.a) (idx:ix=Roof47.excess v u.z)
  {o d β:ℕ} {tax:K→ℕ} (plan:Plan51 u x lite V o d β tax) (us:U⊆V)
  (passed:∀y∈U,Pulse51 (x.d u.z u.hz.mem).D v.t (6262*mass g Az y+tax y) o (Pole48.Count.charged53 lite d) ix β)
  (no:∀y∈U,¬BillPay70 507 u x U₀ ix y):
  FamilyPayment u₀ u₁ q U P Az (4282000000000000000*q):=by
 obtain ⟨y,hy,min⟩:=Finset.exists_min_image U (fun y=>6262*mass g Az y+tax y)
  (Finset.card_pos.mp (by omega))
 obtain ⟨bl,flat,price,plan⟩:=plan
 have a:=price y (us hy)
 have lm:mass g Az y≤(x.d u.z u.hz.mem).D.n0:=by
  obtain ⟨e,_⟩:=same_counts (x.d u.z u.hz.mem) (by rw[←(x.d u.z u.hz.mem).orders];exact x.kcap _ _)
  rw[e]
  exact mass_low Az
 have pass:=passed y hy
 have ck:o≤1∧d≤(p.r u.z).natDegree∧tax y≤10240*d:=by
  rcases plan with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,ge,rfl,_⟩
  ·simp
  ·exact ⟨le_rfl,le_rfl,a⟩
 have bd:6262*mass g Az y+tax y≤6262*(x.d u.z u.hz.mem).D.n0+10240*d:=by omega
 have safe:=led.active _ _ lm (no y hy)
 obtain ⟨C,cB,pass',tl⟩:=safe.reduce pass (by have:=ck.1;omega) ck.2.1
 have ready:Pole48.Infinity51.Ready g.F U (g.WF-1048574) ix β:=by
  rw[idx]
  exact Roof47.ready51 u x hq pa U (fun z hz=>⟨(ok z hz).mem,(ok z hz).safe⟩) β flat
 refine payment51 u x hq win wh led safe (fun z hz=>(ok z hz).good.mem) sz gap52 p0 ed dd o d C
  tax bl (fun z=>tight (flat z).1 (flat z).2) ready pass' (by omega) tl
  (fun z hz=>cB.trans (min z hz)) ?_
 rcases plan with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,ge,rfl,rfl,cl⟩
 ·exact .inl ⟨rfl,rfl,rfl⟩
 exact .inr ⟨rfl,ge,by have:=led.small;omega,route u x lite hq (by omega)
  (flat rfl).1 (flat rfl).2 ok (fun z hz=>cl z (us hz))⟩
include led in
theorem payCold71 (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5604747)
  (ceil:∀y∈U,eligible (mass g Az y) (gap u y).natDegree)
  (gap52:∀z∈U,B6401FactorBound.G_val g.WF g.k (Az z)<79501)
  (ok:∀y∈U,u.Admit B g y)
  (sz:100000000000≤ U.card)
  (p0:B6430StrongFourthGates.Motion48.Data g (sites g (normalize v.t)) U P (normalize v.t))
  (ed:p0.E.natDegree=(sites g (normalize v.t)).card)
  (dd:p0.D.natDegree+p0.E.natDegree≤(normalize v.t).natDegree)
  (tight:p.r₀.derivative=0→ p.r₁.derivative=0→ p0.tight=true)
  (pa:Span47.Param47 S 84 f.a) (idx:ix=Roof47.excess v u.z)
  (ge:36≤(p.r u.z).natDegree)
  (flat:p.r₀.derivative=0∧p.r₁.derivative=0)
  (cl:∀y∈U,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY)
  {T:Finset K} (pk:ResiduePacket71 u T)
  (passed:∀y∈U,Pulse51 (x.d u.z u.hz.mem).D v.t
    (6262*mass g Az y+(if y∈T then gainCold71 u lite y else gain u lite y)) 4
    (Pole48.Count.charged53 lite (p.r u.z).natDegree) ix 0)
  (no:∀y∈U,¬BillPay70 507 u x U₀ ix y):
  FamilyPayment u₀ u₁ q U P Az (4282000000000000000*q):=by
 let tax:K→ℕ:=fun y=>if y∈T then gainCold71 u lite y else gain u lite y
 obtain ⟨y,hy,min⟩:=Finset.exists_min_image U (fun y=>6262*mass g Az y+tax y)
  (Finset.card_pos.mp (by omega))
 have a:tax y≤10860*(p.r u.z).natDegree:=by
  unfold tax gainCold71 gain
  split<;>cases lite<;>norm_num[Pole48.Count.factor53]<;>omega
 have lm:mass g Az y≤(x.d u.z u.hz.mem).D.n0:=by
  obtain ⟨e,_⟩:=same_counts (x.d u.z u.hz.mem) (by rw[←(x.d u.z u.hz.mem).orders];exact x.kcap _ _)
  rw[e]
  exact mass_low Az
 have safe:=led.active _ _ lm (no y hy)
 have pass:Pulse51 (x.d u.z u.hz.mem).D v.t (6262*mass g Az y+tax y) 4 (Pole48.Count.charged53 lite (p.r u.z).natDegree) ix 0:=passed y hy
 obtain ⟨C,cB,pass',tl⟩:=safe.reduce pass le_rfl le_rfl
 have ready:Pole48.Infinity51.Ready g.F U (g.WF-1048574) ix 0:=by
  rw[idx]
  exact Roof47.ready51 u x hq pa U (fun z hz=>⟨(ok z hz).mem,(ok z hz).safe⟩) 0 (fun _=>flat)
 refine paymentCold71 u x hq win wh led safe (fun z hz=>(ok z hz).good.mem) (by omega) gap52 p0 ed dd 4 _ C
  tax (by decide) (fun _=>tight flat.1 flat.2) ready pass' (by omega) tl
  (fun z hz=>cB.trans (min z hz)) ?_
 exact .inr ⟨rfl,ge,by have:=led.small;omega,routeCold71 u x lite hq (by omega)
  flat.1 flat.2 ok cl pk⟩

end
section
set_option maxHeartbeats 2000000
variable (u:v.Equiv w) (x:Pin f w g P Az)
variable {U₀:K[X]} {ix:ℕ} {B:K→ K[X]} {U V:Finset K}
variable {W₇₁:Finset K} {eligible:ℕ→ℕ→Prop} {lite:Bool} (led:Ledger52 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀ eligible lite (Pool71 u W₇₁))
include led in
theorem slice51 (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5604747)
  (ceil:∀y∈U,eligible (mass g Az y) (gap u y).natDegree)
  (gap52:∀z∈U,B6401FactorBound.G_val g.WF g.k (Az z)<79501)
  (ok:∀y∈U,u.Admit B g y)
  (pa:Span47.Param47 S 84 f.a) (idx:ix=Roof47.excess v u.z) (incl:U⊆W₇₁)
  : ∃E⊆U,∃V⊆U\E,U.card≤ V.card+E.card+200000000000 ∧
    FamilyPayment u₀ u₁ q E P Az (4282000000000000000*q)∧∀y∈V,BillPay70 507 u x U₀ ix y:=by
 by_cases large:110000000000≤ U.card
 case neg=>
  exact ⟨U,Finset.Subset.refl U,∅,Finset.empty_subset _,by simp,
   small_payment47 (by rcases hq with rfl|rfl<;>omega),by simp⟩
 obtain ⟨V,sv,av,o,d,β,tax,plan⟩:=prepare51 u x lite hq wh ok
 have td:v.t.natDegree≤5120:=by have:=led.small;omega
 obtain ⟨ys,sy,ay,good⟩:=batch u x hq win (V:=V) (fun y hy=>(ok _ (sv hy)).mem)
  (fun y hy=>(ok _ (sv hy)).st) td (by omega)
 let H:=ys.filter (BillPay70 507 u x U₀ ix)
 let E:=ys\H
 have es:E⊆ys:=Finset.sdiff_subset
 have hs:H⊆ys:=Finset.filter_subset _ _
 have sub:ys⊆U:=sy.trans sv
 have finish:∀R⊆E,E.card≤R.card+90000010000 →
   FamilyPayment u₀ u₁ q R P Az (4282000000000000000*q) →
   ∃R⊆U,∃T⊆U\R,U.card≤ T.card+R.card+200000000000 ∧
    FamilyPayment u₀ u₁ q R P Az (4282000000000000000*q)∧∀y∈T,BillPay70 507 u x U₀ ix y:=by
  intro R re sz pay
  refine ⟨R,re.trans (es.trans sub),H,?_,?_,pay,fun y hy=>(Finset.mem_filter.mp hy).2⟩
  ·intro y hy
   exact Finset.mem_sdiff.mpr ⟨sub (hs hy),fun m=>(Finset.mem_sdiff.mp (re m)).2 hy⟩
  have c:E.card+H.card=ys.card:=Finset.card_sdiff_add_card_eq_card hs
  omega
 have eu:E⊆U:=es.trans sub
 have ev:E⊆V:=es.trans sy
 have no:∀y∈E,¬BillPay70 507 u x U₀ ix y:=by
  intro y h b
  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨es h,b⟩)
 by_cases big:100000000000≤ E.card
 case neg=>exact finish E (Finset.Subset.refl _) (by omega) (small_payment47 (by rcases hq with rfl|rfl<;>omega))
 by_cases allPass:∀y∈E,Pulse51 (x.d u.z u.hz.mem).D v.t (6262*mass g Az y+tax y) o (Pole48.Count.charged53 lite d) ix β
 ·obtain ⟨p0,ed,dd,tight⟩:=good E es (by omega)
  apply finish E (Finset.Subset.refl _) (by omega)
  exact escape51 u x led hq win wh (fun y h=>ceil y (eu h))
   (fun y h=>gap52 y (eu h)) (fun y h=>ok _ (eu h)) big p0 ed dd tight pa idx plan ev allPass no
 push Not at allPass
 obtain ⟨y,hy,ng⟩:=allPass
 have lm:∀a:K,mass g Az a≤(x.d u.z u.hz.mem).D.n0:=by
  intro a
  obtain ⟨e,_⟩:=same_counts (x.d u.z u.hz.mem) (by rw[←(x.d u.z u.hz.mem).orders];exact x.kcap _ _)
  rw[e]
  exact mass_low Az
 have alt:AlternativeCold71 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree ix (p.r u.z) U₀ lite (Pool71 u W₇₁) (mass g Az y) (gap u y).natDegree:=by
  refine Or.resolve_left (led.offer _ _ (lm y) (ceil y (eu hy)) ?_) (no y hy)
  rcases plan.2.2.2 with ⟨rfl,rfl,rfl,det⟩|⟨rfl,rfl,ge,rfl,rfl,_⟩
  ·rcases det with ⟨rfl,sm⟩|⟨rfl,fg⟩
   ·exact .inl ⟨by cases lite<;>simpa [Pole48.Count.charged53] using ng,sm⟩
   ·exact .inr (.inl ⟨by cases lite<;>simpa [Pole48.Count.charged53] using ng,fg y (ev hy)⟩)
  exact .inr (.inr ⟨ge,ng⟩)
 obtain ⟨_,flat,_,plan'⟩:=plan
 rcases plan' with ⟨_,_,_,det⟩|⟨_,_,ge,_,rfl,cl⟩
 ·rcases det with ⟨_,sm⟩|⟨_,fg⟩
  ·exact (not_lt_of_ge sm alt.1).elim
  exact (ne_of_lt alt.2.1 (fg y (ev hy))).elim
 have fb:=flat rfl
 let need (a:K):=¬Pulse51 (x.d u.z u.hz.mem).D v.t
   (6262*mass g Az a+gain u lite a) 4 (Pole48.Count.charged53 lite (p.r u.z).natDegree) ix 0
 let F₇₁:=E.filter need
 have fe:F₇₁⊆E:=Finset.filter_subset _ _
 have more:∀a∈F₇₁,Pool71 u W₇₁ (gap u a).natDegree ∧
   (gap u a).natDegree<(p.r u.z).natDegree ∧
   Pulse51 (x.d u.z u.hz.mem).D v.t (6262*mass g Az a+gainCold71 u lite a) 4
    (Pole48.Count.charged53 lite (p.r u.z).natDegree) ix 0:=by
  intro a ha
  have ca:=(ok a (eu (fe ha))).mem
  have bound:(gap u a).natDegree≤(p.r u.z).natDegree:=by
   rw[u.same a ca]
   exact natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _) (u.good _ ca).rn
  obtain ⟨pk,ex⟩:=alt.2.2.2 _ _ (lm a) bound (no a (fe ha)) (Finset.mem_filter.mp ha).2
  refine ⟨pk,?_⟩
  by_cases old:Pulse51 (x.d u.z u.hz.mem).D v.t (6262*mass g Az a+gain u lite a) 1
   (Pole48.Count.charged53 lite (p.r u.z).natDegree) ix 0
  ·have diff:=ex old
   refine ⟨by omega,?_⟩
   clear * - old diff
   unfold Pulse51 B6430StrongFourthGates.Motion48.Pressure51 at old ⊢
   unfold gainCold71
   unfold gain at old
   cases lite<;>simp only[Pole48.Count.factor53, if_true, Bool.false_eq_true, if_false] at old ⊢<;>omega
  have extra:=(led.offer _ _ (lm a) (ceil a (eu (fe ha))) (.inr (.inr ⟨alt.1.le,old⟩))).resolve_left (no a (fe ha))
  exact ⟨extra.2.1,extra.2.2.1⟩
 have packet:∃T⊆F₇₁,F₇₁.card≤T.card+90000010000∧ResiduePacket71 u T:=by
  by_cases size:90000010000<F₇₁.card
  ·obtain ⟨z,hz,mn⟩:=Finset.exists_min_image F₇₁ (fun a=>(gap u a).natDegree) (Finset.card_pos.mp (by omega))
   have inj:=tagInj71 u hq (W:=F₇₁) (fun a ha=>(ok _ (eu (fe ha))).mem) (fun a ha=>(more a ha).2.1)
   have dv:(p.r₀*p.r₁).derivative=0:=by rw[derivative_mul,fb.1,fb.2,zero_mul,mul_zero,add_zero]
   obtain ⟨T,tf,st,pk⟩:=(more z hz).1 dv F₇₁ (fe.trans (eu.trans incl))
    (by rw[Finset.card_image_of_injOn inj];exact size) mn
   exact ⟨T,tf,by omega,pk⟩
  exact ⟨∅,Finset.empty_subset _,by simp;omega,0,0,by simp,by simp,by simp⟩
 obtain ⟨T,tf,st,pk⟩:=packet
 let R:=E\(F₇₁\T)
 have re:R⊆E:=Finset.sdiff_subset
 refine finish R re ?_ ?_
 ·have c:=Finset.card_sdiff_add_card_eq_card tf
  have c':R.card+(F₇₁\T).card=E.card:=Finset.card_sdiff_add_card_eq_card (Finset.sdiff_subset.trans fe)
  omega
 by_cases sz:100000000000≤R.card
 case neg=>exact small_payment47 (by rcases hq with rfl|rfl<;>omega)
 obtain ⟨p0,ed,dd,tight⟩:=good R (re.trans es) (by omega)
 refine payCold71 u x led hq win wh (fun a ha=>ceil a (eu (re ha))) (fun a ha=>gap52 a (eu (re ha)))
  (fun a ha=>ok _ (eu (re ha))) sz p0 ed dd tight pa idx alt.1.le fb (fun a ha=>cl a (ev (re ha))) pk ?_ (fun a ha=>no a (re ha))
 intro a ha
 split
 ·next ht=>exact (more a (tf ht)).2.2
 next ht=>
  by_contra pos
  exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨re ha,pos⟩,ht⟩)
end

section
set_option maxHeartbeats 2000000
variable (u:v.Equiv w) (x:Pin f w g P Az)
variable {U₀:K[X]} {ix:ℕ} {B:K→ K[X]} {U V:Finset K}
variable {W₇₁:Finset K} {eligible:ℕ→ℕ→Prop} {lite:Bool} (led:Ledger68 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀ eligible lite (Pool71 u W₇₁))
include led in
theorem escape68 (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5604747)
  (ceil:∀y∈U,eligible (mass g Az y) (gap u y).natDegree)
  (gap52:∀z∈U,B6401FactorBound.G_val g.WF g.k (Az z)<79501)
  (ok:∀y∈U,u.Admit B g y)
  (sz:100000000000≤ U.card)
  (p0:B6430StrongFourthGates.Motion68.Data g (sites g (normalize v.t)) U P (normalize v.t))
  (ed:p0.E.natDegree=(sites g (normalize v.t)).card)
  (dd:p0.D.natDegree+p0.E.natDegree≤(normalize v.t).natDegree)
  (tight:p.r₀.derivative=0→ p.r₁.derivative=0→ p0.tight=true)
  (pa:Span47.Param47 S 84 f.a) (idx:ix=Roof47.excess v u.z)
  {o d β:ℕ} {tax:K→ℕ} (plan:Plan68 u x lite V o d β tax) (us:U⊆V)
  (passed:∀y∈U,Pulse68 (x.d u.z u.hz.mem).D v.t (5580*mass g Az y+tax y) o (Pole48.Count68.charged53 lite d) ix β)
  (no:∀y∈U,¬BillPay70 507 u x U₀ ix y):
  FamilyPayment u₀ u₁ q U P Az (4282000000000000000*q):=by
 obtain ⟨y,hy,min⟩:=Finset.exists_min_image U (fun y=>5580*mass g Az y+tax y)
  (Finset.card_pos.mp (by omega))
 obtain ⟨bl,flat,price,plan⟩:=plan
 have a:=price y (us hy)
 have lm:mass g Az y≤(x.d u.z u.hz.mem).D.n0:=by
  obtain ⟨e,_⟩:=same_counts (x.d u.z u.hz.mem) (by rw[←(x.d u.z u.hz.mem).orders];exact x.kcap _ _)
  rw[e]
  exact mass_low Az
 have pass:=passed y hy
 have ck:o≤1∧d≤(p.r u.z).natDegree∧tax y≤8210*d:=by
  rcases plan with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,ge,rfl,_⟩
  ·simp
  ·exact ⟨le_rfl,le_rfl,a⟩
 have bd:5580*mass g Az y+tax y≤5580*(x.d u.z u.hz.mem).D.n0+8210*d:=by omega
 have safe:=led.active _ _ lm (no y hy)
 obtain ⟨C,cB,pass',tl⟩:=safe.reduce pass (by have:=ck.1;omega) ck.2.1
 have ready:Pole48.Infinity51.Ready g.F U (g.WF-1048574) ix β:=by
  rw[idx]
  exact Roof47.ready51 u x hq pa U (fun z hz=>⟨(ok z hz).mem,(ok z hz).safe⟩) β flat
 refine payment68 u x hq win wh led safe (fun z hz=>(ok z hz).good.mem) sz gap52 p0 ed dd o d C
  tax bl (fun z=>tight (flat z).1 (flat z).2) ready pass' (by omega) tl
  (fun z hz=>cB.trans (min z hz)) ?_
 rcases plan with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,ge,rfl,rfl,cl⟩
 ·exact .inl ⟨rfl,rfl,rfl⟩
 exact .inr ⟨rfl,ge,by have:=led.small;omega,route68 u x lite hq (by omega)
  (flat rfl).1 (flat rfl).2 ok (fun z hz=>cl z (us hz))⟩
include led in
theorem payHot71 (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5604747)
  (ceil:∀y∈U,eligible (mass g Az y) (gap u y).natDegree)
  (gap52:∀z∈U,B6401FactorBound.G_val g.WF g.k (Az z)<79501)
  (ok:∀y∈U,u.Admit B g y)
  (sz:100000000000≤ U.card)
  (p0:B6430StrongFourthGates.Motion68.Data g (sites g (normalize v.t)) U P (normalize v.t))
  (ed:p0.E.natDegree=(sites g (normalize v.t)).card)
  (dd:p0.D.natDegree+p0.E.natDegree≤(normalize v.t).natDegree)
  (tight:p.r₀.derivative=0→ p.r₁.derivative=0→ p0.tight=true)
  (pa:Span47.Param47 S 84 f.a) (idx:ix=Roof47.excess v u.z)
  (ge:36≤(p.r u.z).natDegree)
  (flat:p.r₀.derivative=0∧p.r₁.derivative=0)
  (cl:∀y∈U,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY)
  {T:Finset K} (pk:ResiduePacket71 u T)
  (passed:∀y∈U,Pulse68 (x.d u.z u.hz.mem).D v.t
    (5580*mass g Az y+(if y∈T then gain71 u lite y else gain68 u lite y)) 4
    (Pole48.Count68.charged53 lite (p.r u.z).natDegree) ix 0)
  (no:∀y∈U,¬BillPay70 507 u x U₀ ix y):
  FamilyPayment u₀ u₁ q U P Az (4282000000000000000*q):=by
 let tax:K→ℕ:=fun y=>if y∈T then gain71 u lite y else gain68 u lite y
 obtain ⟨y,hy,min⟩:=Finset.exists_min_image U (fun y=>5580*mass g Az y+tax y)
  (Finset.card_pos.mp (by omega))
 have a:tax y≤8830*(p.r u.z).natDegree:=by
  unfold tax gain71 gain68
  split<;>cases lite<;>norm_num[Pole48.Count68.factor53]<;>omega
 have lm:mass g Az y≤(x.d u.z u.hz.mem).D.n0:=by
  obtain ⟨e,_⟩:=same_counts (x.d u.z u.hz.mem) (by rw[←(x.d u.z u.hz.mem).orders];exact x.kcap _ _)
  rw[e]
  exact mass_low Az
 have safe:=led.active _ _ lm (no y hy)
 have pass:Pulse68 (x.d u.z u.hz.mem).D v.t (5580*mass g Az y+tax y) 4 (Pole48.Count68.charged53 lite (p.r u.z).natDegree) ix 0:=passed y hy
 obtain ⟨C,cB,pass',tl⟩:=safe.reduce pass le_rfl le_rfl
 have ready:Pole48.Infinity51.Ready g.F U (g.WF-1048574) ix 0:=by
  rw[idx]
  exact Roof47.ready51 u x hq pa U (fun z hz=>⟨(ok z hz).mem,(ok z hz).safe⟩) 0 (fun _=>flat)
 refine paymentHot71 u x hq win wh led safe (fun z hz=>(ok z hz).good.mem) (by omega) gap52 p0 ed dd 4 _ C
  tax (by decide) (fun _=>tight flat.1 flat.2) ready pass' (by omega) tl
  (fun z hz=>cB.trans (min z hz)) ?_
 exact .inr ⟨rfl,ge,by have:=led.small;omega,route71 u x lite hq (by omega)
  flat.1 flat.2 ok cl pk⟩

end
section
set_option maxHeartbeats 2000000
variable (u:v.Equiv w) (x:Pin f w g P Az)
variable {U₀:K[X]} {ix:ℕ} {B:K→ K[X]} {U V:Finset K}
variable {W₇₁:Finset K} {eligible:ℕ→ℕ→Prop} {lite:Bool} (led:Ledger68 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀ eligible lite (Pool71 u W₇₁))
include led in
theorem slice68 (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5604747)
  (ceil:∀y∈U,eligible (mass g Az y) (gap u y).natDegree)
  (gap52:∀z∈U,B6401FactorBound.G_val g.WF g.k (Az z)<79501)
  (ok:∀y∈U,u.Admit B g y)
  (pa:Span47.Param47 S 84 f.a) (idx:ix=Roof47.excess v u.z) (incl:U⊆W₇₁)
  : ∃E⊆U,∃V⊆U\E,U.card≤ V.card+E.card+200000000000 ∧
    FamilyPayment u₀ u₁ q E P Az (4282000000000000000*q)∧∀y∈V,BillPay70 507 u x U₀ ix y:=by
 by_cases large:110000000000≤ U.card
 case neg=>
  exact ⟨U,Finset.Subset.refl U,∅,Finset.empty_subset _,by simp,
   small_payment47 (by rcases hq with rfl|rfl<;>omega),by simp⟩
 obtain ⟨V,sv,av,o,d,β,tax,plan⟩:=prepare68 u x lite hq wh ok
 have td:v.t.natDegree≤5120:=by have:=led.small;omega
 obtain ⟨ys,sy,ay,good⟩:=batch u x hq win (V:=V) (fun y hy=>(ok _ (sv hy)).mem)
  (fun y hy=>(ok _ (sv hy)).st) td (by omega)
 let H:=ys.filter (BillPay70 507 u x U₀ ix)
 let E:=ys\H
 have es:E⊆ys:=Finset.sdiff_subset
 have hs:H⊆ys:=Finset.filter_subset _ _
 have sub:ys⊆U:=sy.trans sv
 have finish:∀R⊆E,E.card≤R.card+90000010000 →
   FamilyPayment u₀ u₁ q R P Az (4282000000000000000*q) →
   ∃R⊆U,∃T⊆U\R,U.card≤ T.card+R.card+200000000000 ∧
    FamilyPayment u₀ u₁ q R P Az (4282000000000000000*q)∧∀y∈T,BillPay70 507 u x U₀ ix y:=by
  intro R re sz pay
  refine ⟨R,re.trans (es.trans sub),H,?_,?_,pay,fun y hy=>(Finset.mem_filter.mp hy).2⟩
  ·intro y hy
   exact Finset.mem_sdiff.mpr ⟨sub (hs hy),fun m=>(Finset.mem_sdiff.mp (re m)).2 hy⟩
  have c:E.card+H.card=ys.card:=Finset.card_sdiff_add_card_eq_card hs
  omega
 have eu:E⊆U:=es.trans sub
 have ev:E⊆V:=es.trans sy
 have no:∀y∈E,¬BillPay70 507 u x U₀ ix y:=by
  intro y h b
  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨es h,b⟩)
 by_cases big:100000000000≤ E.card
 case neg=>exact finish E (Finset.Subset.refl _) (by omega) (small_payment47 (by rcases hq with rfl|rfl<;>omega))
 by_cases allPass:∀y∈E,Pulse68 (x.d u.z u.hz.mem).D v.t (5580*mass g Az y+tax y) o (Pole48.Count68.charged53 lite d) ix β
 ·obtain ⟨p0,ed,dd,tight⟩:=good E es (by omega)
  apply finish E (Finset.Subset.refl _) (by omega)
  exact escape68 u x led hq win wh (fun y h=>ceil y (eu h))
   (fun y h=>gap52 y (eu h)) (fun y h=>ok _ (eu h)) big p0 ed dd tight pa idx plan ev allPass no
 push Not at allPass
 obtain ⟨y,hy,ng⟩:=allPass
 have lm:∀a:K,mass g Az a≤(x.d u.z u.hz.mem).D.n0:=by
  intro a
  obtain ⟨e,_⟩:=same_counts (x.d u.z u.hz.mem) (by rw[←(x.d u.z u.hz.mem).orders];exact x.kcap _ _)
  rw[e]
  exact mass_low Az
 have alt:AlternativeHot71 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree ix (p.r u.z) U₀ lite (Pool71 u W₇₁) (mass g Az y) (gap u y).natDegree:=by
  refine Or.resolve_left (led.offer _ _ (lm y) (ceil y (eu hy)) ?_) (no y hy)
  rcases plan.2.2.2 with ⟨rfl,rfl,rfl,det⟩|⟨rfl,rfl,ge,rfl,rfl,_⟩
  ·rcases det with ⟨rfl,sm⟩|⟨rfl,fg⟩
   ·exact .inl ⟨by cases lite<;>simpa [Pole48.Count68.charged53] using ng,sm⟩
   ·exact .inr (.inl ⟨by cases lite<;>simpa [Pole48.Count68.charged53] using ng,fg y (ev hy)⟩)
  exact .inr (.inr ⟨ge,ng⟩)
 obtain ⟨_,flat,_,plan'⟩:=plan
 rcases plan' with ⟨_,_,_,det⟩|⟨_,_,ge,_,rfl,cl⟩
 ·rcases det with ⟨_,sm⟩|⟨_,fg⟩
  ·exact (not_lt_of_ge sm alt.1).elim
  exact (ne_of_lt alt.2.1 (fg y (ev hy))).elim
 have fb:=flat rfl
 let need (a:K):=¬Pulse68 (x.d u.z u.hz.mem).D v.t
   (5580*mass g Az a+gain68 u lite a) 4 (Pole48.Count68.charged53 lite (p.r u.z).natDegree) ix 0
 let F₇₁:=E.filter need
 have fe:F₇₁⊆E:=Finset.filter_subset _ _
 have more:∀a∈F₇₁,Pool71 u W₇₁ (gap u a).natDegree ∧
   (gap u a).natDegree<(p.r u.z).natDegree ∧
   Pulse68 (x.d u.z u.hz.mem).D v.t (5580*mass g Az a+gain71 u lite a) 4
    (Pole48.Count68.charged53 lite (p.r u.z).natDegree) ix 0:=by
  intro a ha
  have ca:=(ok a (eu (fe ha))).mem
  have bound:(gap u a).natDegree≤(p.r u.z).natDegree:=by
   rw[u.same a ca]
   exact natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _) (u.good _ ca).rn
  obtain ⟨pk,ex⟩:=alt.2.2.2 _ _ (lm a) bound (no a (fe ha)) (Finset.mem_filter.mp ha).2
  refine ⟨pk,?_⟩
  by_cases old:Pulse68 (x.d u.z u.hz.mem).D v.t (5580*mass g Az a+gain68 u lite a) 1
   (Pole48.Count68.charged53 lite (p.r u.z).natDegree) ix 0
  ·have diff:=ex old
   refine ⟨by omega,?_⟩
   clear * - old diff
   unfold Pulse68 B6430StrongFourthGates.Motion68.Pressure51 at old ⊢
   unfold gain71
   unfold gain68 at old
   cases lite<;>simp only[Pole48.Count68.factor53, if_true, Bool.false_eq_true, if_false] at old ⊢<;>omega
  have extra:=(led.offer _ _ (lm a) (ceil a (eu (fe ha))) (.inr (.inr ⟨alt.1.le,old⟩))).resolve_left (no a (fe ha))
  exact ⟨extra.2.1,extra.2.2.1⟩
 have packet:∃T⊆F₇₁,F₇₁.card≤T.card+90000010000∧ResiduePacket71 u T:=by
  by_cases size:90000010000<F₇₁.card
  ·obtain ⟨z,hz,mn⟩:=Finset.exists_min_image F₇₁ (fun a=>(gap u a).natDegree) (Finset.card_pos.mp (by omega))
   have inj:=tagInj71 u hq (W:=F₇₁) (fun a ha=>(ok _ (eu (fe ha))).mem) (fun a ha=>(more a ha).2.1)
   have dv:(p.r₀*p.r₁).derivative=0:=by rw[derivative_mul,fb.1,fb.2,zero_mul,mul_zero,add_zero]
   obtain ⟨T,tf,st,pk⟩:=(more z hz).1 dv F₇₁ (fe.trans (eu.trans incl))
    (by rw[Finset.card_image_of_injOn inj];exact size) mn
   exact ⟨T,tf,by omega,pk⟩
  exact ⟨∅,Finset.empty_subset _,by simp;omega,0,0,by simp,by simp,by simp⟩
 obtain ⟨T,tf,st,pk⟩:=packet
 let R:=E\(F₇₁\T)
 have re:R⊆E:=Finset.sdiff_subset
 refine finish R re ?_ ?_
 ·have c:=Finset.card_sdiff_add_card_eq_card tf
  have c':R.card+(F₇₁\T).card=E.card:=Finset.card_sdiff_add_card_eq_card (Finset.sdiff_subset.trans fe)
  omega
 by_cases sz:100000000000≤R.card
 case neg=>exact small_payment47 (by rcases hq with rfl|rfl<;>omega)
 obtain ⟨p0,ed,dd,tight⟩:=good R (re.trans es) (by omega)
 refine payHot71 u x led hq win wh (fun a ha=>ceil a (eu (re ha))) (fun a ha=>gap52 a (eu (re ha)))
  (fun a ha=>ok _ (eu (re ha))) sz p0 ed dd tight pa idx alt.1.le fb (fun a ha=>cl a (ev (re ha))) pk ?_ (fun a ha=>no a (re ha))
 intro a ha
 split
 ·next ht=>exact (more a (tf ht)).2.2
 next ht=>
  by_contra pos
  exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨re ha,pos⟩,ht⟩)
end

section
set_option maxHeartbeats 2000000
variable (u:v.Equiv w) (x:Pin f w g P Az)
variable {U₀:K[X]} {ix:ℕ} {B:K→ K[X]} {U V:Finset K}
variable {W₇₁:Finset K} {eligible:ℕ→ℕ→Prop} {lite:Bool} (led:JoinedLedger68 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀ eligible lite (Pool71 u W₇₁))
include led in
theorem sliceBoth68 (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5604747)
  (ceil:∀y∈U,eligible (mass g Az y) (gap u y).natDegree)
  (gap52:∀z∈U,B6401FactorBound.G_val g.WF g.k (Az z)<79501)
  (ok:∀y∈U,u.Admit B g y)
  (pa:Span47.Param47 S 84 f.a) (idx:ix=Roof47.excess v u.z) (incl:U⊆W₇₁)
  : ∃E⊆U,∃V⊆U\E,U.card≤ V.card+E.card+200000000000 ∧
    FamilyPayment u₀ u₁ q E P Az (4282000000000000000*q)∧∀y∈V,BillPay70 507 u x U₀ ix y:=by
 rcases led.branch with a|b
 ·exact slice51 u x a hq win wh ceil gap52 ok pa idx incl
 ·exact slice68 u x b hq win wh ceil gap52 ok pa idx incl
end
end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitSplitShape68
