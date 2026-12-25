import ProximityPrize.SubmissionBinaryLower.BlendRecover60
import ProximityPrize.SubmissionBinaryLower.FlexSolve60
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 350000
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
open Push Field44 LinearJet.Pencil.Reduced.Equiv
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Plain60
theorem roofNumbers60 {a b c p q w:ℕ} (lo:5242875≤w+1)
 (ea:a≤c) (eb:b≤c+2*1048575) (ec:c=w+1-5242875)
 (ep:p≤w-2*1048575) (eq:q≤w-4*1048575):
 (a+4*0+5242874≤w)∧(b+2*0+2+5242874≤2097152+w)∧
 (p+2*1048575+0≤w)∧(q+4*1048575+3*0≤w)∧
 (p+2*(1048575+0)+a+4*(1048575+0)+1048575≤2*w+1)∧
 q+4*(1048575+0)+a+4*(1048575+0)+1048575+0≤2*w+1:=by omega
theorem unitRoof60 (D:KerD45Data):JetRoof48 D 0∧Mirror49 D 0:=by
 have h (j:Fin 3):(Mi D j).natDegree=2*(D.Pj j).natDegree:=by
  rw[Mi,natDegree_comp,natDegree_pow,natDegree_X,mul_one,mul_comm]
 have p:(Mi D 1).natDegree≤D.W_F-2*1048575:=by
  rw[h]
  exact D.two_mul_natDegree_Pj_le 1
 have q:(Mi D 2).natDegree≤D.W_F-4*1048575:=by
  rw[h]
  exact D.two_mul_natDegree_Pj_le 2
 obtain ⟨a,b,c,d,e,f⟩:=roofNumbers60 (a:=(D.gj 2).natDegree) (c:=cost D)
  (b:=(D.gj 1).natDegree) D.hWF_lo (degABC D).1 (degABC D).2.1 rfl p q
 have sl:HeightSlack47 D 0=0:=Nat.min_eq_left (Nat.zero_le _)
 exact ⟨⟨a,b,c,d,Or.inl rfl⟩,e,by rw[sl];exact f⟩
theorem unitInput60 (D:KerD45Data):TInput47 D 1∧Jet50 D 1:=by
 refine ⟨⟨one_ne_zero,?_,by simp⟩,?_⟩
 ·refine ⟨by simp,by simp,D.gj 2,D.gj 1,?_⟩
  simp
 exact ⟨D.gj 2,D.gj 1,Mi D 1,Mi D 2,1,1,by simp[isCoprime_one_left]⟩
theorem unitLoss60 (D:KerD45Data):Tloss47 D 1=0:=by
 have:=Tloss47_t D (t:=1) one_ne_zero
 simpa using this
variable {P:K→ K[X]} {U:Finset K}
include N in
theorem slope60 {p:K[X]}
 (graph:D.f0.eval p=D.f1.eval p*p.derivative∧D.f1.eval p≠0):
 E(φ p) D.f0=E(φ p) D.f1*d.d1 (φ p)∧E(φ p) D.f1≠0:=by
 have e (A:BiPoly K):E(φ p) A=φ (A.eval p):=eval₂_hom φ p
 rw[e,e,graph.1,map_mul,N.map1,hasseDeriv_one]
 exact ⟨rfl,(_root_.map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr graph.2⟩
theorem bound60 (D:KerD45Data) (p:K[X]) (pd:p.natDegree≤1048575):
 (liftH D p 1).natDegree≤4*1048575+cost D:=by
 obtain ⟨a,b,c⟩:=degABC D
 rw[show wY=1048575 from rfl] at b c
 have m1:=natDegree_mul_le (p:=D.gj 2) (q:=p^4)
 have m2:=natDegree_mul_le (p:=D.gj 1) (q:=p^2)
 rw[natDegree_pow] at m1 m2
 simp only[liftH,one_pow,mul_one]
 exact (natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) (by omega))
