import ProximityPrize.SubmissionBinaryLower.JointMain67
import ProximityPrize.SubmissionBinaryLower.TAsymJet70
import ProximityPrize.SubmissionBinaryLower.ConicU73
set_option Elab.async false
set_option linter.all false
section
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] LY
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
theorem SNX (small:A73.uz1 ((algebraMap K L).comp emb)) (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.WT B=J^(2^3)) (ed:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (ON:Finset L):
  let U:=ACN (C A.eta) B.num B.den
  let m:=AM7 (A.WT B) U ON
  m<=(U.natDegree:ℤ)/\
  (U.natDegree<=24576 \/38464<=U.natDegree \/U.natDegree<=4*B.den.natDegree+1728 \/
    (24576<=U.natDegree/\ U.natDegree<=38464/\ 4*B.den.natDegree+1728<=U.natDegree/\
      5*m<=71546+2*(U.natDegree:ℤ))):=by
 intro U m
 obtain ⟨S,a,f,dy,dz,bound⟩:=BK6 A B 3 J e jn en gd ed num ON BOD B5P 65536
  (by decide) (udv emb BOD 4 (by decide) (by decide+kernel)) Imv
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->AM7 (A.WT B) U ON<=(M:ℤ) at bound
 have t:S.U.natDegree=max (32*S.e.natDegree+16) (32*a.natDegree):=f.top
 change B.den.natDegree=8*S.e.natDegree at dz
 have sm:=bound _ (f.witness (f.direct S.U.natDegree le_rfl))
 refine ⟨by rw[<-dy];exact sm,?_⟩
 by_cases lo:U.natDegree<=24576
 .exact .inl lo
 by_cases hi:38464<=U.natDegree
 .exact .inr (.inl hi)
 by_cases Qm:U.natDegree<=4*B.den.natDegree+1728
 .exact .inr (.inr (.inl Qm))
 let q0:=(71546+2*S.U.natDegree)/5
 have safe:S.e.natDegree<=600\/S.e.natDegree+54<=a.natDegree:=by
  right
  omega
 have cert:Witness S q0:=by
  by_cases AA0:25856<=S.U.natDegree
  ·exact Frame.uCDd small f AA0 (by omega) (by omega) safe
     6010 2 1202 5 q0 (by decide) rfl le_rfl (by omega)
     (by unfold q0;omega) (by decide) (by decide) (by unfold q0;omega) (by decide)
  exact Frame.u0e f (udv emb B5P 16 (by decide) (by decide+kernel)) 1202 6010 2 5 q0
    (by omega) (by omega) (by omega) (by decide) (by decide) (by unfold q0;omega) (by decide)
 have v:=bound _ cert
 refine .inr (.inr (.inr ⟨by omega,by omega,by omega,?_⟩))
 unfold m
 unfold q0 at v
 omega
