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
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
theorem uCRW (small:A73.uz1 ((algebraMap K L).comp emb)) (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^3)) (ed:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  let m:=Mass (A.secondG B) U sites
  m<=(U.natDegree:ℤ) /\
  (U.natDegree<=24576 \/ 38464<=U.natDegree \/ U.natDegree<=4*B.den.natDegree+1728 \/
    (24576<=U.natDegree /\ U.natDegree<=38464 /\ 4*B.den.natDegree+1728<=U.natDegree /\
      5*m<=71546+2*(U.natDegree:ℤ))):=by
 intro U m
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 3 J e jn en gd ed num sites low3 high3 65536
  (by decide) (udv emb low3 4 (by decide) (by decide +kernel)) split3
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 have t:S.U.natDegree=max (32*S.e.natDegree+16) (32*a.natDegree):=f.top
 change B.den.natDegree=8*S.e.natDegree at dz
 have sm:=bound _ (f.witness (f.direct S.U.natDegree le_rfl))
 refine ⟨by rw[<-dy];exact sm,?_⟩
 by_cases lo:U.natDegree<=24576
 .exact .inl lo
 by_cases hi:38464<=U.natDegree
 .exact .inr (.inl hi)
 by_cases big:U.natDegree<=4*B.den.natDegree+1728
 .exact .inr (.inr (.inl big))
 let q0:=(71546+2*S.U.natDegree)/5
 have safe:S.e.natDegree<=560\/S.e.natDegree+54<=a.natDegree:=by
  right
  omega
 have cert:=Frame.uCDd small f (by omega) (by omega) (by omega) (.inl safe)
   6010 2 1202 5 q0 (by decide) rfl le_rfl (by omega)
   (by unfold q0;omega) (by decide) (by decide) (by unfold q0;omega) (by decide)
 have v:=bound _ cert
 refine .inr (.inr (.inr ⟨by omega,by omega,by omega,?_⟩))
 unfold m
 unfold q0 at v
 omega
