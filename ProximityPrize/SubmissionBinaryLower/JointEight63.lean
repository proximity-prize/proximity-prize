import ProximityPrize.SubmissionBinaryLower.JLinear53
import ProximityPrize.SubmissionBinaryLower.JMass48
set_option linter.all false

set_option Elab.async false
section
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Field
open Polynomial B6401Params
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def low3:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184]
def high3:List BF64:=[elt 3219054769039023589,elt 4905658328622405976,elt 9790303672268925674,elt 12512217216284816199,elt 15564115458513917550,elt 5643626200668935894,elt 6110534178118138347,elt 10515810289841643478,elt 10001370111586582592,elt 1593829422508294271,elt 2696852234598519808,elt 14228878798558894558,elt 4988504664836800160,elt 3972869077522383867,elt 17193511660694567723,elt 16744342703823544001,elt 1]
private theorem row_eq3:row21=plus low3 (shift 5 high3):=by decide +kernel
theorem split3:Ndom=linear emb low3+(linear emb high3)^(2^5):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,row_eq3,lplus,lshift,subDomPoly_21] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
end ProximityPrize.SubmissionBinaryLower.B6444Field
end
end

section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem joint8_63 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^3)) (ed:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  59920≤(U.natDegree:ℤ) ∨ 96*Mass (A.secondG B) U sites≤2097152+35*(U.natDegree:ℤ):=by
 intro U
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 3 J e jn en gd ed num sites low3 high3 65536
  (by decide) (linear_degree emb low3 4 (by decide) (by decide +kernel)) split3
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (32*S.e.natDegree+16) (32*a.natDegree):=f.top
 by_cases hi:59920≤S.U.natDegree
 ·left;omega
 right
 have hd:(linear emb high3).natDegree=65536:=linear_degree emb high3 16 (by decide) (by decide +kernel)
 let c:=S.U.natDegree/32
 let M:=(65536+S.U.natDegree+3*c)/3
 have cut:=f.rectCut53 hd 1 c (3*c) 3 M
  (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
  (by decide) (by decide) (by unfold M;omega) (by omega)
 have v:=bound _ (f.witness cut)
 unfold M c at v
 omega
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end

set_option Elab.async false
section
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Field
open Polynomial B6401Params
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def lowIndex4:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594]
def highIndex4:List BF64:=[elt 18433010755362860723,elt 8556972696170984457,elt 11821946058436123297,elt 9987272087023918810,elt 17238781532404800204,elt 17990884516848347489,elt 8837484785089110965,elt 10809624825448730369,elt 1068195326101411974,elt 4451690038215092448,elt 9456366901015734698,elt 18254965420506210029,elt 14757212915094548533,elt 6239528568338144328,elt 11631134180490856360,elt 1]
private theorem row_eqIndex4:row21=plus lowIndex4 (shift 6 highIndex4):=by decide +kernel
theorem splitIndex4:Ndom=linear emb lowIndex4+(linear emb highIndex4)^(2^6):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,row_eqIndex4,lplus,lshift,subDomPoly_21] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
end ProximityPrize.SubmissionBinaryLower.B6444Field
end
end

section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem joint16_64 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^4)) (ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  31000≤(U.natDegree:ℤ) ∨ 192*Mass (A.secondG B) U sites≤2097152+67*(U.natDegree:ℤ):=by
 intro U
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 4 J e jn en gd ed num sites lowIndex4 highIndex4 32768
  (by decide) (linear_degree emb lowIndex4 5 (by decide) (by decide +kernel)) splitIndex4
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top
 by_cases hi:31000≤S.U.natDegree
 ·left;omega
 right
 have hd:(linear emb highIndex4).natDegree=32768:=linear_degree emb highIndex4 15 (by decide) (by decide +kernel)
 let c:=S.U.natDegree/64
 let M:=(32768+S.U.natDegree+3*c)/3
 have cut:=f.rectCut53 hd 1 c (3*c) 3 M
  (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
  (by decide) (by decide) (by unfold M;omega) (by omega)
 have v:=bound _ (f.witness cut)
 unfold M c at v
 omega
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end
