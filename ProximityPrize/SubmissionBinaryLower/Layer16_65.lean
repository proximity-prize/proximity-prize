import ProximityPrize.SubmissionBinaryLower.JointLayer64

set_option Elab.async false
section
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Field
open Polynomial B6401Params
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def low4:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594]
def high4:List BF64:=[elt 18433010755362860723,elt 8556972696170984457,elt 11821946058436123297,elt 9987272087023918810,elt 17238781532404800204,elt 17990884516848347489,elt 8837484785089110965,elt 10809624825448730369,elt 1068195326101411974,elt 4451690038215092448,elt 9456366901015734698,elt 18254965420506210029,elt 14757212915094548533,elt 6239528568338144328,elt 11631134180490856360,1]
private theorem row_eq4:row21=plus low4 (shift 6 high4):=by decide +kernel
theorem split4:Ndom=linear emb low4+(linear emb high4)^(2^6):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,row_eq4,lplus,lshift,subDomPoly_21] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
end ProximityPrize.SubmissionBinaryLower.B6444Field
end
end
set_option maxHeartbeats 5500000
set_option maxRecDepth 6400
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field Polynomial
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem layer16_65 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^4)) (ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  (U.natDegree:ℤ)≤17536 ∨ 31232≤(U.natDegree:ℤ) ∨
    5*Mass (A.secondG B) U sites≤4*(U.natDegree:ℤ):=by
 intro U
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=prepareFresh64 A B 4 J e jn en gd ed num sites low4 high4 32768
  (by decide) (linear_degree emb low4 5 (by decide) (by decide +kernel)) split4
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top
 by_cases sm:S.U.natDegree≤17536
 ·left;omega
 right
 by_cases far:31232≤S.U.natDegree
 ·left;omega
 right
 have hd:(linear emb high4).natDegree=32768:=linear_degree emb high4 15 (by decide) (by decide +kernel)
 by_cases low:S.U.natDegree≤18432
 ·let M:=(32768+864+S.U.natDegree)/3
  have cut:=f.splitCut63 hd 1 288 864 3 M (by omega) (.inl ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness cut
  let B0:=(33228+52*S.U.natDegree)/64
  have u1:=f.layer64 sep hd u0 288 460 52 64 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  let B1:=(34768+40*S.U.natDegree)/64
  have u2:=f.layer64 sep hd u1 288 2000 40 64 B1 (by omega)
   (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
   (by unfold B1;omega) (by decide)
  have v:=bound _ u2
  unfold B1 at v
  omega
 ·let M:=(32768+1464+S.U.natDegree)/3
  have cut:=f.splitCut63 hd 1 488 1464 3 M (by omega) (.inl ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness cut
  let B0:=(33613+50*S.U.natDegree)/64
  have u1:=f.layer64 sep hd u0 488 845 50 64 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  let B1:=(34768+40*S.U.natDegree)/64
  have u2:=f.layer64 sep hd u1 488 2000 40 64 B1 (by omega)
   (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
   (by unfold B1;omega) (by decide)
  have v:=bound _ u2
  unfold B1 at v
  omega
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
