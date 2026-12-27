import ProximityPrize.SubmissionBinaryLower.TAsymJet70
import ProximityPrize.SubmissionBinaryLower.ShiftLayer70
import ProximityPrize.SubmissionBinaryLower.TwoBand69
import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.JGrid53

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
def lowPair69 : List BF64 := [elt 15106501456131604877, elt 16495366075478174036, elt 6968005807143142718, elt 6599959795977431681]
def highPair69 : List BF64 := [elt 955542819736927190, elt 4208519503648908298, elt 13021120317473202487, elt 9281985181368909573, elt 12352434683252023807, elt 7747691223880749925, elt 16575778242268773647, elt 18064842067500897013, elt 14562687645878116690, elt 9703962476141050970, elt 854866226662789113, elt 3242185458614496027, elt 8483308108332748046, elt 16496163080682504988, elt 7171768176953493829, elt 6853309722230355048, elt 758289552086356379, elt 1]
private theorem rowEqPair69:row21=plus lowPair69 (shift 4 highPair69):=by decide +kernel
theorem splitPair69:Ndom=linear emb lowPair69+(linear emb highPair69)^(2^4):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,rowEqPair69,lplus,lshift,subDomPoly_21] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
end ProximityPrize.SubmissionBinaryLower.B6444Field
end
end

section
set_option maxHeartbeats 5500000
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
def CutPair69 (heightU denZ m:ℤ) : Prop :=
 4*denZ+8≤heightU ∧
 (116500≤heightU ∨
  (heightU≤116500 ∧ 16*(heightU-4*denZ)≤2*heightU+4*denZ ∧ 2097152≤18*heightU+4*denZ) ∨
  (59*heightU≤4194400+52*denZ ∧ 48*m≤2097152+8*denZ+17*heightU) ∨
  (heightU≤116500 ∧ 120*m≤1048576+65*heightU+6*denZ))

theorem joint4Pair69 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^2)) (ed:B.den=e^(2^2))
  (num:2^2*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  CutPair69 U.natDegree B.den.natDegree (Mass (A.secondG B) U sites):=by
 intro U
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=prepareFresh64 A B 2 J e jn en gd ed num sites lowPair69 highPair69 131072
  (by decide) (linear_degree emb lowPair69 3 (by decide) (by decide +kernel)) splitPair69
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=4*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (16*S.e.natDegree+8) (16*a.natDegree):=f.top
 unfold CutPair69
 let v:=S.U.natDegree-16*S.e.natDegree
 constructor
 ·omega
 by_cases big:116500≤S.U.natDegree
 ·left;omega
 right
 have hd:(linear emb highPair69).natDegree=131072:=
   linear_degree emb highPair69 17 (by decide) (by decide +kernel)
 have hn:(linear emb highPair69)≠0:=by intro hz;rw[hz,natDegree_zero] at hd;omega
 let d:=S.e.natDegree
 let c:=S.U.natDegree/16
 let k:=c+2*d
 let u:=2*c+d
 have hv:S.U.natDegree=16*d+v:=by unfold v d;omega
 have cc:max d a.natDegree≤c:=by unfold c d;omega
 have pk:d+u≤c+k:=by unfold u k c;omega
 let M:=(131072+S.U.natDegree+k)/3
 by_cases short:131072≤S.U.natDegree+u ∧ v≤u
 ·left
  unfold u c d at short
  unfold v at short
  omega
 right
 have cut:Cut S M:=by
  by_cases large:v≤u
  ·apply f.asym70 hd c u k M cc
   ·unfold u c d;omega
   ·omega
   ·exact pk
   ·unfold k u;omega
   ·decide
   ·unfold M;omega
   ·unfold u k;omega
  have uu:u<v:=by omega
  have ku:k<v:=by unfold u at uu;unfold k;omega
  have hu:v+u<131072:=by unfold u c;omega
  exact f.twoRows69 (d:=d) rfl hv hd hn cc 1 u k 3 M (by decide) (by decide)
   pk uu ku hu (.inl le_rfl) (by unfold M;omega) (by unfold k u;omega)
 let y:=S.U.natDegree/16
 let k₁:=(4*y+12*d)/8
 by_cases stop:S.U.natDegree≤M+k₁
 ·have pay:=bound _ (f.witness cut)
  unfold M k c at pay stop
  unfold k₁ y at stop
  unfold d at pay stop
  left; omega
 right
 have few:max S.e.natDegree a.natDegree≤y:=by unfold y;omega
 let M₁:=(131072+k₁+11*S.U.natDegree)/16
 have w₁:Witness S M₁:=by
  apply f.layer70 hd y (y+k₁-d) k₁ 11 16 M₁
  ·unfold d;omega
  ·unfold y;omega
  ·intro b db div
   exact remainder70 f sep (f.witness cut) (by omega : M+k₁<S.U.natDegree) db div
  ·exact few
  ·unfold M₁ k₁ y;omega
  ·decide
  ·decide
  ·unfold M₁;omega
  ·unfold k₁;omega
 let k₃:=(5*y+11*d)/6
 let M₃:=(131072+k₃+10*S.U.natDegree)/16
 have w₃:Witness S M₃:=by
  apply f.layer70 hd y (y+k₃-d) k₃ 10 16 M₃
  ·unfold d;omega
  ·unfold y;omega
  ·intro b db div
   exact remainder70 f sep w₁ (by unfold M₁ k₁ k₃ y;omega : M₁+k₃<S.U.natDegree) db div
  ·exact few
  ·unfold M₃ k₃ y;omega
  ·decide
  ·decide
  ·unfold M₃;omega
  ·unfold k₃;omega
 let k₂:=(6*y+10*d)/4
 let M₂:=(131072+k₂+9*S.U.natDegree)/16
 have room:M₃+k₂<S.U.natDegree:=by
  unfold M₃ k₃ k₂ y
  omega
 have w₂:Witness S M₂:=by
  apply f.layer70 hd y (y+k₂-d) k₂ 9 16 M₂
  ·unfold d;omega
  ·unfold y;omega
  ·intro b db div
   exact remainder70 f sep w₃ room db div
  ·exact few
  ·unfold M₂ k₂ y;omega
  ·decide
  ·decide
  ·unfold M₂;omega
  ·unfold k₂;omega
 let k₄:=2*y+3*d
 let M₄:=(131072+k₄+8*S.U.natDegree)/15
 have room4:M₂+k₄<S.U.natDegree:=by
  unfold M₂ k₂ k₄ y
  omega
 have w₄:Witness S M₄:=by
  apply f.layer70 hd y (y+k₄-d) k₄ 8 15 M₄
  ·unfold d;omega
  ·unfold y;omega
  ·intro b db div
   exact remainder70 f sep w₂ room4 db div
  ·exact few
  ·unfold M₄ k₄ y;omega
  ·decide
  ·decide
  ·unfold M₄;omega
  ·unfold k₄;omega
 have pay:=bound _ w₄
 unfold M₄ k₄ y d at pay
 omega
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end


set_option linter.all false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field Polynomial
section
variable {F:Type} [Field F] [CharP F 2]

private theorem linearSlope72 (η:BF64 →+* F) (xs:List BF64):
    derivative (linear η xs)=C (η (atIndex xs 0)):=by
 cases xs with
 | nil=>simp [linear,B6444Field.leval,atIndex]
 | cons a xs=>
  rw[linear_cons,derivative_add,derivative_C_mul,derivative_X,derivative_expand]
  rw[CharP.cast_eq_zero (R:=F[X]) 2];simp [atIndex]

private theorem squareSlope72 (q:F[X]):derivative (q^2)=0:=by
 rw[pow_two,derivative_mul,mul_comm q]
 exact CharTwo.add_self_eq_zero _

/-- Differentiate a putative relation U a = J b.  Its derivative after multiplying
by e b has low degree, since the high term in J e is h e².  When the pole degree
is small this first forces the coefficient of U to vanish.  The remaining term
has degree too large. -/
private theorem dropLarge72 {S:Source F} {h l p:F[X]}
    (f:Frame S 32 65536 h l p)
    (dl:∃ z:F, z≠0 ∧ derivative l=C z)
    (dh:(derivative h).natDegree=0)
    (c:ℕ) (dc:c=S.U.natDegree/32)
    (small:32*S.e.natDegree≤8000)
    (low:59000≤S.U.natDegree)
    (high:S.U.natDegree+c<65536+32*S.e.natDegree)
    (b:F[X]) (db:b.natDegree≤3*c) (div:S.U∣S.J*b):b=0:=by
 by_contra bn
 obtain ⟨a,ha⟩:=div
 have an:a≠0:=by intro h;exact mul_ne_zero f.jn bn (by rw[ha,h,mul_zero])
 have eq:65536+S.e.natDegree+b.natDegree=S.U.natDegree+a.natDegree:=by
  have t:=congrArg natDegree ha
  rw[natDegree_mul f.jn bn,natDegree_mul f.un an,f.jd] at t
  omega
 have de:S.e.natDegree≤c:=by have:=f.top;omega
 have dp:p.natDegree≤c:=by have:=f.top;omega
 have slope:(derivative (S.J*S.e)).natDegree≤S.e.natDegree+c:=by
  rw[f.ej,add_mul,mul_assoc,←pow_two,derivative_add,derivative_mul,
    squareSlope72,mul_zero,add_zero]
  apply (natDegree_add_le _ _).trans
  refine max_le ?_ ?_
  ·apply natDegree_mul_le.trans
   rw[dh,natDegree_pow];omega
  apply (natDegree_derivative_le _).trans
  have:=natDegree_mul_le (p:=p) (q:=S.e)
  omega
 obtain ⟨z,zn,zl⟩:=dl
 have du:derivative S.U=C z*S.e^32:=by
  rw[f.eu,f.len,show (32:ℕ)=16*2 by decide,pow_mul,pow_mul,derivative_add,
   derivative_mul,zl,squareSlope72,squareSlope72,mul_zero,add_zero,add_zero]
 have key:derivative (S.J*S.e)*b^2=C z*S.e^32*(a*S.e*b)+S.U*derivative (a*S.e*b):=by
  have fact:(S.J*S.e)*b^2=S.U*(a*S.e*b):=by
   linear_combination S.e*b*ha
  have t:=congrArg (fun x:F[X]=>derivative x) fact
  change derivative (_*_)=derivative (_*_) at t
  rwa[derivative_mul,derivative_mul (f:=S.U),squareSlope72,mul_zero,add_zero,du] at t
 have rhs:(derivative (S.J*S.e)*b^2).natDegree≤S.e.natDegree+c+2*b.natDegree:=by
  apply natDegree_mul_le.trans
  rw[natDegree_pow];omega
 have lhs:(C z*S.e^32*(a*S.e*b)).natDegree=
    32*S.e.natDegree+(a.natDegree+S.e.natDegree+b.natDegree):=by
  have pz:=C_ne_zero.mpr zn
  have ep:=pow_ne_zero 32 f.en
  rw[natDegree_mul (mul_ne_zero pz ep) (mul_ne_zero (mul_ne_zero an f.en) bn),
     natDegree_mul pz ep,natDegree_C,natDegree_pow,
     natDegree_mul (mul_ne_zero an f.en) bn,natDegree_mul an f.en,zero_add]
 have h0:derivative (a*S.e*b)=0:=by
  by_contra hn
  have t:=(sub_eq_iff_eq_add'.mpr key)
  have bd:=natDegree_sub_le (derivative (S.J*S.e)*b^2) (C z*S.e^32*(a*S.e*b))
  rw[t,natDegree_mul f.un hn] at bd
  omega
 rw[h0,mul_zero,add_zero] at key
 rw[key] at rhs
 omega

end
section
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem joint8Split72 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^3)) (ed:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=U.natDegree
  let d:ℤ:=B.den.natDegree
  ((2097152≤34*y+4*d ∧ (30*y≤132*d ∨ 63000≤y)) ∨
     96*Mass (A.secondG B) U sites≤2097152+35*y):=by
 intro U y d
 rcases joint8Asym70 A B J e jn en gd ed num sites with hi|low
 ·obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 3 J e jn en gd ed num sites low3 high3 65536
    (by decide) (linear_degree emb low3 4 (by decide) (by decide +kernel)) split3
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have hd:(linear emb high3).natDegree=65536:=linear_degree emb high3 16 (by decide) (by decide +kernel)
  have hn:(linear emb high3)≠0:=by intro h;rw[h,natDegree_zero] at hd;omega
  have tt:S.U.natDegree=max (32*S.e.natDegree+16) (32*a.natDegree):=f.top
  norm_num at dz
  change 2097152≤34*y+4*d at hi
  by_cases a0:30*y≤132*d
  ·exact .inl ⟨hi,.inl a0⟩
  by_cases a1:63000≤y
  ·exact .inl ⟨hi,.inr a1⟩
  right
  unfold y d at *
  let c:=S.U.natDegree/32
  let v:=S.U.natDegree-32*S.e.natDegree
  let u:=2*c+S.e.natDegree
  let k:=c+2*S.e.natDegree
  have cc:max S.e.natDegree a.natDegree≤c:=by unfold c;omega
  by_cases room:v+u<65536
  ·let M:=(65536+S.U.natDegree+k)/3
   have hv:S.U.natDegree=32*S.e.natDegree+v:=by unfold v;omega
   have cut:=f.twoRows69 (d:=S.e.natDegree) rfl hv hd hn cc 1 u k 3 M (by decide) (by decide)
    (by unfold u k;omega) (by unfold u v c;omega) (by unfold k v c;omega) room (.inl le_rfl)
    (by unfold M;omega) (by unfold u k;omega)
   have h:=bound _ (f.witness cut)
   unfold M k c at h
   omega
  unfold u v c at room
  have ds:32*S.e.natDegree≤8000:=by omega
  have dl:∃ z:K,z≠0 ∧ derivative (linear emb low3)=C z:=
   ⟨_,(map_ne_zero emb).mpr (show atIndex low3 0≠0 from by decide +kernel),linearSlope72 emb _⟩
  have dh:(derivative (linear emb high3)).natDegree=0:=by rw[linearSlope72,natDegree_C]
  let M:=(65536+S.U.natDegree+3*c)/3
  have w:=f.layer66 hd c (3*c) 1 3 M
    (dropLarge72 f dl dh c rfl ds (by omega) (by unfold c;omega))
    cc (by unfold M c;omega) (by decide) (by decide) (by unfold M;omega) (by omega)
  have h:=bound _ w
  unfold M c at h
  omega
 ·exact .inr low
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
