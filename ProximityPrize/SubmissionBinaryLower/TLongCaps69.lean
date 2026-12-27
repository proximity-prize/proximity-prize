import ProximityPrize.SubmissionBinaryLower.WallMass12868
import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
section
open B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 22000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open B6444Field
local notation "emb" => (algebraMap BF64 K)
theorem long_height69 (input:NativeInputs A r) (j:ℕ)
  (J e:K[X]) (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) :
  2*(2:ℚ)^j≤yDegree (terminalCoordinates A B r):=by
 have hj:=A.locator_height_le_6422 B input.bn input.width j J e gPow dPow
 obtain ⟨lo,hi,ld,_,eq⟩:=native_locator_exact_split j hj
 have de:=A.locator_degree_exact_6422 B j J e gPow dPow lo hi ld eq
 have low:2*2^j≤(alphaY (C A.eta) B.num B.den).natDegree:=by rw[de];exact le_max_of_le_left (Nat.le_add_right _ _)
 rw[←source_coordinate (A:=A) (B:=B) (r:=r)]
 exact_mod_cast low
theorem cut7_69 (input:NativeInputs A r) (j:ℕ) (hj:7≤j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) (S:Finset L) :
  let y:=yDegree (terminalCoordinates A B r)
  let mass:ℚ:=B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S
  (256≤y ∧ y≤3840 ∧ 2*mass≤y+44) ∨ 4096≤y:=by
 let JJ:=J^(2^(j-7))
 let ee:=e^(2^(j-7))
 have jj:JJ≠0:=pow_ne_zero _ Jn
 have ne:ee≠0:=pow_ne_zero _ en
 have gd:A.secondG B=JJ^(2^7):=by
  dsimp only[JJ]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact gPow
 have ed:B.den=ee^(2^7):=by
  dsimp only[ee]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact dPow
 have num:2^7*JJ.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B input.bn input.width).2
  rw[gd,natDegree_pow] at d
  exact d
 let yd:ℤ:=(alphaY (C A.eta) B.num B.den).natDegree
 let M:=B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S
 have bound:=(B6444Jet.joint53 A B 7 JJ ee jj ne gd ed num S).p128 (by decide)
 dsimp only
 rw[←source_coordinate (A:=A) (B:=B) (r:=r)]
 obtain ⟨S0,p0,f,dy,_,_⟩:=B6444Jet.prepare A B 7 JJ ee jj ne gd ed num ∅ low7 high7 4096
  (by decide) (linear_degree emb low7 8 (by decide) (by decide +kernel)) split7
 change S0.U.natDegree=(alphaY (C A.eta) B.num B.den).natDegree at dy
 have top:S0.U.natDegree=max (512*S0.e.natDegree+256) (512*p0.natDegree):=f.top
 have gap:(alphaY (C A.eta) B.num B.den).natDegree=256 ∨ 512≤(alphaY (C A.eta) B.num B.den).natDegree:=by
  clear * - top dy
  by_cases hi:0<S0.e.natDegree
  ·right;omega
  by_cases hp:0<p0.natDegree
  ·right;omega
  left;omega
 rcases bound with ⟨a,b,c,d⟩|⟨a,b,c⟩|⟨a,_,_⟩|a
 ·left;clear * - a b c d gap;norm_cast;omega
 ·left;clear * - a b c;norm_cast;omega
 ·right;exact_mod_cast a
 ·right;clear * - a;norm_cast;omega
theorem cut8_69 (input:NativeInputs A r) (j:ℕ) (hj:8≤j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) (S:Finset L) :
  let y:=yDegree (terminalCoordinates A B r)
  let mass:ℚ:=B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S
  (512≤y ∧ y≤3584 ∧ 3*mass≤y) ∨ 4096≤y:=by
 let JJ:=J^(2^(j-8))
 let ee:=e^(2^(j-8))
 have jj:JJ≠0:=pow_ne_zero _ Jn
 have ne:ee≠0:=pow_ne_zero _ en
 have gd:A.secondG B=JJ^(2^8):=by
  dsimp only[JJ]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact gPow
 have ed:B.den=ee^(2^8):=by
  dsimp only[ee]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact dPow
 have num:2^8*JJ.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B input.bn input.width).2
  rw[gd,natDegree_pow] at d
  exact d
 let yd:ℤ:=(alphaY (C A.eta) B.num B.den).natDegree
 let M:=B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S
 have bound:=(B6444Jet.joint53 A B 8 JJ ee jj ne gd ed num S).p256 (by decide)
 dsimp only
 rw[←source_coordinate (A:=A) (B:=B) (r:=r)]
 rcases bound with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,_,_⟩|a
 ·left; norm_cast; omega
 ·left; norm_cast; omega
 ·left; norm_cast; omega
 ·left; norm_cast; omega
 ·left; norm_cast; omega
 ·right; norm_cast; omega
 ·right; norm_cast; omega
theorem cut9_69 (input:NativeInputs A r) (j:ℕ) (hj:9≤j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) (S:Finset L) :
  let y:=yDegree (terminalCoordinates A B r)
  let mass:ℚ:=B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S
  (y=1024 ∧ mass≤1) ∨ (2048≤y ∧ y≤3072 ∧ 4*mass≤y) ∨ 4096≤y:=by
 let JJ:=J^(2^(j-9))
 let ee:=e^(2^(j-9))
 have jj:JJ≠0:=pow_ne_zero _ Jn
 have ne:ee≠0:=pow_ne_zero _ en
 have gd:A.secondG B=JJ^(2^9):=by
  dsimp only[JJ]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact gPow
 have ed:B.den=ee^(2^9):=by
  dsimp only[ee]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact dPow
 have num:2^9*JJ.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B input.bn input.width).2
  rw[gd,natDegree_pow] at d
  exact d
 let yd:ℤ:=(alphaY (C A.eta) B.num B.den).natDegree
 let M:=B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S
 have bound:=(B6444Jet.joint53 A B 9 JJ ee jj ne gd ed num S).p512 (by decide)
 dsimp only
 rw[←source_coordinate (A:=A) (B:=B) (r:=r)]
 rcases bound with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,_⟩|a
 ·left; exact_mod_cast And.intro a b
 ·right;left;clear * - a b;norm_cast;omega
 ·right;left;clear * - a b;norm_cast;omega
 ·right;right;exact_mod_cast a.ge
 ·right;right;clear * - a;norm_cast;omega
theorem cut10_69 (input:NativeInputs A r) (j:ℕ) (hj:10≤j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) (S:Finset L) :
  let y:=yDegree (terminalCoordinates A B r)
  let mass:ℚ:=B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S
  (y=2048 ∧ mass≤1) ∨ 4096≤y:=by
 let JJ:=J^(2^(j-10))
 let ee:=e^(2^(j-10))
 have jj:JJ≠0:=pow_ne_zero _ Jn
 have ne:ee≠0:=pow_ne_zero _ en
 have gd:A.secondG B=JJ^(2^10):=by
  dsimp only[JJ]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact gPow
 have ed:B.den=ee^(2^10):=by
  dsimp only[ee]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact dPow
 have num:2^10*JJ.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B input.bn input.width).2
  rw[gd,natDegree_pow] at d
  exact d
 let yd:ℤ:=(alphaY (C A.eta) B.num B.den).natDegree
 let M:=B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S
 have bound:=(B6444Jet.joint53 A B 10 JJ ee jj ne gd ed num S).p1024 (by decide)
 dsimp only
 rw[←source_coordinate (A:=A) (B:=B) (r:=r)]
 rcases bound with ⟨a,_,b⟩|a
 ·left;exact_mod_cast And.intro a b
 ·right;exact_mod_cast a
end
end ProximityPrize.SubmissionBinaryLower.T60
