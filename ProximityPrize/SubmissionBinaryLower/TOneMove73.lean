import ProximityPrize.SubmissionBinaryLower.TMoveAt69
import ProximityPrize.SubmissionBinaryLower.RatioPoint69
import ProximityPrize.SubmissionBinaryLower.RoundCost71
import ProximityPrize.SubmissionBinaryLower.RatioStep70
import ProximityPrize.SubmissionBinaryLower.WallMass12868
import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.JointPair69
import ProximityPrize.SubmissionBinaryLower.TDich60
import ProximityPrize.SubmissionBinaryLower.TripleGate46
set_option linter.all false
set_option Elab.async false
section ProofsTOneMove73
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
def oneMove73 : LongRate70 :=⟨20,20,-9,-4,-20,41,-63,20,0⟩
theorem oneMove73_ok {j l:ℕ} (lj:l+3≤j) (h:l=1):
    oneMove73.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 simp only[LongRate70.value,oneMove73,zero_mul,add_zero]
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)) gd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 subst l
 norm_num at ord cs ⊢
 clear lj gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·specialize node g0
  specialize sharp g0
  subst g
  clear an zn dv16
  by_cases hk:k=0 <;> rcases zl with zl|zl <;> omega
 have pos:16≤g:=by omega
 clear node sharp
 subst z
 rcases ht with ⟨a,b,c,d,e⟩|⟨k0,d,hv,hu,nn,fc⟩|⟨aw,uw,vw,xw⟩
 ·rcases c with c|c <;> omega
 ·have mm:2*D≥g-r-i:=by omega
  have st:3*w≤2*r-4*v+3*i:=by omega
  have lower:20*k+20*r+ -9*e+ -4*w+ -20*g+41*i+ -63*v+20*(2*D)≥4*r-9*e-3*i-31*v:=by
   clear * - mm st k0;omega
  by_cases hi:10≤r
  ·clear * - lower hi eu iv vn ii;omega
  clear * - k0 mm st er hi rn ii vn iv ve hv eu en dv16
  have cs:i=0∧v=0∨i=1∧v=0∨i=0∧v=1:=by omega
  rcases cs with ⟨hi,hv0⟩|⟨hi,hv0⟩|⟨hi,hv0⟩ <;> subst i <;> subst v <;> interval_cases r <;> omega
 ·have bd:2*g+a≤3*r+i-4*v:=by omega
  have lower:20*k+20*r+ -9*e+ -4*w+ -20*g+41*i+ -63*v+20*(2*D)≥14*r-8*g+6*a-9*e+11*i-23*v-40:=by
   clear * - lo aw so bn;omega
  by_cases h:14*r-8*g≥72
  ·clear * - lower h an eu iv ii;omega
  have gt:g=16∨g=32∨g=48:=by omega
  clear * - gt h en eu er iv ii vn ve lo aw uw vw xw so bn ord an
  rcases gt with t|t|t <;> subst g
  ·obtain ⟨h1,h2⟩:10≤r∧r≤14:=by omega
   by_cases rr:r=11
   ·subst r
    have ul:10≤u:=by omega
    have dl:10≤D+u:=by clear * - ul lo;omega
    have uw:21≤w∧w≤22:=by omega
    by_cases hi:i=0 <;> omega
   interval_cases r <;> by_cases hi:i=0 <;> omega
  ·obtain ⟨h1,h2⟩:21≤r∧r≤23:=by omega
   interval_cases r <;> by_cases hi:i=0 <;> omega
  ·obtain ⟨h1,h2⟩:31≤r∧r≤32:=by omega
   interval_cases r <;> by_cases hi:i=0 <;> omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTOneMove73

section ProofsRatioSlack71
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
open AlphaTerminalLog6430
theorem ratio_spare71 {i b v k r e w g a z u n D y:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (yl: -2*((e+u)%2) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D-8 ≤ y ∧ (g-2*e ≤ y ∨ 2*D-g+2*e ≤ y))
 (no:0<g → i≤e) :
 0 ≤ 4*k+r-e-w-2*g+12*i-4*b-8*v+2*y+2*spare71 i v r w g:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,parts⟩:=ft
 norm_num at parts gd zd ord
 rcases parts with ⟨zero,wi,neg,three,d⟩|⟨positive,eq,ve,pp⟩
 ·rw[spare71,if_pos zero]
  have re:0≤r-e:=by omega
  by_cases h:v=1
  ·specialize three h
   have hp:(e+u)%2=(k+w)%2:=by clear * - ord zd er;omega
   by_cases h0:w=0
   ·by_cases h2:k=2<;>omega
   omega
  have v0:v=0:=by omega
  have hp:(e+u)%2=(k+w)%2:=by clear * - ord zd er;omega
  clear * - v0 zero wi neg hp ii bi bn ki so re rn eu yl er
  by_cases high:0 < i
  ·omega
  have hi:i=0:=by omega
  subst i
  by_cases t:k≤1
  ·by_cases h:k≤0
   ·by_cases h1:w<0
    ·specialize neg h1;omega
    have kw:k=0∧w=0:=by omega
    omega
   have k1:k=1:=by omega
   subst k
   by_cases h1:w=1<;>omega
  omega
 have pos:0<g:=by omega
 have save:2*r-w+2*i-4*v≤spare71 i v r w g:=by
  rw[spare71,if_neg (ne_of_gt pos)];exact le_max_right _ _
 have small:=no pos
 rcases pp with ⟨gr,c,d,w1,w2⟩|⟨kr,gd1,vr,hu,hn,alt⟩|⟨wr,wl,ww,va⟩
 ·omega
 ·obtain ⟨nd,dy,ny'⟩:=ny hu hn pos
  have he0:e≤r:=by omega
  have kk:0≤k:=by omega
  by_cases hv:v=1
  ·specialize ve hv
   specialize vr hv
   by_cases hi:5≤k
   ·omega
   have kb:k≤4:=by omega
   interval_cases k <;> omega
  have h0:v=0:=by omega
  have rb:r≤3*k+3*i-b:=by omega
  rcases ny' with cut|cut
  ·by_cases hi:k=0
   ·by_cases hi2:i=0 <;> omega
   omega
  omega
 have re:0≤r-e:=by omega
 have lo':e+u=4*((e+u)/4)+(e+u)%2:=by clear * - tw;omega
 by_cases h:0 < i
 ·omega
 have hi:i=0:=by omega
 by_cases h:v=1
 ·specialize va h
  omega
 have hv:v=0:=by omega
 have hb:b=0:=by omega
 subst i v z b
 let δ:=2*k-w
 let h':=2*r-w
 have key:0≤δ∧0≤h'∧2*(e+u)=6*e+8*((r-e)/2)+δ-3*h':=by
  unfold δ h'
  clear * - er ord so bn wl
  omega
 have pe: e+4*((e+u)%2)≤a+2*δ+2*h':=by
  clear * - key en eu an lo'
  by_cases stop:3≤δ+h'
  ·omega
  interval_cases e <;> omega
 unfold δ h' at pe
 clear * - pe save wr yl
 omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRatioSlack71

section ProofsRoundToll71
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430 B6430Wall1R B6407NativePlace
theorem ratio_toll71 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {db dp dt b u n D y zh:ℤ} {big:Bool}
  (pr:TerminalPointRows kind s) (mv:TMove51 db dp dt kind s)
  (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (bz:kind=.zero → b=0) (dbn:0≤db)
  (tw:(s.finalSource+u)%4 ≤ 1) (yl: -2*((s.finalSource+u)%2) ≤ y)
  (ny:u=0 → 0<n → 0<s.secondNumerator → n-n%2 ≤ D ∧ D-8 ≤ y ∧
    (s.secondNumerator-2*s.finalSource ≤ y ∨ 2*D-s.secondNumerator+2*s.finalSource ≤ y))
  (no:0<s.secondNumerator → kind.lowAllowance≤s.finalSource)
  (mid:Middle69 kind.lowAllowance kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading)
  (strong:∀ c:ℤ, 4*c≤s.leading → 2*c≤s.middle+kind.lowAllowance →
    0<s.secondNumerator → 2*s.terminalDenominator+s.finalSource+kind.lowAllowance<2*s.secondNumerator+3*c →
    s.secondNumerator-s.firstDirection+(2*s.terminalDenominator+s.finalSource)<s.leading+2*s.secondNumerator →
    u=0 ∧ 0<n ∧ (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)≤n ∨
      2*s.secondNumerator+3*c-(2*s.terminalDenominator+s.finalSource)-kind.lowAllowance≤2*n))
  (zr:Z5.Round71 big (s.finalSource+u) (zh+(s.finalSource+u)))
  (sn:u=0 → 0<n → 0<s.secondNumerator → Z5.Round71 big (s.finalSource+n) (zh+s.finalSource)) :
  let k:=s.determinantRoot
  let e:=s.finalSource
  let r:=2*s.terminalDenominator+e
  let g:=s.secondNumerator
  let w:=g-s.firstDirection
  let i:=kind.lowAllowance
  let v:=kind.threeCredit
  (big=false → 106*db+62*dp-49*dt ≤ 38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y+15*zh) ∧
  (big=true → 908*db+481*dp+41*dt ≤ 359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y):=by
 have ki:=ft.st.k
 have si:=ft.st.so
 have rn:=ft.st.rn
 have ii:=ft.st.ii
 have an:=ft.an
 have ha:4*(0:ℤ)≤s.leading:=by clear * - an;omega
 have hk:2*(0:ℤ)≤s.determinantRoot+kind.lowAllowance:=by clear * - ki;omega
 have hw:3*(0:ℤ)≤2*s.determinantRoot-(s.secondNumerator-s.firstDirection)+
     3*kind.lowAllowance-b-4*kind.threeCredit:=by clear * - si;omega
 have hr:3*(0:ℤ)≤2*s.terminalDenominator+s.finalSource+kind.lowAllowance:=by clear * - rn ii;omega

 have site:s.secondNumerator=0 → kind.lowAllowance+kind.threeCredit>0 → s.finalSource=0:=by
  intro h hh
  have kn:kind.isNode=1:=by
   cases kind <;> simp [TerminalSiteKind.isNode,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit] at *
  have a:=pr.originY1 kn
  simpa [h] using a
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,B,m,raw⟩
 ·have cb:=pr.middle_lower
  have ne:=strong 0 ha (by clear * - cb;omega)
  constructor
  ·intro he
   subst big
   have p:=cost4round71 ft tw yl ny no (c:=0) (by clear * - ha;omega) (by decide)
     (by clear * - hk;omega) (by clear * - hw;omega) (by clear * - rn;omega) (.inl rfl) mid ne site zr sn
   clear * - p
   omega
  ·intro he
   subst big
   have p:=cost8round71 ft tw yl ny no (c:=0) (by clear * - ha;omega) (by decide)
     (by clear * - hk;omega) (by clear * - hw;omega) (by clear * - rn;omega) (.inl rfl) mid ne site zr sn
   clear * - p
   omega
 ·obtain ⟨k,r,w,e⟩:=raw.paid pr
  have ord:=ft.ord
  have zd:=ft.zd
  norm_num at ord zd
  have hu:u%8=0:=by clear * - ord k r w zd;omega
  have hd:=ft.lo
  have bi:=ft.st.bi
  have lo:=raw.low
  have three:=raw.three
  have gg:=raw.noG
  constructor
  ·intro he
   subst big
   simp [Z5.Round71] at zr
   clear * - hu hd k r w e gg lo three bi dbn an yl zr
   omega
  ·intro he
   clear * - hu hd k r w e gg lo three bi dbn an yl
   omega
 have so:=raw.so pr b ft.st.bi bz
 have ca:=raw.a
 have ck:=raw.det
 have cb:=raw.b
 have ch:=raw.pos
 have cr:3*dt≤2*s.terminalDenominator+s.finalSource:=by
  have a:=pr.first_factor
  have b1:=pr.first_source_simple
  have c:=pr.second_factor
  have cp:=pr.cross_polynomial_nonneg
  have q:=pr.D_eq
  have iv:=ft.st.iv
  have vn:=ft.st.vn
  by_contra! bad
  have ni:kind.lowAllowance=1:=by clear * - bad ca cb a b1 c cp q ii iv vn;omega
  have kn:kind.isNode=1:=raw.low.trans ni
  have fy:=pr.originY kn
  have sy:=pr.originY1 kn
  have low:=pr.cross_low
  have zn:=pr.second_denominator_nonneg
  have fd:=pr.first_denominator_nonneg
  clear * - bad ca cb a b1 c cp q ni fy sy low zn fd
  split_ifs at fy sy <;> omega
 have ne:=strong dt (by clear * - ca;omega) (by clear * - cb;omega)
 constructor
 ·intro he
  subst big
  have p:=cost4round71 ft tw yl ny no (c:=dt) ca (by clear * - ch;omega)
   ck (by clear * - so;omega) cr (.inr raw.three) mid ne site zr sn
  clear * - p
  omega
 ·intro he
  subst big
  have p:=cost8round71 ft tw yl ny no (c:=dt) ca (by clear * - ch;omega)
   ck (by clear * - so;omega) cr (.inr raw.three) mid ne site zr sn
  clear * - p
  omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRoundToll71

section ProofsTLongCaps69
set_option linter.all false
set_option Elab.async false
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
end ProofsTLongCaps69

section ProofsJetSimple73
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6444Field B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open B6430Wall1Hasse2 B6407ExteriorHasse
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section

/-- Multiplying the numerator by the high additive polynomial leaves a
remainder of low degree after the second Hasse operator is applied. -/
private theorem highRest73 (a κ h B P:K[X]) (T N:ℕ)
    (da:a.natDegree≤T) (dk:κ.natDegree≤0)
    (dh:h.derivative.natDegree≤0) (eh:(hasseDeriv 2 h).natDegree≤0)
    (db:B.natDegree≤N) (dp:P.natDegree≤N)
    (eq:op a κ (h*B+P)=0) (room:2*T+N<h.natDegree):op a κ B=0:=by
 let Q:=a^2*(hasseDeriv 2 h*B+h.derivative*B.derivative)+
  (a*a.derivative+κ*a^2)*h.derivative*B
 have e:h*op a κ B= -(Q+op a κ P):=by
  rw[op_add] at eq
  unfold Q
  unfold op at *
  rw[hasse2_mul,derivative_mul] at eq
  linear_combination eq
 have ad:a.derivative.natDegree≤T:=(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans da)
 have bd:B.derivative.natDegree≤N:=(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans db)
 have a2:=natDegree_pow_le_of_le 2 da
 have t1:(hasseDeriv 2 h*B+h.derivative*B.derivative).natDegree≤N:=by
  apply (natDegree_add_le _ _).trans
  apply max_le <;> apply natDegree_mul_le.trans <;> omega
 have t2:(a*a.derivative+κ*a^2).natDegree≤2*T:=by
  apply (natDegree_add_le _ _).trans
  apply max_le <;> apply natDegree_mul_le.trans <;> omega
 have tq:Q.natDegree≤2*T+N:=by
  unfold Q
  apply (natDegree_add_le _ _).trans
  refine max_le (natDegree_mul_le.trans (Nat.add_le_add a2 t1)) ?_
  have dx:((a*a.derivative+κ*a^2)*h.derivative).natDegree≤2*T:=natDegree_mul_le.trans (by omega)
  exact natDegree_mul_le.trans (Nat.add_le_add dx db)
 have du:(h*op a κ B).natDegree≤2*T+N:=by
  rw[e,natDegree_neg]
  exact (natDegree_add_le _ _).trans (max_le tq (op_degree a κ P T N da dk dp))
 by_contra nz
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at room;omega
 rw[natDegree_mul hn nz] at du
 omega

/-- A simple zero of J away from U forces a nonzero second Hasse term.
Scaling numerator and denominator by a common polynomial preserves vanishing. -/
private theorem simple73 {S:Source K} {P D:ℕ} {h l p:K[X]}
    (f:Frame S P D h l p) (x:L)
    (jx:(S.J.map jK).rootMultiplicity x=1) (ux:(S.U.map jK).eval x≠0)
    (a b κ:K[X]) (bn:b≠0) (div:S.J*b=S.U*a)
    (van:op a κ (S.e*b)=0):False:=by
 have scaled:op S.J κ (S.e*S.U)=0:=by
  refine (mul_eq_zero.mp (show b^3*op S.J κ (S.e*S.U)=0 from ?_)).resolve_left (pow_ne_zero _ bn)
  rw[←B6407ZeroMiddle.op_common_factor,mul_comm b S.J,div,
   show b*(S.e*S.U)=S.U*(S.e*b) by ring,B6407ZeroMiddle.op_common_factor,van,mul_zero]
 have nz:S.J.map jK≠0:=map_ne_zero f.jn
 have root:(S.J.map jK).eval x=0:=(rootMultiplicity_pos nz).mp (by omega)
 have en:(S.e.map jK).eval x≠0:=by
  intro z
  obtain ⟨u,v,w⟩:=f.red
  have wz:=congrArg (fun A:K[X] => (A.map jK).eval x) w
  simp[root,z] at wz
 have ev:=congrArg (fun A:K[X] => (A.map jK).eval x) scaled
 have dd:((S.J.map jK).derivative).eval x=0:=by
  unfold op at ev
  simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_zero,
   eval_add,eval_mul,eval_pow,eval_zero,root,mul_zero,zero_mul,zero_add,add_zero,zero_pow (by decide : 2≠0)] at ev
  rw[derivative_map]
  exact (sq_eq_zero_iff.mp ((mul_eq_zero.mp ev).resolve_right (mul_ne_zero en ux)))
 obtain ⟨q,eq⟩:=dvd_iff_isRoot.mpr (show IsRoot (S.J.map jK) x from root)
 have qx:q.eval x=0:=by rw[eq,derivative_mul] at dd;simpa using dd
 have two:2≤(S.J.map jK).rootMultiplicity x:=by
  apply (le_rootMultiplicity_iff nz).mpr
  obtain ⟨r,er⟩:=dvd_iff_isRoot.mpr (show IsRoot q x from qx)
  exact ⟨r,by rw[eq,er,pow_two,mul_assoc]⟩
 omega

private theorem drop73 {S:Source K} {a:K[X]}
    (f:Frame S 16 131072 (linear emb highPair69) (linear emb lowPair69) a)
    (x:L) (jx:(S.J.map jK).rootMultiplicity x=1) (ux:(S.U.map jK).eval x≠0)
    (mn:110000≤S.U.natDegree) (mx:S.U.natDegree≤120000)
    (b:K[X]) (db:b.natDegree≤(5*(S.U.natDegree/16)+11*S.e.natDegree)/6)
    (div:S.U∣S.J*b):b=0:=by
 by_contra bn
 obtain ⟨q,eq⟩:=div
 have qn:q≠0:=by
  intro z
  rw[z,mul_zero] at eq
  exact mul_ne_zero f.jn bn eq
 let H:=linear emb highPair69
 let lo:=linear emb lowPair69
 let κ:=C (lo.coeff 2 / lo.coeff 1)
 have lc:lo.coeff 1≠0:=by
  unfold lo
  rw[show (1:ℕ)=2^0 by rfl,coeff_linear]
  exact (_root_.map_ne_zero emb).mpr (by decide +kernel)
 have lh:hasseDeriv 2 lo=κ*lo.derivative:=by
  rw[hasseDeriv_linearized_eq_C lo (linear_shape emb lowPair69) 2 (by decide),
   ←hasseDeriv_one' lo,hasseDeriv_linearized_eq_C lo (linear_shape emb lowPair69) 1 (by decide)]
  unfold κ
  rw[←map_mul,div_mul_cancel₀ _ lc]
 have hu:hasseDeriv 2 S.U=κ*S.U.derivative:=by
  have ee:S.U=lo*(S.e^4)^4+(a^4)^4:=by
   rw[←pow_mul,←pow_mul]
   simpa only[f.len] using f.eu
  rw[ee,map_add,hasse2_mul,derivative_add,derivative_mul,lh,
   derivative_fourth,derivative_fourth,hasse2_fourth,hasse2_fourth]
  ring
 have dh:H.derivative.natDegree≤0:=by
  rw[←hasseDeriv_one' H]
  exact hasseDeriv_linearized_natDegree_le_zero H (linear_shape emb highPair69) 1 (by decide)
 have eh:(hasseDeriv 2 H).natDegree≤0:=
  hasseDeriv_linearized_natDegree_le_zero H (linear_shape emb highPair69) 2 (by decide)
 have hd:H.natDegree=131072:=linear_degree emb highPair69 17 (by decide) (by decide +kernel)
 have qeq:H*(S.e*b)+a*b=q*S.U:=by
  rw[←mul_assoc,←add_mul,show H*S.e+a=S.J from f.ej.symm,eq,mul_comm]
 have low:op q κ (H*(S.e*b)+a*b)=0:=by rw[qeq];exact op_aM _ _ _ hu
 let N:=S.U.natDegree/16+b.natDegree
 have top:S.U.natDegree=max (16*S.e.natDegree+8) (16*a.natDegree):=f.top
 have eb:(S.e*b).natDegree≤N:=natDegree_mul_le.trans (by unfold N;omega)
 have ab:(a*b).natDegree≤N:=natDegree_mul_le.trans (by unfold N;omega)
 have deg:=congrArg natDegree eq
 rw[natDegree_mul f.jn bn,natDegree_mul f.un qn,f.jd] at deg
 have room:2*q.natDegree+N<H.natDegree:=by unfold N;omega
 exact simple73 f x jx ux q b κ bn eq
  (highRest73 q κ H (S.e*b) (a*b) _ _ le_rfl (natDegree_C _).le dh eh eb ab low room)

/-- Only the range above the short cut needs the strengthened separation. -/
private theorem price73 {S:Source K} {a:K[X]}
    (f:Frame S 16 131072 (linear emb highPair69) (linear emb lowPair69) a)
    (sep:S.U.Separable)
    (x:L) (jx:(S.J.map jK).rootMultiplicity x=1) (ux:(S.U.map jK).eval x≠0)
    (mn:110000≤S.U.natDegree) (mx:S.U.natDegree≤120000) :
    Witness S ((2097152+130*S.U.natDegree+48*S.e.natDegree)/240):=by
 have hd:(linear emb highPair69).natDegree=131072:=
   linear_degree emb highPair69 17 (by decide) (by decide +kernel)
 have top:S.U.natDegree=max (16*S.e.natDegree+8) (16*a.natDegree):=f.top
 let y:=S.U.natDegree/16
 let d:=S.e.natDegree
 have few:max S.e.natDegree a.natDegree≤y:=by unfold y;omega
 let k₃:=(5*y+11*d)/6
 let M₃:=(131072+k₃+10*S.U.natDegree)/16
 have w₃:Witness S M₃:=by
  apply f.layer70 hd y (y+k₃-d) k₃ 10 16 M₃
  ·unfold d;omega
  ·unfold y;omega
  ·exact drop73 f x jx ux mn mx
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
 have room₄:M₂+k₄<S.U.natDegree:=by unfold M₂ k₄ k₂ y d;omega
 let M₄:=(131072+k₄+8*S.U.natDegree)/15
 have w₄:Witness S M₄:=by
  apply f.layer70 hd y (y+k₄-d) k₄ 8 15 M₄
  ·unfold d;omega
  ·unfold y;omega
  ·intro b db div
   exact remainder70 f sep w₂ (by omega : M₂+k₄<S.U.natDegree) db div
  ·exact few
  ·unfold M₄ k₄ y;omega
  ·decide
  ·decide
  ·unfold M₄;omega
  ·unfold k₄;omega
 obtain ⟨r,hr,g,gn,dg,atg⟩:=w₄
 refine ⟨r,hr,g,gn,dg.trans_le (Nat.mul_le_mul_right r ?_),atg⟩
 unfold M₄ k₄ y d;omega

variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem joint4Simple73 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^2)) (ed:B.den=e^(2^2))
  (num:2^2*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  110000≤(U.natDegree:ℤ) → (U.natDegree:ℤ)≤120000 →
  (∀x:L,ord x (ext (planeMap (A.secondG B)))=4→ ord x (ext (A.terminalY B))=1) ∨
   240*Mass (A.secondG B) U sites≤2097152+130*(U.natDegree:ℤ)+12*B.den.natDegree:=by
 intro U mn mx
 obtain ⟨S,a,f,js,us,dy,sep,dz,bound⟩:=prepareExact66 A B 2 J e jn en gd ed num sites lowPair69 highPair69 131072
  (by decide) (linear_degree emb lowPair69 3 (by decide) (by decide +kernel)) splitPair69
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=4*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 by_cases exact73:∀x:L,ord x (ext (planeMap (A.secondG B)))=4→ ord x (ext (A.terminalY B))=1
 ·exact .inl exact73
 right
 push Not at exact73
 obtain ⟨x,gx,ux⟩:=exact73
 have nz:ext (planeMap J)≠0:=(_root_.map_ne_zero ext).mpr
  ((_root_.map_ne_zero_iff planeMap (IsFractionRing.injective K[X] E)).mpr jn)
 have jx:(S.J.map jK).rootMultiplicity x=1:=by
  rw[gd,map_pow,map_pow,ord_pow x nz,extended_polynomial_order] at gx
  rw[js]
  norm_num at gx
  omega
 have ux0:(S.U.map jK).eval x≠0:=by
  have ys:U.Separable:=alphaY_separable (c:=C A.eta) B.coprime
  change ord x (ext (planeMap U))≠1 at ux
  rw[extended_polynomial_order] at ux
  have up:=rootMultiplicity_le_one_of_separable (ys.map (f:=jK)) x
  have ne:(U.map jK).eval x≠0:=by
   intro ze
   have hp:0<(U.map jK).rootMultiplicity x:=(rootMultiplicity_pos (ys.map (f:=jK)).ne_zero).mpr ze
   omega
  change S.U=C (A.gamma^4)*U at us
  rw[us,Polynomial.map_mul,map_C,eval_mul,eval_C]
  exact mul_ne_zero ((_root_.map_ne_zero jK).mpr (pow_ne_zero _ A.gamma_ne)) ne
 have mp:=bound _ (price73 f sep x jx ux0 (by omega) (by omega))
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end ProofsJetSimple73

section ProofsTModThree70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1Hasse2
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]
private lemma derivative_X_sub_C_pow_four_mul (x:F) (k:ℕ) (u:F[X]) :
  ((X-C x) ^ (4*k)*u).derivative=(X-C x) ^ (4*k)*u.derivative:=by
 rw[derivative_mul,derivative_pow]
 have h4:((4*k:ℕ):F[X])=0:=by
  rw[CharP.cast_eq_zero_iff F[X] 2]
  exact ⟨2*k,by ring⟩
 rw[map_natCast,h4,zero_mul,zero_mul,zero_mul,zero_add]
private lemma hasseDeriv_two_X_sub_C_pow_four_mul (x:F) (k:ℕ) (u:F[X]) :
  hasseDeriv 2 ((X-C x) ^ (4*k)*u)=(X-C x) ^ (4*k)*hasseDeriv 2 u:=by
 have h4:(X-C x) ^ (4*k)=((X-C x) ^ k) ^ (2 ^ 2):=by
  rw[← pow_mul]; congr 1; ring
 rw[hasseDeriv_mul]
 have hanti:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[hanti]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply]
 have hz1:hasseDeriv 1 ((X-C x) ^ (4*k))=0:=by
  rw[h4]; exact hasseDeriv_pow_two_pow_of_not_dvd 2 1 (by decide) _
 have hz2:hasseDeriv 2 ((X-C x) ^ (4*k))=0:=by
  rw[h4]; exact hasseDeriv_pow_two_pow_of_not_dvd 2 2 (by decide) _
 rw[hz1,hz2,zero_mul,zero_mul,add_zero,add_zero]
omit [CharP F 2] in
private lemma hasseDeriv_two_X_sub_C (x:F):hasseDeriv 2 (X-C x:F[X])=0:=by
 apply hasseDeriv_eq_zero_of_lt_natDegree
 rw[natDegree_X_sub_C]
 decide
omit [CharP F 2] in
private lemma hasseDeriv_two_X_sub_C_mul (x:F) (u:F[X]) :
  hasseDeriv 2 ((X-C x)*u)=u.derivative+(X-C x)*hasseDeriv 2 u:=by
 rw[hasseDeriv_mul]
 have hanti:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[hanti]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one,derivative_X_sub_C,one_mul,
  hasseDeriv_two_X_sub_C,zero_mul,zero_add,add_comm]
private lemma hasseDeriv_two_X_sub_C_sq (x:F):hasseDeriv 2 ((X-C x:F[X]) ^ 2)=1:=by
 have h:=hasseDeriv_sq_even 1 (X-C x:F[X])
 simpa only [mul_one,hasseDeriv_one,derivative_X_sub_C,one_pow] using h
private lemma hasseDeriv_two_X_sub_C_sq_mul (x:F) (u:F[X]) :
  hasseDeriv 2 ((X-C x) ^ 2*u)=u+(X-C x) ^ 2*hasseDeriv 2 u:=by
 rw[hasseDeriv_mul]
 have hanti:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[hanti]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one,hasseDeriv_two_X_sub_C_sq,one_mul]
 have hd:((X-C x:F[X]) ^ 2).derivative=0:=by
  rw[derivative_pow,derivative_X_sub_C,mul_one,map_natCast]
  have h2:((2:ℕ):F[X])=0:=CharP.cast_eq_zero F[X] 2
  rw[h2,zero_mul]
 rw[hd,zero_mul,zero_add,add_comm]
private lemma hasseDeriv_two_X_sub_C_cube_mul (x:F) (u:F[X]) :
  hasseDeriv 2 ((X-C x) ^ 3*u) =
   (X-C x)*u+(X-C x) ^ 2*u.derivative+(X-C x) ^ 3*hasseDeriv 2 u:=by
 have h3:(X-C x) ^ 3*u=(X-C x) ^ 2*((X-C x)*u):=by ring
 rw[h3,hasseDeriv_two_X_sub_C_sq_mul,hasseDeriv_two_X_sub_C_mul]
 ring
omit [CharP F 2] in
private lemma abs_sub_of_coprime (x:F) {P Q:F[X]} (Pn:P≠0) (Qn:Q≠0)
  (cop:IsCoprime P Q) :
  P.rootMultiplicity x=0∨Q.rootMultiplicity x=0:=by
 by_contra h
 push Not at h
 have hP:X-C x∣P:=by
  rw[← pow_one (X-C x),← le_rootMultiplicity_iff Pn]; omega
 have hQ:X-C x∣Q:=by
  rw[← pow_one (X-C x),← le_rootMultiplicity_iff Qn]; omega
 exact (irreducible_X_sub_C x).not_isUnit (cop.isUnit_of_dvd' hP hQ)
omit [CharP F 2] in
private lemma abs_b_eq_add (x:F) {P Q:F[X]} (Pn:P≠0) (Qn:Q≠0)
  (cop:IsCoprime P Q) :
  |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)| =
   (P.rootMultiplicity x:ℤ)+(Q.rootMultiplicity x:ℤ):=by
 rcases abs_sub_of_coprime x Pn Qn cop with h | h
 ·rw[h]; simp
 ·rw[h]; simp
private theorem cube_num70 (x:F) (J E P Q:F[X]) :
    (X-C x)^5 ∣ hasseRNum J E ((X-C x)^3*P) Q := by
 let t:F[X]:=X-C x
 have dp:(t^3*P).derivative=t^2*(P+t*P.derivative):=by
  have dx:t.derivative=1:=derivative_X_sub_C _
  have dz:(t^2).derivative=0:=by
   rw[pow_two, derivative_mul,dx,one_mul,mul_one,CharTwo.add_self_eq_zero]
  rw[pow_succ,mul_assoc,derivative_mul,dz,zero_mul,zero_add,derivative_mul,dx,one_mul]
 have hp:=hasseDeriv_two_X_sub_C_cube_mul x P
 have wp:hasseW (t^3*P) Q=t^2*(P*Q+t*(P*Q).derivative):=by
  rw[hasseW,mul_assoc]
  exact (show (t^3*(P*Q)).derivative=t^2*(P*Q+t*(P*Q).derivative) by
   rw[←mul_assoc,derivative_mul,dp,derivative_mul];ring)
 have tp:hasseT (t^3*P) Q=t*(P*Q+t*(P.derivative*Q+t*hasseT P Q)):=by
  change hasseDeriv 2 (t^3*P)=t*P+t^2*P.derivative+t^3*hasseDeriv 2 P at hp
  rw[hasseT,hp,hasseT];ring
 let L:=P*Q
 let U:=P.derivative*Q+t*hasseT P Q
 let V:=(P*Q).derivative
 let R:=J.derivative*P+J*P.derivative
 change t^5 ∣ hasseRNum J E (t^3*P) Q
 rw[hasseRNum,wp,tp,dp]
 refine ⟨hasseD 1 J E*(U*J*P+V*J*P+(L+t*V)*R)+hasseD 2 J E*(L+t*V)*J*P,?_⟩
 dsimp only[U,L,V,R]
 linear_combination t^4*hasseD 1 J E*J*P^2*Q*CharTwo.two_eq_zero (R:=F[X])

theorem hasse_h_mod_three70 (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q)
  (Rn:hasseR J E P Q≠0)
  (hJ:J.rootMultiplicity x=0)
  (h3:((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))%4=3) :
  -1≤ord x (hasseR J E P Q) - |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|:=by
 have hnum_ne:hasseRNum J E P Q≠0:=(hasseR_ne_zero_iff J E P Q Jn Pn).mp Rn
 have hord:ord x (hasseR J E P Q) =
   ((hasseRNum J E P Q).rootMultiplicity x:ℤ) -
    ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold hasseR
  rw[← map_mul,ord_fraction x hnum_ne (mul_ne_zero Jn Pn),
   rootMultiplicity_mul (mul_ne_zero Jn Pn)]
  push_cast; ring
 rw[hord,abs_b_eq_add x Pn Qn cop]
 let t:F[X]:=X-C x
 rcases abs_sub_of_coprime x Pn Qn cop with hp|hq
 ·let k:=Q.rootMultiplicity x/4
  have eq:Q.rootMultiplicity x=4*k+1:=by unfold k;omega
  obtain ⟨V,hV⟩:t^(4*k)∣Q:=(pow_dvd_pow _ (show 4*k≤Q.rootMultiplicity x by omega)).trans (pow_rootMultiplicity_dvd Q x)
  have b:t^(4*k)∣hasseRNum J E P Q:=by
   refine ⟨hasseRNum J E P V,?_⟩
   have dw:hasseW P Q=t^(4*k)*hasseW P V:=by
    rw[hasseW,hV,mul_left_comm];exact derivative_X_sub_C_pow_four_mul x k (P*V)
   have dt:hasseT P Q=t^(4*k)*hasseT P V:=by
    have h:hasseDeriv 2 (t^(4*k)*V)=t^(4*k)*hasseDeriv 2 V:=hasseDeriv_two_X_sub_C_pow_four_mul x k V
    rw[hasseT,hV,h,hasseT];ring
   rw[hasseRNum,dw,dt,hasseRNum];ring
  have hh:=(le_rootMultiplicity_iff hnum_ne).mpr b
  omega
 ·let k:=P.rootMultiplicity x/4
  have eq:P.rootMultiplicity x=4*k+3:=by unfold k;omega
  obtain ⟨U,hU⟩:t^(4*k+3)∣P:=by rw[←eq];exact pow_rootMultiplicity_dvd P x
  let V:=t^3*U
  have pe:P=t^(4*k)*V:=by rw[hU,pow_add,mul_assoc]
  have b:t^(4*k+4*k+5)∣hasseRNum J E P Q:=by
   have dw:hasseW P Q=t^(4*k)*hasseW V Q:=by
    rw[hasseW,pe,mul_assoc];exact derivative_X_sub_C_pow_four_mul x k (V*Q)
   have dt:hasseT P Q=t^(4*k)*hasseT V Q:=by
    have h:hasseDeriv 2 (t^(4*k)*V)=t^(4*k)*hasseDeriv 2 V:=hasseDeriv_two_X_sub_C_pow_four_mul x k V
    rw[hasseT,pe,h,hasseT];ring
   have d:P.derivative=t^(4*k)*V.derivative:=by rw[pe];exact derivative_X_sub_C_pow_four_mul x k V
   rw[pow_add,pow_add]
   apply dvd_trans (mul_dvd_mul (dvd_refl _) (show t^5∣hasseRNum J E V Q from cube_num70 x J E U Q))
   apply dvd_of_eq
   rw[hasseRNum,hasseRNum,dw,dt,d,pe]
   ring
  have hh:=(le_rootMultiplicity_iff hnum_ne).mpr b
  omega
/-- A simple zero of J forces two extra orders in the logarithmic
derivative when the signed order is divisible by four. Strip fourth powers
from P and Q before evaluating the numerator of the Hasse relation. -/
theorem flat_four71 (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (En:E≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q)
  (Wn:hasseW P Q≠0) (Rz:hasseR J E P Q=0)
  (hJ1:J.rootMultiplicity x=1) (hE0:E.rootMultiplicity x=0)
  (h4:4∣((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))) :
  2≤((hasseW P Q).rootMultiplicity x:ℤ) - |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|:=by
 have habs:=abs_b_eq_add x Pn Qn cop
 let μ:=J.rootMultiplicity x
 let p:=P.rootMultiplicity x
 let q:=Q.rootMultiplicity x
 have h4p:4∣p∧4∣q:=by
  rcases abs_sub_of_coprime x Pn Qn cop with hp0 | hq0
  ·refine ⟨by dsimp only[p]; rw[hp0]; exact dvd_zero 4, ?_⟩
   dsimp only[p,q] at hp0 ⊢
   omega
  ·refine ⟨?_,by dsimp only[q]; rw[hq0]; exact dvd_zero 4⟩
   dsimp only[p,q] at hq0 ⊢
   omega
 obtain ⟨kp,hkp⟩:=h4p.1
 obtain ⟨kq,hkq⟩:=h4p.2
 have nz:hasseRNum J E P Q=0:=by
  by_contra ne
  exact (hasseR_ne_zero_iff J E P Q Jn Pn).mpr ne Rz
 obtain ⟨U,pu,nu⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd P Pn x
 obtain ⟨V,qv,_⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q Qn x
 change P=(X-C x)^p*U at pu
 change Q=(X-C x)^q*V at qv
 rw[hkp] at pu
 rw[hkq] at qv
 let t:=X-C x
 have w:hasseW P Q=t^(p+q)*hasseW U V:=by
  rw[hasseW,derivative_mul,pu,qv,derivative_X_sub_C_pow_four_mul,derivative_X_sub_C_pow_four_mul,
    hkp,hkq,pow_add,hasseW,derivative_mul];unfold t;ring
 have ht:hasseT P Q=t^(p+q)*hasseT U V:=by
  rw[hasseT,pu,qv,hasseDeriv_two_X_sub_C_pow_four_mul,hasseDeriv_two_X_sub_C_pow_four_mul,
    hkp,hkq,pow_add,hasseT];unfold t;ring
 have fac:hasseRNum J E P Q=t^(p+q)*t^p*hasseRNum J E U V:=by
  rw[hasseRNum,ht,w,pu,derivative_X_sub_C_pow_four_mul,hkp,hasseRNum];unfold t;ring
 rw[fac] at nz
 have small:hasseRNum J E U V=0:=(mul_eq_zero.mp nz).resolve_left
  (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero x)) (pow_ne_zero _ (X_sub_C_ne_zero x)))
 obtain ⟨J₀,je,jn⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd J Jn x
 rw[hJ1,pow_one] at je
 have jz:J.eval x=0:=by rw[je];simp
 have j0:J₀.eval x≠0:=fun he=>jn (dvd_iff_isRoot.mpr he)
 have u0:U.eval x≠0:=fun he=>nu (dvd_iff_isRoot.mpr he)
 have e0:E.eval x≠0:=by
  intro h
  have a:1≤E.rootMultiplicity x:=(le_rootMultiplicity_iff En).mpr (by rw[pow_one];exact dvd_iff_isRoot.mpr h)
  omega
 have j1:J.derivative.eval x≠0:=by
  rw[je,derivative_mul,derivative_X_sub_C]
  simpa using j0
 have a:=congrArg (Polynomial.eval x) small
 simp only[hasseRNum,hasseD,hasseDeriv_one,eval_add,eval_mul,jz,zero_mul,mul_zero,add_zero,zero_add,eval_zero] at a
 have ev:(hasseW U V).eval x=0:=by
  by_contra h
  exact (mul_ne_zero (mul_ne_zero e0 j1) (mul_ne_zero h (mul_ne_zero j1 u0))) a
 have dv:t^(p+q+1)∣hasseW P Q:=by
  rw[w,pow_succ]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr ev)
 have lb:=(le_rootMultiplicity_iff Wn).mpr dv
 have even:=hasseW_even_mult x P Q Wn
 rw[habs]
 change 2≤_ - ((p:ℤ)+(q:ℤ))
 omega
end CharTwoHasse
end ProximityPrize.SubmissionBinaryLower.B6430Wall1Hasse2
end ProofsTModThree70
