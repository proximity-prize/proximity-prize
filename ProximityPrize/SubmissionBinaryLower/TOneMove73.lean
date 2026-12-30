import ProximityPrize.SubmissionBinaryLower.TMoveAt69
import ProximityPrize.SubmissionBinaryLower.RatioPoint69
import ProximityPrize.SubmissionBinaryLower.RoundCost71
import ProximityPrize.SubmissionBinaryLower.RatioStep70
import ProximityPrize.SubmissionBinaryLower.WallMass12868
import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.JointPair69
import ProximityPrize.SubmissionBinaryLower.TDich60
import ProximityPrize.SubmissionBinaryLower.TripleGate46
local notation "OB" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
section ProofsTOneMove73
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
def ICy:ueU:=⟨20,20,-9,-4,-20,41,-63,20,0⟩
theorem ST5 {j l:ℕ} (lj:l+3<=j) (h:l=1):
    ICy.AJK j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW
 simp only[ueU.value,ICy,zero_mul,add_zero]
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have AGd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)) gd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 subst l
 norm_num at ord cs ⊢
 clear lj gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .specialize node g0
  specialize WW g0
  subst g
  clear an zn AGd
  by_cases hk:k=0<;>rcases zl with zl|zl<;>lia
 have pos:16<=g:=by lia
 clear node WW
 subst z
 rcases ht with ⟨a,b,c,d,e⟩|⟨k0,d,hv,hu,nn,fc⟩|⟨aw,uw,vw,xw⟩
 .rcases c with c|c<;>lia
 .have mm:2*D>=g-r-i:=by lia
  have st:3*w<=2*r-4*v+3*i:=by lia
  have lower:20*k+20*r+ -9*e+ -4*w+ -20*g+41*i+ -63*v+20*(2*D)>=4*r-9*e-3*i-31*v:=by
   clear * - mm st k0;lia
  by_cases hi:10<=r
  .clear * - lower hi eu iv vn ii;lia
  clear * - k0 mm st er hi rn ii vn iv ve hv eu en AGd
  have cs:i=0/\v=0\/i=1/\v=0\/i=0/\v=1:=by lia
  rcases cs with ⟨hi,hv0⟩|⟨hi,hv0⟩|⟨hi,hv0⟩<;>subst i<;>subst v<;>interval_cases r<;>lia
 .have bd:2*g+a<=3*r+i-4*v:=by lia
  have lower:20*k+20*r+ -9*e+ -4*w+ -20*g+41*i+ -63*v+20*(2*D)>=14*r-8*g+6*a-9*e+11*i-23*v-40:=by
   clear * - lo aw so bn;lia
  by_cases h:14*r-8*g>=72
  .clear * - lower h an eu iv ii;lia
  have gt:g=16\/g=32\/g=48:=by lia
  clear * - gt h en eu er iv ii vn ve lo aw uw vw xw so bn ord an
  rcases gt with t|t|t<;>subst g
  .obtain ⟨h1,h2⟩:10<=r/\r<=14:=by lia
   by_cases rr:r=11
   .subst r
    have ul:10<=u:=by lia
    have dl:10<=D+u:=by clear * - ul lo;lia
    have uw:21<=w/\w<=22:=by lia
    by_cases hi:i=0<;>lia
   interval_cases r<;>by_cases hi:i=0<;>lia
  .obtain ⟨h1,h2⟩:21<=r/\r<=23:=by lia
   interval_cases r<;>by_cases hi:i=0<;>lia
  .obtain ⟨h1,h2⟩:31<=r/\r<=32:=by lia
   interval_cases r<;>by_cases hi:i=0<;>lia
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTOneMove73
section ProofsRatioSlack71
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
open ucl
theorem SiN {i b v k r e w g a z u n D y:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4<=1) (yl: -2*((e+u)%2)<=y)
 (ny:u=0 ->0<n ->0<g ->n-n%2<=D/\ D-8<=y/\ (g-2*e<=y \/2*D-g+2*e<=y))
 (no:0<g ->i<=e):
 0<=4*k+r-e-w-2*g+12*i-4*b-8*v+2*y+2*uhd i v r w g:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,parts⟩:=ft
 norm_num at parts gd zd ord
 rcases parts with ⟨zero,wi,neg,three,d⟩|⟨positive,eq,ve,pp⟩
 .rw[uhd,if_pos zero]
  have re:0<=r-e:=by lia
  by_cases h:v=1
  .specialize three h
   have hp:(e+u)%2=(k+w)%2:=by clear * - ord zd er;lia
   by_cases h0:w=0
   .by_cases h2:k=2<;>lia
   lia
  have v0:v=0:=by lia
  have hp:(e+u)%2=(k+w)%2:=by clear * - ord zd er;lia
  clear * - v0 zero wi neg hp ii bi bn ki so re rn eu yl er
  by_cases high:0< i
  .lia
  have hi:i=0:=by lia
  subst i
  by_cases t:k<=1
  .by_cases h:k<=0
   .by_cases h1:w<0
    .specialize neg h1;lia
    have kw:k=0/\w=0:=by lia
    lia
   have k1:k=1:=by lia
   subst k
   by_cases h1:w=1<;>lia
  lia
 have pos:0<g:=by lia
 have save:2*r-w+2*i-4*v<=uhd i v r w g:=by
  rw[uhd,if_neg (ne_of_gt pos)];exact le_max_right _ _
 have small:=no pos
 rcases pp with ⟨gr,c,d,w1,w2⟩|⟨kr,gd1,vr,hu,hn,alt⟩|⟨wr,wl,ww,va⟩
 .lia
 .obtain ⟨nd,dy,ny'⟩:=ny hu hn pos
  have he0:e<=r:=by lia
  have kk:0<=k:=by lia
  by_cases hv:v=1
  .specialize ve hv
   specialize vr hv
   by_cases hi:5<=k
   .lia
   have kb:k<=4:=by lia
   interval_cases k<;>lia
  have h0:v=0:=by lia
  have rb:r<=3*k+3*i-b:=by lia
  rcases ny' with MG|MG
  .by_cases hi:k=0
   .by_cases hi2:i=0<;>lia
   lia
  lia
 have re:0<=r-e:=by lia
 have lo':e+u=4*((e+u)/4)+(e+u)%2:=by clear * - tw;lia
 by_cases h:0< i
 .lia
 have hi:i=0:=by lia
 by_cases h:v=1
 .specialize va h
  lia
 have hv:v=0:=by lia
 have hb:b=0:=by lia
 subst i v z b
 let δ:=2*k-w
 let h':=2*r-w
 have key:0<=δ/\0<=h'/\2*(e+u)=6*e+8*((r-e)/2)+δ-3*h':=by
  unfold δ h'
  clear * - er ord so bn wl
  lia
 have pe:e+4*((e+u)%2)<=a+2*δ+2*h':=by
  clear * - key en eu an lo'
  by_cases stop:3<=δ+h'
  .lia
  interval_cases e<;>lia
 unfold δ h' at pe
 clear * - pe save wr yl
 lia
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRatioSlack71
section ProofsRoundToll71
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ
theorem SiP {kind:ZR} {s:lI} {db dp dt b u n D y zh:ℤ} {Qm:Bool}
  (pr:AIk kind s) (mv:ukf db dp dt kind s)
  (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.tE
    (2*s.Xq+s.RE) s.RE (s.Np-s.W4)
    s.Np s.leading s.kU u n D)
  (bz:kind=.zero ->b=0) (dbn:0<=db)
  (tw:(s.RE+u)%4<=1) (yl: -2*((s.RE+u)%2)<=y)
  (ny:u=0 ->0<n ->0<s.Np ->n-n%2<=D/\ D-8<=y/\
    (s.Np-2*s.RE<=y \/2*D-s.Np+2*s.RE<=y))
  (no:0<s.Np ->kind.lowAllowance<=s.RE)
  (mid:AZh kind.lowAllowance kind.threeCredit s.tE
    (2*s.Xq+s.RE) s.RE (s.Np-s.W4)
    s.Np s.leading)
  (AA0:∀ c:ℤ,4*c<=s.leading ->2*c<=s.middle+kind.lowAllowance ->
    0<s.Np ->2*s.Xq+s.RE+kind.lowAllowance<2*s.Np+3*c ->
    s.Np-s.W4+(2*s.Xq+s.RE)<s.leading+2*s.Np ->
    u=0/\ 0<n/\ (s.leading+2*s.Np-(s.Np-s.W4)-
      (2*s.Xq+s.RE)<=n \/
      2*s.Np+3*c-(2*s.Xq+s.RE)-kind.lowAllowance<=2*n))
  (zr:Z5.usl Qm (s.RE+u) (zh+(s.RE+u)))
  (sn:u=0 ->0<n ->0<s.Np ->Z5.usl Qm (s.RE+n) (zh+s.RE)):
  let k:=s.tE
  let e:=s.RE
  let r:=2*s.Xq+e
  let g:=s.Np
  let w:=g-s.W4
  let i:=kind.lowAllowance
  let v:=kind.threeCredit
  (Qm=false ->106*db+62*dp-49*dt<=38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y+15*zh)/\
  (Qm=true ->908*db+481*dp+41*dt<=359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y):=by
 have ki:=ft.st.k
 have si:=ft.st.so
 have rn:=ft.st.rn
 have ii:=ft.st.ii
 have an:=ft.an
 have ha:4*(0:ℤ)<=s.leading:=OB an
 have hk:2*(0:ℤ)<=s.tE+kind.lowAllowance:=OB ki
 have hw:3*(0:ℤ)<=2*s.tE-(s.Np-s.W4)+
     3*kind.lowAllowance-b-4*kind.threeCredit:=OB si
 have hr:3*(0:ℤ)<=2*s.Xq+s.RE+kind.lowAllowance:=by clear * - rn ii;omega
 have site:s.Np=0 ->kind.lowAllowance+kind.threeCredit>0 ->s.RE=0:=by
  intro h hh
  have kn:kind.isNode=1:=by
   cases kind<;>simp [ZR.isNode,ZR.lowAllowance,ZR.threeCredit] at*
  have a:=pr.BO2 kn
  simpa [h] using a
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .have cb:=pr.Avg
  have ne:=AA0 0 ha (OB cb)
  constructor
  .intro he
   subst Qm
   have p:=MwK ft tw yl ny no (c:=0) (OB ha) (by decide)
     (OB hk) (OB hw) (OB rn) (.inl rfl) mid ne site zr sn
   clear * - p
   omega
  .intro he
   subst Qm
   have p:=MwL ft tw yl ny no (c:=0) (OB ha) (by decide)
     (OB hk) (OB hw) (OB rn) (.inl rfl) mid ne site zr sn
   clear * - p
   omega
 .obtain ⟨k,r,w,e⟩:=raw.RA pr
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
  .intro he
   subst Qm
   simp [Z5.usl] at zr
   clear * - hu hd k r w e gg lo three bi dbn an yl zr
   omega
  .intro he
   clear * - hu hd k r w e gg lo three bi dbn an yl
   omega
 have so:=raw.so pr b ft.st.bi bz
 have ca:=raw.a
 have ck:=raw.det
 have cb:=raw.b
 have ch:=raw.pos
 have cr:3*dt<=2*s.Xq+s.RE:=by
  have a:=pr.A0I
  have b1:=pr.A1c
  have c:=pr.Zd
  have cp:=pr.A1b
  have q:=pr.AmH
  have iv:=ft.st.iv
  have vn:=ft.st.vn
  by_contra! KG
  have ni:kind.lowAllowance=1:=by clear * - KG ca cb a b1 c cp q ii iv vn;omega
  have kn:kind.isNode=1:=raw.low.trans ni
  have fy:=pr.D1V kn
  have sy:=pr.BO2 kn
  have low:=pr.DZf
  have zn:=pr.BFv
  have fd:=pr.AmB
  clear * - KG ca cb a b1 c cp q ni fy sy low zn fd
  split_ifs at fy sy<;>omega
 have ne:=AA0 dt (OB ca) (OB cb)
 constructor
 .intro he
  subst Qm
  have p:=MwK ft tw yl ny no (c:=dt) ca (OB ch)
   ck (OB so) cr (.inr raw.three) mid ne site zr sn
  clear * - p
  omega
 .intro he
  subst Qm
  have p:=MwL ft tw yl ny no (c:=dt) ca (OB ch)
   ck (OB so) cr (.inr raw.three) mid ne site zr sn
  clear * - p
  omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRoundToll71
section ProofsTLongCaps69
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 1000000
set_option maxRecDepth 22000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
open ucw
local notation "emb" => (algebraMap BF64 K)
theorem ICW (input:AaX A r) (j:ℕ)
  (J e:K[X]) (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j)):
  2*(2:ℚ)^j<=LV (SV A B r):=by
 have hj:=A.EOb B input.bn input.width j J e lB Zm
 obtain ⟨lo,hi,ld,_,eq⟩:=EOd j hj
 have de:=A.u0d B j J e lB Zm lo hi ld eq
 have low:2*2^j<=(ACN (C A.eta) B.num B.den).natDegree:=by rw[de];exact le_max_of_le_left (Nat.le_add_right _ _)
 rw[<-umx (A:=A) (B:=B) (r:=r)]
 exact_mod_cast low
theorem Rr0 (input:AaX A r) (j:ℕ) (hj:7<=j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j)) (S:Finset L):
  let y:=LV (SV A B r)
  let mass:ℚ:=ucG.AM7 (A.WT B) (ACN (C A.eta) B.num B.den) S
  (256<=y/\ y<=3840/\ 2*mass<=y+44) \/4096<=y:=by
 let JJ:=J^(2^(j-7))
 let ee:=e^(2^(j-7))
 have jj:JJ≠0:=pow_ne_zero _ Jn
 have ne:ee≠0:=pow_ne_zero _ en
 have gd:A.WT B=JJ^(2^7):=by
  dsimp only[JJ];rw[<-pow_mul,<-pow_add,Nat.sub_add_cancel hj];exact lB
 have ed:B.den=ee^(2^7):=by
  dsimp only[ee];rw[<-pow_mul,<-pow_add,Nat.sub_add_cancel hj];exact Zm
 have num:2^7*JJ.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gd,natDegree_pow] at d
  exact d
 let yd:ℤ:=(ACN (C A.eta) B.num B.den).natDegree
 let M:=ucG.AM7 (A.WT B) (ACN (C A.eta) B.num B.den) S
 have bound:=(ucG.usJ A B 7 JJ ee jj ne gd ed num S).BKU (by decide)
 dsimp only
 rw[<-umx (A:=A) (B:=B) (r:=r)]
 obtain ⟨S0,p0,f,dy,_,_⟩:=ucG.BK6 A B 7 JJ ee jj ne gd ed num ∅ AHr AG6 4096
  (by decide) (udv emb AHr 8 (by decide) (by decide+kernel)) C6x
 change S0.U.natDegree=(ACN (C A.eta) B.num B.den).natDegree at dy
 have top:S0.U.natDegree=max (512*S0.e.natDegree+256) (512*p0.natDegree):=f.top
 have O1:(ACN (C A.eta) B.num B.den).natDegree=256 \/512<=(ACN (C A.eta) B.num B.den).natDegree:=by
  clear * - top dy
  by_cases hi:0<S0.e.natDegree
  .right;omega
  by_cases hp:0<p0.natDegree
  .right;omega
  left;omega
 rcases bound with ⟨a,b,c,d⟩|⟨a,b,c⟩|⟨a,_,_⟩|a
 .left;clear * - a b c d O1;norm_cast;omega
 .left;clear * - a b c;norm_cast;omega
 .right;exact_mod_cast a
 .right;clear * - a;norm_cast;omega
theorem Rr1 (input:AaX A r) (j:ℕ) (hj:8<=j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j)) (S:Finset L):
  let y:=LV (SV A B r)
  let mass:ℚ:=ucG.AM7 (A.WT B) (ACN (C A.eta) B.num B.den) S
  (512<=y/\ y<=3584/\ 3*mass<=y) \/4096<=y:=by
 let JJ:=J^(2^(j-8))
 let ee:=e^(2^(j-8))
 have jj:JJ≠0:=pow_ne_zero _ Jn
 have ne:ee≠0:=pow_ne_zero _ en
 have gd:A.WT B=JJ^(2^8):=by
  dsimp only[JJ];rw[<-pow_mul,<-pow_add,Nat.sub_add_cancel hj];exact lB
 have ed:B.den=ee^(2^8):=by
  dsimp only[ee];rw[<-pow_mul,<-pow_add,Nat.sub_add_cancel hj];exact Zm
 have num:2^8*JJ.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gd,natDegree_pow] at d
  exact d
 let yd:ℤ:=(ACN (C A.eta) B.num B.den).natDegree
 let M:=ucG.AM7 (A.WT B) (ACN (C A.eta) B.num B.den) S
 have bound:=(ucG.usJ A B 8 JJ ee jj ne gd ed num S).Ctp (by decide)
 dsimp only
 rw[<-umx (A:=A) (B:=B) (r:=r)]
 rcases bound with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,_,_⟩|a
 .left;norm_cast;omega
 .left;norm_cast;omega
 .left;norm_cast;omega
 .left;norm_cast;omega
 .left;norm_cast;omega
 .right;norm_cast;omega
 .right;norm_cast;omega
theorem MwZ (input:AaX A r) (j:ℕ) (hj:9<=j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j)) (S:Finset L):
  let y:=LV (SV A B r)
  let mass:ℚ:=ucG.AM7 (A.WT B) (ACN (C A.eta) B.num B.den) S
  (y=1024/\ mass<=1) \/(2048<=y/\ y<=3072/\ 4*mass<=y) \/4096<=y:=by
 let JJ:=J^(2^(j-9))
 let ee:=e^(2^(j-9))
 have jj:JJ≠0:=pow_ne_zero _ Jn
 have ne:ee≠0:=pow_ne_zero _ en
 have gd:A.WT B=JJ^(2^9):=by
  dsimp only[JJ];rw[<-pow_mul,<-pow_add,Nat.sub_add_cancel hj];exact lB
 have ed:B.den=ee^(2^9):=by
  dsimp only[ee];rw[<-pow_mul,<-pow_add,Nat.sub_add_cancel hj];exact Zm
 have num:2^9*JJ.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gd,natDegree_pow] at d
  exact d
 let yd:ℤ:=(ACN (C A.eta) B.num B.den).natDegree
 let M:=ucG.AM7 (A.WT B) (ACN (C A.eta) B.num B.den) S
 have bound:=(ucG.usJ A B 9 JJ ee jj ne gd ed num S).CZx (by decide)
 dsimp only
 rw[<-umx (A:=A) (B:=B) (r:=r)]
 rcases bound with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,_⟩|a
 .left;exact_mod_cast And.intro a b
 .right;left;clear * - a b;norm_cast;omega
 .right;left;clear * - a b;norm_cast;omega
 .right;right;exact_mod_cast a.ge
 .right;right;clear * - a;norm_cast;omega
theorem Rrx (input:AaX A r) (j:ℕ) (hj:10<=j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j)) (S:Finset L):
  let y:=LV (SV A B r)
  let mass:ℚ:=ucG.AM7 (A.WT B) (ACN (C A.eta) B.num B.den) S
  (y=2048/\ mass<=1) \/4096<=y:=by
 let JJ:=J^(2^(j-10))
 let ee:=e^(2^(j-10))
 have jj:JJ≠0:=pow_ne_zero _ Jn
 have ne:ee≠0:=pow_ne_zero _ en
 have gd:A.WT B=JJ^(2^10):=by
  dsimp only[JJ];rw[<-pow_mul,<-pow_add,Nat.sub_add_cancel hj];exact lB
 have ed:B.den=ee^(2^10):=by
  dsimp only[ee];rw[<-pow_mul,<-pow_add,Nat.sub_add_cancel hj];exact Zm
 have num:2^10*JJ.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gd,natDegree_pow] at d
  exact d
 let yd:ℤ:=(ACN (C A.eta) B.num B.den).natDegree
 let M:=ucG.AM7 (A.WT B) (ACN (C A.eta) B.num B.den) S
 have bound:=(ucG.usJ A B 10 JJ ee jj ne gd ed num S).DcC (by decide)
 dsimp only
 rw[<-umx (A:=A) (B:=B) (r:=r)]
 rcases bound with ⟨a,_,b⟩|a
 .left;exact_mod_cast And.intro a b
 .right;exact_mod_cast a
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongCaps69
section ProofsJetSimple73
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw ubl ubY ucB ubQ ube
open ufC udk
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] LY
noncomputable section
private theorem K6 (a κ h B P:K[X]) (T N:ℕ)
    (da:a.natDegree<=T) (dk:κ.natDegree<=0)
    (dh:h.derivative.natDegree<=0) (eh:(hasseDeriv 2 h).natDegree<=0)
    (db:B.natDegree<=N) (dp:P.natDegree<=N)
    (eq:op a κ (h*B+P)=0) (vK:2*T+N<h.natDegree):op a κ B=0:=by
 let Q:=a^2*(hasseDeriv 2 h*B+h.derivative*B.derivative)+
  (a*a.derivative+κ*a^2)*h.derivative*B
 have e:h*op a κ B= -(Q+op a κ P):=by
  rw[op_add] at eq
  unfold Q
  unfold op at*
  rw[unR,derivative_mul] at eq
  linear_combination eq
 have ad:a.derivative.natDegree<=T:=(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans da)
 have bd:B.derivative.natDegree<=N:=(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans db)
 have a2:=natDegree_pow_le_of_le 2 da
 have t1:(hasseDeriv 2 h*B+h.derivative*B.derivative).natDegree<=N:=by
  apply (natDegree_add_le _ _).trans
  apply max_le<;>apply natDegree_mul_le.trans<;>omega
 have t2:(a*a.derivative+κ*a^2).natDegree<=2*T:=by
  apply (natDegree_add_le _ _).trans
  apply max_le<;>apply natDegree_mul_le.trans<;>omega
 have tq:Q.natDegree<=2*T+N:=by
  unfold Q
  apply (natDegree_add_le _ _).trans
  refine max_le (natDegree_mul_le.trans (Nat.add_le_add a2 t1)) ?_
  have dx:((a*a.derivative+κ*a^2)*h.derivative).natDegree<=2*T:=natDegree_mul_le.trans (by omega)
  exact natDegree_mul_le.trans (Nat.add_le_add dx db)
 have du:(h*op a κ B).natDegree<=2*T+N:=by
  rw[e,natDegree_neg]
  exact (natDegree_add_le _ _).trans (max_le tq (EqB a κ P T N da dk dp))
 by_contra nz
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at vK;omega
 rw[natDegree_mul hn nz] at du
 omega
private theorem K3 {S:Source K} {P D:ℕ} {h l p:K[X]}
    (f:Frame S P D h l p) (x:L)
    (jx:(S.J.map jK).rootMultiplicity x=1) (ux:(S.U.map jK).eval x≠0)
    (a b κ:K[X]) (bn:b≠0) (div:S.J*b=S.U*a)
    (van:op a κ (S.e*b)=0):False:=by
 have CML:op S.J κ (S.e*S.U)=0:=by
  refine (mul_eq_zero.mp (show b^3*op S.J κ (S.e*S.U)=0 from ?_)).resolve_left (pow_ne_zero _ bn)
  rw[<-ujV.u0w,mul_comm b S.J,div,
   show b*(S.e*S.U)=S.U*(S.e*b) by ring,ujV.u0w,van,mul_zero]
 have nz:S.J.map jK≠0:=map_ne_zero f.jn
 have root:(S.J.map jK).eval x=0:=(rootMultiplicity_pos nz).mp (by omega)
 have en:(S.e.map jK).eval x≠0:=by
  intro z
  obtain ⟨u,v,w⟩:=f.red
  have wz:=congrArg (fun A:K[X]=>(A.map jK).eval x) w
  simp[root,z] at wz
 have ev:=congrArg (fun A:K[X]=>(A.map jK).eval x) CML
 have dd:((S.J.map jK).derivative).eval x=0:=by
  unfold op at ev
  simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_zero,
   eval_add,eval_mul,eval_pow,eval_zero,root,mul_zero,zero_mul,zero_add,add_zero,zero_pow (by decide:2≠0)] at ev
  rw[derivative_map]
  exact (sq_eq_zero_iff.mp ((mul_eq_zero.mp ev).resolve_right (mul_ne_zero en ux)))
 obtain ⟨q,eq⟩:=dvd_iff_isRoot.mpr (show IsRoot (S.J.map jK) x from root)
 have qx:q.eval x=0:=by rw[eq,derivative_mul] at dd;simpa using dd
 have two:2<=(S.J.map jK).rootMultiplicity x:=by
  apply (le_rootMultiplicity_iff nz).mpr
  obtain ⟨r,er⟩:=dvd_iff_isRoot.mpr (show IsRoot q x from qx)
  exact ⟨r,by rw[eq,er,pow_two,mul_assoc]⟩
 omega
private theorem K2 {S:Source K} {a:K[X]}
    (f:Frame S 16 131072 (linear emb uth) (linear emb uvw) a)
    (x:L) (jx:(S.J.map jK).rootMultiplicity x=1) (ux:(S.U.map jK).eval x≠0)
    (mn:110000<=S.U.natDegree) (mx:S.U.natDegree<=120000)
    (b:K[X]) (db:b.natDegree<=(5*(S.U.natDegree/16)+11*S.e.natDegree)/6)
    (div:S.U∣S.J*b):b=0:=by
 by_contra bn
 obtain ⟨q,eq⟩:=div
 have qn:q≠0:=by
  intro z
  rw[z,mul_zero] at eq
  exact mul_ne_zero f.jn bn eq
 let H:=linear emb uth
 let lo:=linear emb uvw
 let κ:=C (lo.coeff 2/lo.coeff 1)
 have lc:lo.coeff 1≠0:=by
  unfold lo
  rw[show (1:ℕ)=2^0 by rfl,uek]
  exact (_root_.map_ne_zero emb).mpr (by decide+kernel)
 have lh:hasseDeriv 2 lo=κ*lo.derivative:=by
  rw[u7Q lo (usv emb uvw) 2 (by decide),
   <-hasseDeriv_one' lo,u7Q lo (usv emb uvw) 1 (by decide)]
  unfold κ
  rw[<-map_mul,div_mul_cancel₀ _ lc]
 have hu:hasseDeriv 2 S.U=κ*S.U.derivative:=by
  have ee:S.U=lo*(S.e^4)^4+(a^4)^4:=by
   rw[<-pow_mul,<-pow_mul]
   simpa only[f.len] using f.eu
  rw[ee,map_add,unR,derivative_add,derivative_mul,lh,
   ufG,ufG,uku,uku]
  ring
 have dh:H.derivative.natDegree<=0:=by
  rw[<-hasseDeriv_one' H]
  exact u2G H (usv emb uth) 1 (by decide)
 have eh:(hasseDeriv 2 H).natDegree<=0:=
  u2G H (usv emb uth) 2 (by decide)
 have hd:H.natDegree=131072:=udv emb uth 17 (by decide) (by decide+kernel)
 have qeq:H*(S.e*b)+a*b=q*S.U:=by
  rw[<-mul_assoc,<-add_mul,show H*S.e+a=S.J from f.ej.symm,eq,mul_comm]
 have low:op q κ (H*(S.e*b)+a*b)=0:=by rw[qeq];exact Cyi _ _ _ hu
 let N:=S.U.natDegree/16+b.natDegree
 have top:S.U.natDegree=max (16*S.e.natDegree+8) (16*a.natDegree):=f.top
 have eb:(S.e*b).natDegree<=N:=natDegree_mul_le.trans (by unfold N;omega)
 have ab:(a*b).natDegree<=N:=natDegree_mul_le.trans (by unfold N;omega)
 have deg:=congrArg natDegree eq
 rw[natDegree_mul f.jn bn,natDegree_mul f.un qn,f.jd] at deg
 have vK:2*q.natDegree+N<H.natDegree:=by unfold N;omega
 exact K3 f x jx ux q b κ bn eq
  (K6 q κ H (S.e*b) (a*b) _ _ le_rfl (natDegree_C _).le dh eh eb ab low vK)
private theorem K5 {S:Source K} {a:K[X]}
    (f:Frame S 16 131072 (linear emb uth) (linear emb uvw) a)
    (sep:S.U.Separable)
    (x:L) (jx:(S.J.map jK).rootMultiplicity x=1) (ux:(S.U.map jK).eval x≠0)
    (mn:110000<=S.U.natDegree) (mx:S.U.natDegree<=120000):
    Witness S ((2097152+130*S.U.natDegree+48*S.e.natDegree)/240):=by
 have hd:(linear emb uth).natDegree=131072:=
   udv emb uth 17 (by decide) (by decide+kernel)
 have top:S.U.natDegree=max (16*S.e.natDegree+8) (16*a.natDegree):=f.top
 let y:=S.U.natDegree/16
 let d:=S.e.natDegree
 have few:max S.e.natDegree a.natDegree<=y:=by unfold y;omega
 let DJc:=(5*y+11*d)/6
 let DcY:=(131072+DJc+10*S.U.natDegree)/16
 have Cfy:Witness S DcY:=by
  apply f.u7a hd y (y+DJc-d) DJc 10 16 DcY
  .unfold d;omega
  .unfold y;omega
  .exact K2 f x jx ux mn mx
  .exact few
  .unfold DcY DJc y;omega
  .decide
  .decide
  .unfold DcY;omega
  .unfold DJc;omega
 let k₂:=(6*y+10*d)/4
 let BDx:=(131072+k₂+9*S.U.natDegree)/16
 have vK:DcY+k₂<S.U.natDegree:=by
  unfold DcY DJc k₂ y
  omega
 have CFP:Witness S BDx:=by
  apply f.u7a hd y (y+k₂-d) k₂ 9 16 BDx
  .unfold d;omega
  .unfold y;omega
  .intro b db div
   exact EgI f sep Cfy vK db div
  .exact few
  .unfold BDx k₂ y;omega
  .decide
  .decide
  .unfold BDx;omega
  .unfold k₂;omega
 let Cmh:=2*y+3*d
 have K7:BDx+Cmh<S.U.natDegree:=by unfold BDx Cmh k₂ y d;omega
 let D3v:=(131072+Cmh+8*S.U.natDegree)/15
 have Ctw:Witness S D3v:=by
  apply f.u7a hd y (y+Cmh-d) Cmh 8 15 D3v
  .unfold d;omega
  .unfold y;omega
  .intro b db div
   exact EgI f sep CFP (by omega:BDx+Cmh<S.U.natDegree) db div
  .exact few
  .unfold D3v Cmh y;omega
  .decide
  .decide
  .unfold D3v;omega
  .unfold Cmh;omega
 obtain ⟨r,hr,g,gn,dg,atg⟩:=Ctw
 refine ⟨r,hr,g,gn,dg.trans_le (Nat.mul_le_mul_right r ?_),atg⟩
 unfold D3v Cmh y d;omega
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
theorem SNT (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.WT B=J^(2^2)) (ed:B.den=e^(2^2))
  (num:2^2*J.natDegree=524288+B.den.natDegree)
  (ON:Finset L):
  let U:=ACN (C A.eta) B.num B.den
  110000<=(U.natDegree:ℤ) ->(U.natDegree:ℤ)<=120000 ->
  (∀x:L,ord x (ext (KT (A.WT B)))=4->ord x (ext (A.AHp B))=1) \/
   240*AM7 (A.WT B) U ON<=2097152+130*(U.natDegree:ℤ)+12*B.den.natDegree:=by
 intro U mn mx
 obtain ⟨S,a,f,js,us,dy,sep,dz,bound⟩:=GBI A B 2 J e jn en gd ed num ON uvw uth 131072
  (by decide) (udv emb uvw 3 (by decide) (by decide+kernel)) M5j
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=4*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->AM7 (A.WT B) U ON<=(M:ℤ) at bound
 by_cases exact73:∀x:L,ord x (ext (KT (A.WT B)))=4->ord x (ext (A.AHp B))=1
 .exact .inl exact73
 right
 push Not at exact73
 obtain ⟨x,gx,ux⟩:=exact73
 have nz:ext (KT J)≠0:=(_root_.map_ne_zero ext).mpr
  ((_root_.map_ne_zero_iff KT (IsFractionRing.injective K[X] E)).mpr jn)
 have jx:(S.J.map jK).rootMultiplicity x=1:=by
  rw[gd,map_pow,map_pow,Vj x nz,ucj] at gx
  rw[js]
  norm_num at gx
  omega
 have ux0:(S.U.map jK).eval x≠0:=by
  have ys:U.Separable:=uic (c:=C A.eta) B.coprime
  change ord x (ext (KT U))≠1 at ux
  rw[ucj] at ux
  have up:=rootMultiplicity_le_one_of_separable (ys.map (f:=jK)) x
  have ne:(U.map jK).eval x≠0:=by
   intro ze
   have hp:0<(U.map jK).rootMultiplicity x:=(rootMultiplicity_pos (ys.map (f:=jK)).ne_zero).mpr ze
   omega
  change S.U=C (A.gamma^4)*U at us
  rw[us,Polynomial.map_mul,map_C,eval_mul,eval_C]
  exact mul_ne_zero ((_root_.map_ne_zero jK).mpr (pow_ne_zero _ A.AoP)) ne
 have mp:=bound _ (K5 f sep x jx ux0 (by omega) (by omega))
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucG
end ProofsJetSimple73
section ProofsTModThree70
namespace ProximityPrize.SubmissionBinaryLower.ufC
open Polynomial ubl ubY ucB ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]
private lemma uvl (x:F) (k:ℕ) (u:F[X]):
  ((X-C x) ^ (4*k)*u).derivative=(X-C x) ^ (4*k)*u.derivative:=by
 rw[derivative_mul,derivative_pow]
 have h4:((4*k:ℕ):F[X])=0:=by
  rw[CharP.cast_eq_zero_iff F[X] 2]
  exact ⟨2*k,by ring⟩
 rw[map_natCast,h4,zero_mul,zero_mul,zero_mul,zero_add]
private lemma uyw (x:F) (k:ℕ) (u:F[X]):
  hasseDeriv 2 ((X-C x) ^ (4*k)*u)=(X-C x) ^ (4*k)*hasseDeriv 2 u:=by
 have h4:(X-C x) ^ (4*k)=((X-C x) ^ k) ^ (2 ^ 2):=by
  rw[<-pow_mul];congr 1;ring
 rw[hasseDeriv_mul]
 have D2w:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[D2w]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply]
 have hz1:hasseDeriv 1 ((X-C x) ^ (4*k))=0:=by
  rw[h4];exact unl 2 1 (by decide) _
 have hz2:hasseDeriv 2 ((X-C x) ^ (4*k))=0:=by
  rw[h4];exact unl 2 2 (by decide) _
 rw[hz1,hz2,zero_mul,zero_mul,add_zero,add_zero]
omit [CharP F 2] in
private lemma Jol (x:F):hasseDeriv 2 (X-C x:F[X])=0:=by
 apply hasseDeriv_eq_zero_of_lt_natDegree
 rw[natDegree_X_sub_C]
 decide
omit [CharP F 2] in
private lemma G2h (x:F) (u:F[X]):
  hasseDeriv 2 ((X-C x)*u)=u.derivative+(X-C x)*hasseDeriv 2 u:=by
 rw[hasseDeriv_mul]
 have D2w:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[D2w]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one,derivative_X_sub_C,one_mul,
  Jol,zero_mul,zero_add,add_comm]
private lemma Jon (x:F):hasseDeriv 2 ((X-C x:F[X]) ^ 2)=1:=by
 have h:=uw0 1 (X-C x:F[X])
 simpa only [mul_one,hasseDeriv_one,derivative_X_sub_C,one_pow] using h
private lemma IBr (x:F) (u:F[X]):
  hasseDeriv 2 ((X-C x) ^ 2*u)=u+(X-C x) ^ 2*hasseDeriv 2 u:=by
 rw[hasseDeriv_mul]
 have D2w:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[D2w]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one,Jon,one_mul]
 have hd:((X-C x:F[X]) ^ 2).derivative=0:=by
  rw[derivative_pow,derivative_X_sub_C,mul_one,map_natCast]
  have h2:((2:ℕ):F[X])=0:=CharP.cast_eq_zero F[X] 2
  rw[h2,zero_mul]
 rw[hd,zero_mul,zero_add,add_comm]
private lemma Jom (x:F) (u:F[X]):
  hasseDeriv 2 ((X-C x) ^ 3*u)=
   (X-C x)*u+(X-C x) ^ 2*u.derivative+(X-C x) ^ 3*hasseDeriv 2 u:=by
 have h3:(X-C x) ^ 3*u=(X-C x) ^ 2*((X-C x)*u):=by ring
 rw[h3,IBr,G2h]
 ring
omit [CharP F 2] in
private lemma uxa (x:F) {P Q:F[X]} (Pn:P≠0) (Qn:Q≠0)
  (WU:IsCoprime P Q):
  P.rootMultiplicity x=0\/Q.rootMultiplicity x=0:=by
 by_contra h
 push Not at h
 have hP:X-C x∣P:=by
  rw[<-pow_one (X-C x),<-le_rootMultiplicity_iff Pn];lia
 have hQ:X-C x∣Q:=by
  rw[<-pow_one (X-C x),<-le_rootMultiplicity_iff Qn];lia
 exact (irreducible_X_sub_C x).not_isUnit (WU.isUnit_of_dvd' hP hQ)
omit [CharP F 2] in
private lemma u1c (x:F) {P Q:F[X]} (Pn:P≠0) (Qn:Q≠0)
  (WU:IsCoprime P Q):
  |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)| =
   (P.rootMultiplicity x:ℤ)+(Q.rootMultiplicity x:ℤ):=by
 rcases uxa x Pn Qn WU with h | h
 .rw[h];simp
 .rw[h];simp
private theorem K4 (x:F) (J E P Q:F[X]):
    (X-C x)^5∣A4D J E ((X-C x)^3*P) Q:=by
 let t:F[X]:=X-C x
 have dp:(t^3*P).derivative=t^2*(P+t*P.derivative):=by
  have dx:t.derivative=1:=derivative_X_sub_C _
  have dz:(t^2).derivative=0:=by
   rw[pow_two,derivative_mul,dx,one_mul,mul_one,CharTwo.add_self_eq_zero]
  rw[pow_succ,mul_assoc,derivative_mul,dz,zero_mul,zero_add,derivative_mul,dx,one_mul]
 have hp:=Jom x P
 have wp:AlQ (t^3*P) Q=t^2*(P*Q+t*(P*Q).derivative):=by
  rw[AlQ,mul_assoc]
  exact (show (t^3*(P*Q)).derivative=t^2*(P*Q+t*(P*Q).derivative) by
   rw[<-mul_assoc,derivative_mul,dp,derivative_mul];ring)
 have tp:BO7 (t^3*P) Q=t*(P*Q+t*(P.derivative*Q+t*BO7 P Q)):=by
  change hasseDeriv 2 (t^3*P)=t*P+t^2*P.derivative+t^3*hasseDeriv 2 P at hp
  rw[BO7,hp,BO7];ring
 let L:=P*Q
 let U:=P.derivative*Q+t*BO7 P Q
 let V:=(P*Q).derivative
 let R:=J.derivative*P+J*P.derivative
 change t^5∣A4D J E (t^3*P) Q
 rw[A4D,wp,tp,dp]
 refine ⟨AFK 1 J E*(U*J*P+V*J*P+(L+t*V)*R)+AFK 2 J E*(L+t*V)*J*P,?_⟩
 dsimp only[U,L,V,R]
 linear_combination t^4*AFK 1 J E*J*P^2*Q*CharTwo.two_eq_zero (R:=F[X])
theorem M78 (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (WU:IsCoprime P Q)
  (Rn:Axb J E P Q≠0)
  (hJ:J.rootMultiplicity x=0)
  (h3:((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))%4=3):
  -1<=ord x (Axb J E P Q) - |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|:=by
 have CRT:A4D J E P Q≠0:=(uw1 J E P Q Jn Pn).mp Rn
 have AdN:ord x (Axb J E P Q)=
   ((A4D J E P Q).rootMultiplicity x:ℤ) -
    ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold Axb
  rw[<-map_mul,uo4 x CRT (mul_ne_zero Jn Pn),
   rootMultiplicity_mul (mul_ne_zero Jn Pn)]
  push_cast;ring
 rw[AdN,u1c x Pn Qn WU]
 let t:F[X]:=X-C x
 rcases uxa x Pn Qn WU with hp|hq
 .let k:=Q.rootMultiplicity x/4
  have eq:Q.rootMultiplicity x=4*k+1:=by unfold k;omega
  obtain ⟨V,hV⟩:t^(4*k)∣Q:=(pow_dvd_pow _ (show 4*k<=Q.rootMultiplicity x by omega)).trans (pow_rootMultiplicity_dvd Q x)
  have b:t^(4*k)∣A4D J E P Q:=by
   refine ⟨A4D J E P V,?_⟩
   have dw:AlQ P Q=t^(4*k)*AlQ P V:=by
    rw[AlQ,hV,mul_left_comm];exact uvl x k (P*V)
   have dt:BO7 P Q=t^(4*k)*BO7 P V:=by
    have h:hasseDeriv 2 (t^(4*k)*V)=t^(4*k)*hasseDeriv 2 V:=uyw x k V
    rw[BO7,hV,h,BO7];ring
   rw[A4D,dw,dt,A4D];ring
  have hh:=(le_rootMultiplicity_iff CRT).mpr b
  omega
 .let k:=P.rootMultiplicity x/4
  have eq:P.rootMultiplicity x=4*k+3:=by unfold k;omega
  obtain ⟨U,hU⟩:t^(4*k+3)∣P:=by rw[<-eq];exact pow_rootMultiplicity_dvd P x
  let V:=t^3*U
  have pe:P=t^(4*k)*V:=by rw[hU,pow_add,mul_assoc]
  have b:t^(4*k+4*k+5)∣A4D J E P Q:=by
   have dw:AlQ P Q=t^(4*k)*AlQ V Q:=by
    rw[AlQ,pe,mul_assoc];exact uvl x k (V*Q)
   have dt:BO7 P Q=t^(4*k)*BO7 V Q:=by
    have h:hasseDeriv 2 (t^(4*k)*V)=t^(4*k)*hasseDeriv 2 V:=uyw x k V
    rw[BO7,pe,h,BO7];ring
   have d:P.derivative=t^(4*k)*V.derivative:=by rw[pe];exact uvl x k V
   rw[pow_add,pow_add]
   apply dvd_trans (mul_dvd_mul (dvd_refl _) (show t^5∣A4D J E V Q from K4 x J E U Q))
   apply dvd_of_eq
   rw[A4D,A4D,dw,dt,d,pe]
   ring
  have hh:=(le_rootMultiplicity_iff CRT).mpr b
  omega
theorem M7f (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (En:E≠0) (Pn:P≠0) (Qn:Q≠0) (WU:IsCoprime P Q)
  (Wn:AlQ P Q≠0) (Rz:Axb J E P Q=0)
  (hJ1:J.rootMultiplicity x=1) (hE0:E.rootMultiplicity x=0)
  (h4:4∣((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))):
  2<=((AlQ P Q).rootMultiplicity x:ℤ) - |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|:=by
 have C9h:=u1c x Pn Qn WU
 let μ:=J.rootMultiplicity x
 let p:=P.rootMultiplicity x
 let q:=Q.rootMultiplicity x
 have h4p:4∣p/\4∣q:=by
  rcases uxa x Pn Qn WU with hp0 | hq0
  .refine ⟨by dsimp only[p];rw[hp0];exact dvd_zero 4,?_⟩
   dsimp only[p,q] at hp0 ⊢
   omega
  .refine ⟨?_,by dsimp only[q];rw[hq0];exact dvd_zero 4⟩
   dsimp only[p,q] at hq0 ⊢
   omega
 obtain ⟨kp,hkp⟩:=h4p.1
 obtain ⟨kq,hkq⟩:=h4p.2
 have nz:A4D J E P Q=0:=by
  by_contra ne
  exact (uw1 J E P Q Jn Pn).mpr ne Rz
 obtain ⟨U,pu,nu⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd P Pn x
 obtain ⟨V,qv,_⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q Qn x
 change P=(X-C x)^p*U at pu
 change Q=(X-C x)^q*V at qv
 rw[hkp] at pu
 rw[hkq] at qv
 let t:=X-C x
 have w:AlQ P Q=t^(p+q)*AlQ U V:=by
  rw[AlQ,derivative_mul,pu,qv,uvl,uvl,
    hkp,hkq,pow_add,AlQ,derivative_mul];unfold t;ring
 have ht:BO7 P Q=t^(p+q)*BO7 U V:=by
  rw[BO7,pu,qv,uyw,uyw,
    hkp,hkq,pow_add,BO7];unfold t;ring
 have fac:A4D J E P Q=t^(p+q)*t^p*A4D J E U V:=by
  rw[A4D,ht,w,pu,uvl,hkp,A4D];unfold t;ring
 rw[fac] at nz
 have small:A4D J E U V=0:=(mul_eq_zero.mp nz).resolve_left
  (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero x)) (pow_ne_zero _ (X_sub_C_ne_zero x)))
 obtain ⟨AQ5,je,jn⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd J Jn x
 rw[hJ1,pow_one] at je
 have jz:J.eval x=0:=by rw[je];simp
 have j0:AQ5.eval x≠0:=fun he=>jn (dvd_iff_isRoot.mpr he)
 have u0:U.eval x≠0:=fun he=>nu (dvd_iff_isRoot.mpr he)
 have e0:E.eval x≠0:=by
  intro h
  have a:1<=E.rootMultiplicity x:=(le_rootMultiplicity_iff En).mpr (by rw[pow_one];exact dvd_iff_isRoot.mpr h)
  omega
 have j1:J.derivative.eval x≠0:=by
  rw[je,derivative_mul,derivative_X_sub_C]
  simpa using j0
 have a:=congrArg (Polynomial.eval x) small
 simp only[A4D,AFK,hasseDeriv_one,eval_add,eval_mul,jz,zero_mul,mul_zero,add_zero,zero_add,eval_zero] at a
 have ev:(AlQ U V).eval x=0:=by
  by_contra h
  exact (mul_ne_zero (mul_ne_zero e0 j1) (mul_ne_zero h (mul_ne_zero j1 u0))) a
 have dv:t^(p+q+1)∣AlQ P Q:=by
  rw[w,pow_succ]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr ev)
 have lb:=(le_rootMultiplicity_iff Wn).mpr dv
 have even:=G2i x P Q Wn
 rw[C9h]
 change 2<=_ -((p:ℤ)+(q:ℤ))
 omega
end CharTwoHasse
end ProximityPrize.SubmissionBinaryLower.ufC
end ProofsTModThree70
