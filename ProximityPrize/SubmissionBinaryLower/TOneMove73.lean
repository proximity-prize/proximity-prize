import ProximityPrize.SubmissionBinaryLower.TMoveAt69
import ProximityPrize.SubmissionBinaryLower.RatioPoint69
import ProximityPrize.SubmissionBinaryLower.RoundCost71
import ProximityPrize.SubmissionBinaryLower.RatioStep70
import ProximityPrize.SubmissionBinaryLower.WallMass12868
import ProximityPrize.SubmissionBinaryLower.JointPair69
set_option Elab.async false
set_option linter.all false
section ProofsTOneMove73
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
def eg7:Kc:=⟨20,20,-9,-4,-20,41,-63,20,0⟩
lemma l7y{j l:ℕ}(Q:l+3<=j)(h:l=1):
    eg7.Tt j l:=by
 refine⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D N q m
 simp only[Kc.value,eg7,zero_mul,add_zero]
 obtain⟨y,an,zn,gd,zd,ord,lo,x⟩:=N
 have p:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)) gd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=y
 subst l
 norm_num at ord x ⊢
 clear Q gd zd
 rcases x with ⟨C,wi,zero,z3,A⟩|⟨ge,zz,M,O⟩
 ·specialize q C
  specialize m C
  subst g
  clear an zn p
  by_cases hk:k=0<;>rcases A with A|A<;>lia
 have R:16<=g:=by lia
 clear q m
 subst z
 rcases O with ⟨a,b,c,d,e⟩|⟨H,d,P,hu,nn,F⟩|⟨B,J,T,U⟩
 ·rcases c with c|c<;>lia
 ·have I:2*D>=g-r-i:=by lia
  have y:3*w<=2*r-4*v+3*i:=by lia
  have f:20*k+20*r+ -9*e+ -4*w+ -20*g+41*i+ -63*v+20*(2*D)>=4*r-9*e-3*i-31*v:=by
   clear*-I y H;lia
  by_cases o:10<=r
  ·clear*-f o eu iv vn ii;lia
  clear*-H I y er o rn ii vn iv M P eu en p
  have x:i=0/\v=0\/i=1/\v=0\/i=0/\v=1:=by lia
  rcases x with ⟨o,s⟩|⟨o,s⟩|⟨o,s⟩<;>subst i<;>subst v<;>interval_cases r<;>lia
 ·have V:2*g+a<=3*r+i-4*v:=by lia
  have f:20*k+20*r+ -9*e+ -4*w+ -20*g+41*i+ -63*v+20*(2*D)>=14*r-8*g+6*a-9*e+11*i-23*v-40:=by
   clear*-lo B so bn;lia
  by_cases h:14*r-8*g>=72
  ·clear*-f h an eu iv ii;lia
  have G:g=16\/g=32\/g=48:=by lia
  clear*-G h en eu er iv ii vn M lo B J T U so bn ord an
  rcases G with t|t|t<;>subst g
  ·obtain⟨h1,h2⟩:10<=r/\r<=14:=by lia
   by_cases rr:r=11
   ·subst r
    have S:10<=u:=by lia
    have W:10<=D+u:=by clear*-S lo;lia
    have J:21<=w/\w<=22:=by lia
    by_cases o:i=0<;>lia
   interval_cases r<;>by_cases o:i=0<;>lia
  ·obtain⟨h1,h2⟩:21<=r/\r<=23:=by lia
   interval_cases r<;>by_cases o:i=0<;>lia
  ·obtain⟨h1,h2⟩:31<=r/\r<=32:=by lia
   interval_cases r<;>by_cases o:i=0<;>lia
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTOneMove73
section ProofsRatioSlack71
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
open ucl
lemma miY{i b v k r e w g a z u n D y:ℤ}
 (Q:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4<=1)(O: -2*((e+u)%2)<=y)
 (ny:u=0->0<n->0<g->n-n%2<=D/\D-8<=y/\(g-2*e<=y\/2*D-g+2*e<=y))
 (F:0<g->i<=e):
 0<=4*k+r-e-w-2*g+12*i-4*b-8*v+2*y+2*Oy i v r w g:=by
 obtain⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,parts⟩:=Q
 norm_num at parts gd zd ord
 rcases parts with ⟨zero,wi,o,j,d⟩|⟨m,eq,ve,pp⟩
 ·rw[Oy,if_pos zero]
  have M:0<=r-e:=by lia
  by_cases h:v=1
  ·specialize j h
   have I:(e+u)%2=(k+w)%2:=by clear*-ord zd er;lia
   by_cases S:w=0
   ·by_cases h2:k=2<;>lia
   lia
  have v0:v=0:=by lia
  have I:(e+u)%2=(k+w)%2:=by clear*-ord zd er;lia
  clear*-v0 zero wi o I ii bi bn ki so M rn eu O er
  by_cases H:0 < i
  ·lia
  have s:i=0:=by lia
  subst i
  by_cases t:k<=1
  ·by_cases h:k<=0
   ·by_cases G:w<0
    ·specialize o G;lia
    have kw:k=0/\w=0:=by lia
    lia
   have k1:k=1:=by lia
   subst k
   by_cases G:w=1<;>lia
  lia
 have f:0<g:=by lia
 have p:2*r-w+2*i-4*v<=Oy i v r w g:=by
  rw[Oy,if_neg (ne_of_gt f)];exact le_max_right _ _
 have C:=F f
 rcases pp with ⟨gr,c,d,w1,w2⟩|⟨kr,R,vr,W,V,P⟩|⟨wr,wl,ww,va⟩
 ·lia
 ·obtain⟨nd,dy,ny'⟩:=ny W V f
  have T:e<=r:=by lia
  have kk:0<=k:=by lia
  by_cases x:v=1
  ·specialize ve x
   specialize vr x
   by_cases s:5<=k
   ·lia
   have kb:k<=4:=by lia
   interval_cases k<;>lia
  have S:v=0:=by lia
  have rb:r<=3*k+3*i-b:=by lia
  rcases ny' with q|q
  ·by_cases s:k=0
   ·by_cases U:i=0<;>lia
   lia
  lia
 have M:0<=r-e:=by lia
 have B:e+u=4*((e+u)/4)+(e+u)%2:=by clear*-tw;lia
 by_cases h:0 < i
 ·lia
 have s:i=0:=by lia
 by_cases h:v=1
 ·specialize va h
  lia
 have x:v=0:=by lia
 have hb:b=0:=by lia
 subst i v z b
 let δ:=2*k-w
 let l:=2*r-w
 have A:0<=δ/\0<=l/\2*(e+u)=6*e+8*((r-e)/2)+δ-3*l:=by
  unfold δ l
  clear*-er ord so bn wl
  lia
 have J:e+4*((e+u)%2)<=a+2*δ+2*l:=by
  clear*-A en eu an B
  by_cases N:3<=δ+l
  ·lia
  interval_cases e<;>lia
 unfold δ l at J
 clear*-J p wr O
 lia
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRatioSlack71
section ProofsRoundToll71
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh jZ ubQ
lemma mi5{d:oY}{s:TerminalPointNumbers}{db S dt b u n D y zh:ℤ}{EV:Bool}
  (l:aaH d s)(mv:ukf db S dt d s)
  (j:Frame 5 0 d.qW b d.RO s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (bz:d=.zero->b=0)(I:0<=db)
  (R:(s.finalSource+u)%4<=1)(z: -2*((s.finalSource+u)%2)<=y)
  (P:u=0->0<n->0<s.secondNumerator->n-n%2<=D/\D-8<=y /\
    (s.secondNumerator-2*s.finalSource<=y\/2*D-s.secondNumerator+2*s.finalSource<=y))
  (O:0<s.secondNumerator->d.qW<=s.finalSource)
  (x:ads d.qW d.RO s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading)
  (t:∀ c:ℤ,4*c<=s.leading->2*c<=s.middle+d.qW ->
    0<s.secondNumerator->2*s.terminalDenominator+s.finalSource+d.qW<2*s.secondNumerator+3*c ->
    s.secondNumerator-s.firstDirection+(2*s.terminalDenominator+s.finalSource)<s.leading+2*s.secondNumerator ->
    u=0/\0<n/\(s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)<=n \/
      2*s.secondNumerator+3*c-(2*s.terminalDenominator+s.finalSource)-d.qW<=2*n))
  (A:Z5.usl EV (s.finalSource+u) (zh+(s.finalSource+u)))
  (Q:u=0->0<n->0<s.secondNumerator->Z5.usl EV (s.finalSource+n) (zh+s.finalSource)):
  let k:=s.determinantRoot
  let e:=s.finalSource
  let r:=2*s.terminalDenominator+e
  let g:=s.secondNumerator
  let w:=g-s.firstDirection
  let i:=d.qW
  let v:=d.RO
  (EV=false->106*db+62*S-49*dt<=38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y+15*zh) /\
  (EV=true->908*db+481*S+41*dt<=359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y):=by
 have ki:=j.st.k
 have si:=j.st.so
 have rn:=j.st.rn
 have ii:=j.st.ii
 have an:=j.an
 have T:4*(0:ℤ)<=s.leading:=by clear*-an;omega
 have hk:2*(0:ℤ)<=s.determinantRoot+d.qW:=by clear*-ki;omega
 have hw:3*(0:ℤ)<=2*s.determinantRoot-(s.secondNumerator-s.firstDirection)+
     3*d.qW-b-4*d.RO:=by clear*-si;omega
 have hr:3*(0:ℤ)<=2*s.terminalDenominator+s.finalSource+d.qW:=by clear*-rn ii;omega
 have o:s.secondNumerator=0->d.qW+d.RO>0->s.finalSource=0:=by
  intro h hh
  have N:d.isNode=1:=by
   cases d<;>simp[oY.isNode,oY.qW,oY.RO] at *
  have a:=l.originY1 N
  simpa [h] using a
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,f⟩|⟨rfl,rfl,B,m,f⟩
 ·have H:=l.middle_lower
  have M:=t 0 T (by clear*-H;omega)
  constructor
  ·intro J
   subst EV
   have p:=hHQ j R z P O (c:=0) (by clear*-T;omega) (by decide)
     (by clear*-hk;omega) (by clear*-hw;omega) (by clear*-rn;omega) (.inl rfl) x M o A Q
   clear*-p
   omega
  ·intro J
   subst EV
   have p:=hHR j R z P O (c:=0) (by clear*-T;omega) (by decide)
     (by clear*-hk;omega) (by clear*-hw;omega) (by clear*-rn;omega) (.inl rfl) x M o A Q
   clear*-p
   omega
 ·obtain⟨k,r,w,e⟩:=f.paid l
  have ord:=j.ord
  have zd:=j.zd
  norm_num at ord zd
  have hu:u%8=0:=by clear*-ord k r w zd;omega
  have hd:=j.lo
  have bi:=j.st.bi
  have lo:=f.low
  have three:=f.three
  have gg:=f.noG
  constructor
  ·intro J
   subst EV
   simp[Z5.usl] at A
   clear*-hu hd k r w e gg lo three bi I an z A
   omega
  ·intro J
   clear*-hu hd k r w e gg lo three bi I an z
   omega
 have so:=f.so l b j.st.bi bz
 have G:=f.a
 have W:=f.det
 have H:=f.b
 have V:=f.pos
 have cr:3*dt<=2*s.terminalDenominator+s.finalSource:=by
  have a:=l.first_factor
  have U:=l.first_source_simple
  have c:=l.second_factor
  have F:=l.cross_polynomial_nonneg
  have q:=l.D_eq
  have iv:=j.st.iv
  have vn:=j.st.vn
  by_contra! C
  have ni:d.qW=1:=by clear*-C G H a U c F q ii iv vn;omega
  have N:d.isNode=1:=f.low.trans ni
  have fy:=l.originY N
  have sy:=l.originY1 N
  have low:=l.cross_low
  have zn:=l.second_denominator_nonneg
  have fd:=l.first_denominator_nonneg
  clear*-C G H a U c F q ni fy sy low zn fd
  split_ifs at fy sy<;>omega
 have M:=t dt (by clear*-G;omega) (by clear*-H;omega)
 constructor
 ·intro J
  subst EV
  have p:=hHQ j R z P O (c:=dt) G (by clear*-V;omega)
   W (by clear*-so;omega) cr (.inr f.three) x M o A Q
  clear*-p
  omega
 ·intro J
  subst EV
  have p:=hHR j R z P O (c:=dt) G (by clear*-V;omega)
   W (by clear*-so;omega) cr (.inr f.three) x M o A Q
  clear*-p
  omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRoundToll71
section ProofsTLongCaps69
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
section
open jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1000000
set_option maxRecDepth 22000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
open Fq
local notation "emb" => (algebraMap BF64 K)
lemma egE(a:aeF A r)(j:ℕ)
  (J e:K[X])(c:A.tA B=J^(2^j))(b:B.den=e^(2^j)):
  2*(2:ℚ)^j<=jH (pU A B r):=by
 have g:=A.co3 B a.bn a.width j J e c b
 obtain⟨lo,hi,ld,_,eq⟩:=cpa j g
 have f:=A.u0d B j J e c b lo hi ld eq
 have d:2*2^j<=(Kr (C A.eta) B.num B.den).natDegree:=by rw[f];exact le_max_of_le_left (Nat.le_add_right _ _)
 rw[<-umx (A:=A) (B:=B) (r:=r)]
 exact_mod_cast d
lemma ltn(g:aeF A r)(j:ℕ)(t:7<=j)
  (J e:K[X])(w:J≠0)(x:e≠0)
  (n:A.tA B=J^(2^j))(l:B.den=e^(2^j))(S:Finset L):
  let y:=jH (pU A B r)
  let o:ℚ:=DE.Sw (A.tA B) (Kr (C A.eta) B.num B.den) S
  (256<=y/\y<=3840/\2*o<=y+44)\/4096<=y:=by
 let k:=J^(2^(j-7))
 let m:=e^(2^(j-7))
 have u:k≠0:=pow_ne_zero _ w
 have v:m≠0:=pow_ne_zero _ x
 have q:A.tA B=k^(2^7):=by
  dsimp only[k];rw[<-pow_mul,<-pow_add,Nat.sub_add_cancel t];exact n
 have s:B.den=m^(2^7):=by
  dsimp only[m];rw[<-pow_mul,<-pow_add,Nat.sub_add_cancel t];exact l
 have num:2^7*k.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B g.bn g.width).2
  rw[q,natDegree_pow] at d
  exact d
 let G:ℤ:=(Kr (C A.eta) B.num B.den).natDegree
 let M:=DE.Sw (A.tA B) (Kr (C A.eta) B.num B.den) S
 have h:=(DE.usJ A B 7 k m u v q s num S).p128 (by decide)
 dsimp only
 rw[<-umx (A:=A) (B:=B) (r:=r)]
 obtain⟨S0,p0,f,dy,_,_⟩:=DE.am9 A B 7 k m u v q s num ∅ Qm Os 4096
  (by decide) (Kt emb Qm 8 (by decide) (by decide+kernel)) aRl
 change S0.U.natDegree=(Kr (C A.eta) B.num B.den).natDegree at dy
 have top:S0.U.natDegree=max (512*S0.e.natDegree+256) (512*p0.natDegree):=f.top
 have p:(Kr (C A.eta) B.num B.den).natDegree=256\/512<=(Kr (C A.eta) B.num B.den).natDegree:=by
  clear*-top dy
  by_cases z:0<S0.e.natDegree
  ·right;omega
  by_cases D:0<p0.natDegree
  ·right;omega
  left;omega
 rcases h with ⟨a,b,c,d⟩|⟨a,b,c⟩|⟨a,_,_⟩|a
 ·left;clear*-a b c d p;norm_cast;omega
 ·left;clear*-a b c;norm_cast;omega
 ·right;exact_mod_cast a
 ·right;clear*-a;norm_cast;omega
lemma lto(f:aeF A r)(j:ℕ)(p:8<=j)
  (J e:K[X])(q:J≠0)(t:e≠0)
  (l:A.tA B=J^(2^j))(k:B.den=e^(2^j))(S:Finset L):
  let y:=jH (pU A B r)
  let m:ℚ:=DE.Sw (A.tA B) (Kr (C A.eta) B.num B.den) S
  (512<=y/\y<=3584/\3*m<=y)\/4096<=y:=by
 let h:=J^(2^(j-8))
 let n:=e^(2^(j-8))
 have u:h≠0:=pow_ne_zero _ q
 have v:n≠0:=pow_ne_zero _ t
 have o:A.tA B=h^(2^8):=by
  dsimp only[h];rw[<-pow_mul,<-pow_add,Nat.sub_add_cancel p];exact l
 have s:B.den=n^(2^8):=by
  dsimp only[n];rw[<-pow_mul,<-pow_add,Nat.sub_add_cancel p];exact k
 have num:2^8*h.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B f.bn f.width).2
  rw[o,natDegree_pow] at d
  exact d
 let w:ℤ:=(Kr (C A.eta) B.num B.den).natDegree
 let M:=DE.Sw (A.tA B) (Kr (C A.eta) B.num B.den) S
 have g:=(DE.usJ A B 8 h n u v o s num S).p256 (by decide)
 dsimp only
 rw[<-umx (A:=A) (B:=B) (r:=r)]
 rcases g with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,_,_⟩|a
 ·left;norm_cast;omega
 ·left;norm_cast;omega
 ·left;norm_cast;omega
 ·left;norm_cast;omega
 ·left;norm_cast;omega
 ·right;norm_cast;omega
 ·right;norm_cast;omega
lemma hIc(c:aeF A r)(j:ℕ)(o:9<=j)
  (J e:K[X])(p:J≠0)(s:e≠0)
  (l:A.tA B=J^(2^j))(k:B.den=e^(2^j))(S:Finset L):
  let y:=jH (pU A B r)
  let f:ℚ:=DE.Sw (A.tA B) (Kr (C A.eta) B.num B.den) S
  (y=1024/\f<=1)\/(2048<=y/\y<=3072/\4*f<=y)\/4096<=y:=by
 let h:=J^(2^(j-9))
 let m:=e^(2^(j-9))
 have t:h≠0:=pow_ne_zero _ p
 have u:m≠0:=pow_ne_zero _ s
 have n:A.tA B=h^(2^9):=by
  dsimp only[h];rw[<-pow_mul,<-pow_add,Nat.sub_add_cancel o];exact l
 have q:B.den=m^(2^9):=by
  dsimp only[m];rw[<-pow_mul,<-pow_add,Nat.sub_add_cancel o];exact k
 have num:2^9*h.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B c.bn c.width).2
  rw[n,natDegree_pow] at d
  exact d
 let v:ℤ:=(Kr (C A.eta) B.num B.den).natDegree
 let M:=DE.Sw (A.tA B) (Kr (C A.eta) B.num B.den) S
 have g:=(DE.usJ A B 9 h m t u n q num S).p512 (by decide)
 dsimp only
 rw[<-umx (A:=A) (B:=B) (r:=r)]
 rcases g with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,_⟩|a
 ·left;exact_mod_cast And.intro a b
 ·right;left;clear*-a b;norm_cast;omega
 ·right;left;clear*-a b;norm_cast;omega
 ·right;right;exact_mod_cast a.ge
 ·right;right;clear*-a;norm_cast;omega
lemma ltl(c:aeF A r)(j:ℕ)(o:10<=j)
  (J e:K[X])(p:J≠0)(s:e≠0)
  (k:A.tA B=J^(2^j))(h:B.den=e^(2^j))(S:Finset L):
  let y:=jH (pU A B r)
  let l:ℚ:=DE.Sw (A.tA B) (Kr (C A.eta) B.num B.den) S
  (y=2048/\l<=1)\/4096<=y:=by
 let g:=J^(2^(j-10))
 let m:=e^(2^(j-10))
 have t:g≠0:=pow_ne_zero _ p
 have u:m≠0:=pow_ne_zero _ s
 have n:A.tA B=g^(2^10):=by
  dsimp only[g];rw[<-pow_mul,<-pow_add,Nat.sub_add_cancel o];exact k
 have q:B.den=m^(2^10):=by
  dsimp only[m];rw[<-pow_mul,<-pow_add,Nat.sub_add_cancel o];exact h
 have num:2^10*g.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B c.bn c.width).2
  rw[n,natDegree_pow] at d
  exact d
 let v:ℤ:=(Kr (C A.eta) B.num B.den).natDegree
 let M:=DE.Sw (A.tA B) (Kr (C A.eta) B.num B.den) S
 have f:=(DE.usJ A B 10 g m t u n q num S).p1024 (by decide)
 dsimp only
 rw[<-umx (A:=A) (B:=B) (r:=r)]
 rcases f with ⟨a,_,b⟩|a
 ·left;exact_mod_cast And.intro a b
 ·right;exact_mod_cast a
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongCaps69
section ProofsJetSimple73
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial Fq ubl lY Fl ubQ jZ
open ufC VE
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
noncomputable section
private lemma lXi(a κ h B P:K[X])(T N:ℕ)
   (c:a.natDegree<=T)(g:κ.natDegree<=0)
   (s:h.derivative.natDegree<=0)(t:(hasseDeriv 2 h).natDegree<=0)
   (db:B.natDegree<=N)(j:P.natDegree<=N)
   (d:op a κ (h*B+P)=0)(b:2*T+N<h.natDegree):op a κ B=0:=by
 let Q:=a^2*(hasseDeriv 2 h*B+h.derivative*B.derivative)+
  (a*a.derivative+κ*a^2)*h.derivative*B
 have e:h*op a κ B= -(Q+op a κ P):=by
  rw[op_add] at d
  unfold Q
  unfold op at *
  rw[unR,derivative_mul] at d
  linear_combination d
 have q:a.derivative.natDegree<=T:=(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans c)
 have r:B.derivative.natDegree<=N:=(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans db)
 have f:=natDegree_pow_le_of_le 2 c
 have o:(hasseDeriv 2 h*B+h.derivative*B.derivative).natDegree<=N:=by
  apply(natDegree_add_le _ _).trans
  apply max_le<;>apply natDegree_mul_le.trans<;>omega
 have u:(a*a.derivative+κ*a^2).natDegree<=2*T:=by
  apply(natDegree_add_le _ _).trans
  apply max_le<;>apply natDegree_mul_le.trans<;>omega
 have p:Q.natDegree<=2*T+N:=by
  unfold Q
  apply(natDegree_add_le _ _).trans
  refine max_le (natDegree_mul_le.trans (Nat.add_le_add f o)) ?_
  have l:((a*a.derivative+κ*a^2)*h.derivative).natDegree<=2*T:=natDegree_mul_le.trans (by omega)
  exact natDegree_mul_le.trans (Nat.add_le_add l db)
 have k:(h*op a κ B).natDegree<=2*T+N:=by
  rw[e,natDegree_neg]
  exact(natDegree_add_le _ _).trans (max_le p (ccd a κ P T N c g j))
 by_contra n
 have m:h≠0:=by intro z;rw[z,natDegree_zero] at b;omega
 rw[natDegree_mul m n] at k
 omega
private lemma k3X{S:Source K}{P D:ℕ}{h l p:K[X]}
    (f:Frame S P D h l p)(x:L)
    (G:(S.J.map jK).rootMultiplicity x=1)(B:(S.U.map jK).eval x≠0)
    (a b κ:K[X])(o:b≠0)(g:S.J*b=S.U*a)
    (k:op a κ (S.e*b)=0):False:=by
 have d:op S.J κ (S.e*S.U)=0:=by
  refine(mul_eq_zero.mp (show b^3*op S.J κ (S.e*S.U)=0 from ?_)).resolve_left (pow_ne_zero _ o)
  rw[<-ujV.u0w,mul_comm b S.J,g,
   show b*(S.e*S.U)=S.U*(S.e*b) by ring,ujV.u0w,k,mul_zero]
 have n:S.J.map jK≠0:=map_ne_zero f.jn
 have c:(S.J.map jK).eval x=0:=(rootMultiplicity_pos n).mp (by omega)
 have s:(S.e.map jK).eval x≠0:=by
  intro z
  obtain⟨u,v,w⟩:=f.red
  have C:=congrArg (fun A:K[X]=>(A.map jK).eval x) w
  simp[c,z] at C
 have j:=congrArg (fun A:K[X]=>(A.map jK).eval x) d
 have m:((S.J.map jK).derivative).eval x=0:=by
  unfold op at j
  simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_zero,
   eval_add,eval_mul,eval_pow,eval_zero,c,mul_zero,zero_mul,zero_add,add_zero,zero_pow (by decide:2≠0)] at j
  rw[derivative_map]
  exact(sq_eq_zero_iff.mp ((mul_eq_zero.mp j).resolve_right (mul_ne_zero s B)))
 obtain⟨q,eq⟩:=dvd_iff_isRoot.mpr (show IsRoot (S.J.map jK) x from c)
 have t:q.eval x=0:=by rw[eq,derivative_mul] at m;simpa using m
 have y:2<=(S.J.map jK).rootMultiplicity x:=by
  apply(le_rootMultiplicity_iff n).mpr
  obtain⟨r,er⟩:=dvd_iff_isRoot.mpr (show IsRoot q x from t)
  exact⟨r,by rw[eq,er,pow_two,mul_assoc]⟩
 omega
private lemma i7S{S:Source K}{a:K[X]}
    (f:Frame S 16 131072 (linear emb uth) (linear emb uvw) a)
    (x:L)(t:(S.J.map jK).rootMultiplicity x=1)(y:(S.U.map jK).eval x≠0)
    (B:110000<=S.U.natDegree)(mx:S.U.natDegree<=126000)
    (b:K[X])(db:b.natDegree<=(5*(S.U.natDegree/16)+11*S.e.natDegree)/6)
    (j:S.U∣S.J*b):b=0:=by
 by_contra g
 obtain⟨q,eq⟩:=j
 have w:q≠0:=by
  intro z
  rw[z,mul_zero] at eq
  exact mul_ne_zero f.jn g eq
 let H:=linear emb uth
 let c:=linear emb uvw
 let κ:=C (c.coeff 2/c.coeff 1)
 have u:c.coeff 1≠0:=by
  unfold c
  rw[show (1:ℕ)=2^0 by rfl,uek]
  exact(_root_.map_ne_zero emb).mpr (by decide+kernel)
 have v:hasseDeriv 2 c=κ*c.derivative:=by
  rw[u7Q c (usv emb uvw) 2 (by decide),
   <-hasseDeriv_one' c,u7Q c (usv emb uvw) 1 (by decide)]
  unfold κ
  rw[<-map_mul,div_mul_cancel₀ _ u]
 have s:hasseDeriv 2 S.U=κ*S.U.derivative:=by
  have p:S.U=c*(S.e^4)^4+(a^4)^4:=by
   rw[<-pow_mul,<-pow_mul]
   simpa only[f.len] using f.eu
  rw[p,map_add,unR,derivative_add,derivative_mul,v,
   ufG,ufG,uku,uku]
  ring
 have n:H.derivative.natDegree<=0:=by
  rw[<-hasseDeriv_one' H]
  exact u2G H (usv emb uth) 1 (by decide)
 have r:(hasseDeriv 2 H).natDegree<=0:=
  u2G H (usv emb uth) 2 (by decide)
 have A:H.natDegree=131072:=Kt emb uth 17 (by decide) (by decide+kernel)
 have l:H*(S.e*b)+a*b=q*S.U:=by
  rw[<-mul_assoc,<-add_mul,show H*S.e+a=S.J from f.ej.symm,eq,mul_comm]
 have k:op q κ (H*(S.e*b)+a*b)=0:=by rw[l];exact a6w _ _ _ s
 let N:=S.U.natDegree/16+b.natDegree
 have top:S.U.natDegree=max (16*S.e.natDegree+8) (16*a.natDegree):=f.top
 have o:(S.e*b).natDegree<=N:=natDegree_mul_le.trans (by unfold N;omega)
 have m:(a*b).natDegree<=N:=natDegree_mul_le.trans (by unfold N;omega)
 have h:=congrArg natDegree eq
 rw[natDegree_mul f.jn g,natDegree_mul f.un w,f.jd] at h
 have d:2*q.natDegree+N<H.natDegree:=by unfold N;omega
 exact k3X f x t y q b κ g eq
  (lXi q κ H (S.e*b) (a*b) _ _ le_rfl (natDegree_C _).le n r o m k d)
private lemma lKd{S:Source K}{a:K[X]}
    (f:Frame S 16 131072 (linear emb uth) (linear emb uvw) a)
    (s:S.U.Separable)
    (x:L)(A:(S.J.map jK).rootMultiplicity x=1)(C:(S.U.map jK).eval x≠0)
    (B:110000<=S.U.natDegree)(mx:S.U.natDegree<=126000):
    Witness S ((2097152+130*S.U.natDegree+48*S.e.natDegree)/240):=by
 have z:(linear emb uth).natDegree=131072:=
   Kt emb uth 17 (by decide) (by decide+kernel)
 have top:S.U.natDegree=max (16*S.e.natDegree+8) (16*a.natDegree):=f.top
 let y:=S.U.natDegree/16
 let d:=S.e.natDegree
 have o:max S.e.natDegree a.natDegree<=y:=by unfold y;omega
 let l:=(5*y+11*d)/6
 let k:=(131072+l+10*S.U.natDegree)/16
 have u:Witness S k:=by
  apply f.u7a z y (y+l-d) l 10 16 k
  ·unfold d;omega
  ·unfold y;omega
  ·exact i7S f x A C B mx
  ·exact o
  ·unfold k l y;omega
  ·decide
  ·decide
  ·unfold k;omega
  ·unfold l;omega
 let h:=(6*y+10*d)/4
 let j:=(131072+h+9*S.U.natDegree)/16
 have p:k+h<S.U.natDegree:=by
  unfold k l h y
  omega
 have t:Witness S j:=by
  apply f.u7a z y (y+h-d) h 9 16 j
  ·unfold d;omega
  ·unfold y;omega
  ·intro b w n
   exact bWp f s u p w n
  ·exact o
  ·unfold j h y;omega
  ·decide
  ·decide
  ·unfold j;omega
  ·unfold h;omega
 let c:=2*y+3*d
 have q:j+c<S.U.natDegree:=by unfold j c h y d;omega
 let m:=(131072+c+8*S.U.natDegree)/15
 have v:Witness S m:=by
  apply f.u7a z y (y+c-d) c 8 15 m
  ·unfold d;omega
  ·unfold y;omega
  ·intro b w n
   exact bWp f s t (by omega:j+c<S.U.natDegree) w n
  ·exact o
  ·unfold m c y;omega
  ·decide
  ·decide
  ·unfold m;omega
  ·unfold c;omega
 obtain⟨r,hr,g,gn,dg,atg⟩:=v
 refine⟨r,hr,g,gn,dg.trans_le (Nat.mul_le_mul_right r ?_),atg⟩
 unfold m c y d;omega
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
lemma lZk(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(j:J≠0)(m:e≠0)
  (h:A.tA B=J^(2^2))(l:B.den=e^(2^2))
  (num:2^2*J.natDegree=524288+B.den.natDegree)
  (d:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  110000<=(U.natDegree:ℤ)->(U.natDegree:ℤ)<=126000 ->
  (∀x:L,ord x (ext (ji (A.tA B)))=4->ord x (ext (A.Rq B))=1) \/
   240*Sw (A.tA B) U d<=2097152+130*(U.natDegree:ℤ)+12*B.den.natDegree:=by
 intro U v w
 obtain⟨S,a,f,js,us,dy,sep,dz,bound⟩:=bNk A B 2 J e j m h l num d uvw uth 131072
  (by decide) (Kt emb uvw 3 (by decide) (by decide+kernel)) hSU
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=4*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U d<=(M:ℤ) at bound
 by_cases b:∀x:L,ord x (ext (ji (A.tA B)))=4->ord x (ext (A.Rq B))=1
 ·exact .inl b
 right
 push Not at b
 obtain⟨x,gx,ux⟩:=b
 have r:ext (ji J)≠0:=(_root_.map_ne_zero ext).mpr
  ((_root_.map_ne_zero_iff ji (IsFractionRing.injective K[X] E)).mpr j)
 have n:(S.J.map jK).rootMultiplicity x=1:=by
  rw[h,map_pow,map_pow,tI x r,LD] at gx
  rw[js]
  norm_num at gx
  omega
 have g:(S.U.map jK).eval x≠0:=by
  have k:U.Separable:=uic (c:=C A.eta) B.coprime
  change ord x (ext (ji U))≠1 at ux
  rw[LD] at ux
  have y:=rootMultiplicity_le_one_of_separable (k.map (f:=jK)) x
  have o:(U.map jK).eval x≠0:=by
   intro t
   have u:0<(U.map jK).rootMultiplicity x:=(rootMultiplicity_pos (k.map (f:=jK)).ne_zero).mpr t
   omega
  change S.U=C (A.gamma^4)*U at us
  rw[us,Polynomial.map_mul,map_C,eval_mul,eval_C]
  exact mul_ne_zero ((_root_.map_ne_zero jK).mpr (pow_ne_zero _ A.gamma_ne)) o
 have mp:=bound _ (lKd f sep x n g (by omega) (by omega))
 omega
end
end ProximityPrize.SubmissionBinaryLower.DE
end ProofsJetSimple73
section ProofsTModThree70
namespace ProximityPrize.SubmissionBinaryLower.ufC
open Polynomial ubl lY Fl ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]
private lemma uvl(x:F)(k:ℕ)(u:F[X]):
  ((X-C x)^(4*k)*u).derivative=(X-C x)^(4*k)*u.derivative:=by
 rw[derivative_mul,derivative_pow]
 have a:((4*k:ℕ):F[X])=0:=by
  rw[CharP.cast_eq_zero_iff F[X] 2]
  exact⟨2*k,by ring⟩
 rw[map_natCast,a,zero_mul,zero_mul,zero_mul,zero_add]
private lemma uyw(x:F)(k:ℕ)(u:F[X]):
  hasseDeriv 2 ((X-C x)^(4*k)*u)=(X-C x)^(4*k)*hasseDeriv 2 u:=by
 have d:(X-C x)^(4*k)=((X-C x)^k)^(2^2):=by
  rw[<- pow_mul];congr 1;ring
 rw[hasseDeriv_mul]
 have a:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[a]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply]
 have b:hasseDeriv 1 ((X-C x)^(4*k))=0:=by
  rw[d];exact unl 2 1 (by decide) _
 have c:hasseDeriv 2 ((X-C x)^(4*k))=0:=by
  rw[d];exact unl 2 2 (by decide) _
 rw[b,c,zero_mul,zero_mul,add_zero,add_zero]
omit [CharP F 2] in
private lemma fs7(x:F):hasseDeriv 2 (X-C x:F[X])=0:=by
 apply hasseDeriv_eq_zero_of_lt_natDegree
 rw[natDegree_X_sub_C]
 decide
omit [CharP F 2] in
private lemma cpq(x:F)(u:F[X]):
  hasseDeriv 2 ((X-C x)*u)=u.derivative+(X-C x)*hasseDeriv 2 u:=by
 rw[hasseDeriv_mul]
 have a:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[a]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one,derivative_X_sub_C,one_mul,
  fs7,zero_mul,zero_add,add_comm]
private lemma fs9(x:F):hasseDeriv 2 ((X-C x:F[X])^2)=1:=by
 have h:=uw0 1 (X-C x:F[X])
 simpa only[mul_one,hasseDeriv_one,derivative_X_sub_C,one_pow] using h
private lemma efo(x:F)(u:F[X]):
  hasseDeriv 2 ((X-C x)^2*u)=u+(X-C x)^2*hasseDeriv 2 u:=by
 rw[hasseDeriv_mul]
 have a:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[a]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one,fs9,one_mul]
 have c:((X-C x:F[X])^2).derivative=0:=by
  rw[derivative_pow,derivative_X_sub_C,mul_one,map_natCast]
  have b:((2:ℕ):F[X])=0:=CharP.cast_eq_zero F[X] 2
  rw[b,zero_mul]
 rw[c,zero_mul,zero_add,add_comm]
private lemma fs8(x:F)(u:F[X]):
  hasseDeriv 2 ((X-C x)^3*u)=
   (X-C x)*u+(X-C x)^2*u.derivative+(X-C x)^3*hasseDeriv 2 u:=by
 have a:(X-C x)^3*u=(X-C x)^2*((X-C x)*u):=by ring
 rw[a,efo,cpq]
 ring
omit [CharP F 2] in
private lemma uxa(x:F){P Q:F[X]}(b:P≠0)(c:Q≠0)
  (a:IsCoprime P Q):
  P.rootMultiplicity x=0\/Q.rootMultiplicity x=0:=by
 by_contra h
 push Not at h
 have d:X-C x∣P:=by
  rw[<- pow_one (X-C x),<- le_rootMultiplicity_iff b];lia
 have e:X-C x∣Q:=by
  rw[<- pow_one (X-C x),<- le_rootMultiplicity_iff c];lia
 exact(irreducible_X_sub_C x).not_isUnit (a.isUnit_of_dvd' d e)
omit [CharP F 2] in
private lemma u1c(x:F){P Q:F[X]}(b:P≠0)(c:Q≠0)
  (a:IsCoprime P Q):
  |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)| =
   (P.rootMultiplicity x:ℤ)+(Q.rootMultiplicity x:ℤ):=by
 rcases uxa x b c a with h | h
 ·rw[h];simp
 ·rw[h];simp
private lemma lt8(x:F)(J E P Q:F[X]):
    (X-C x)^5∣al2 J E ((X-C x)^3*P) Q:=by
 let t:F[X]:=X-C x
 have a:(t^3*P).derivative=t^2*(P+t*P.derivative):=by
  have b:t.derivative=1:=derivative_X_sub_C _
  have d:(t^2).derivative=0:=by
   rw[pow_two,derivative_mul,b,one_mul,mul_one,CharTwo.add_self_eq_zero]
  rw[pow_succ,mul_assoc,derivative_mul,d,zero_mul,zero_add,derivative_mul,b,one_mul]
 have c:=fs8 x P
 have f:agH (t^3*P) Q=t^2*(P*Q+t*(P*Q).derivative):=by
  rw[agH,mul_assoc]
  exact(show (t^3*(P*Q)).derivative=t^2*(P*Q+t*(P*Q).derivative) by
   rw[<-mul_assoc,derivative_mul,a,derivative_mul];ring)
 have e:asw (t^3*P) Q=t*(P*Q+t*(P.derivative*Q+t*asw P Q)):=by
  change hasseDeriv 2 (t^3*P)=t*P+t^2*P.derivative+t^3*hasseDeriv 2 P at c
  rw[asw,c,asw];ring
 let L:=P*Q
 let U:=P.derivative*Q+t*asw P Q
 let V:=(P*Q).derivative
 let R:=J.derivative*P+J*P.derivative
 change t^5∣al2 J E (t^3*P) Q
 rw[al2,f,e,a]
 refine⟨Ny 1 J E*(U*J*P+V*J*P+(L+t*V)*R)+Ny 2 J E*(L+t*V)*J*P,?_⟩
 dsimp only[U,L,V,R]
 linear_combination t^4*Ny 1 J E*J*P^2*Q*CharTwo.two_eq_zero (R:=F[X])
lemma hVW(x:F){J E P Q:F[X]}
  (j:J≠0)(c:P≠0)(n:Q≠0)(e:IsCoprime P Q)
  (p:ajD J E P Q≠0)
  (r:J.rootMultiplicity x=0)
  (h3:((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))%4=3):
  -1<=ord x (ajD J E P Q) - |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|:=by
 have a:al2 J E P Q≠0:=(uw1 J E P Q j c).mp p
 have f:ord x (ajD J E P Q)=
   ((al2 J E P Q).rootMultiplicity x:ℤ) -
    ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold ajD
  rw[<- map_mul,uo4 x a (mul_ne_zero j c),
   rootMultiplicity_mul (mul_ne_zero j c)]
  push_cast;ring
 rw[f,u1c x c n e]
 let t:F[X]:=X-C x
 rcases uxa x c n e with s|u
 ·let k:=Q.rootMultiplicity x/4
  have o:Q.rootMultiplicity x=4*k+1:=by unfold k;omega
  obtain⟨V,hV⟩:t^(4*k)∣Q:=(pow_dvd_pow _ (show 4*k<=Q.rootMultiplicity x by omega)).trans (pow_rootMultiplicity_dvd Q x)
  have b:t^(4*k)∣al2 J E P Q:=by
   refine⟨al2 J E P V,?_⟩
   have m:agH P Q=t^(4*k)*agH P V:=by
    rw[agH,hV,mul_left_comm];exact uvl x k (P*V)
   have l:asw P Q=t^(4*k)*asw P V:=by
    have h:hasseDeriv 2 (t^(4*k)*V)=t^(4*k)*hasseDeriv 2 V:=uyw x k V
    rw[asw,hV,h,asw];ring
   rw[al2,m,l,al2];ring
  have q:=(le_rootMultiplicity_iff a).mpr b
  omega
 ·let k:=P.rootMultiplicity x/4
  have o:P.rootMultiplicity x=4*k+3:=by unfold k;omega
  obtain⟨U,hU⟩:t^(4*k+3)∣P:=by rw[<-o];exact pow_rootMultiplicity_dvd P x
  let V:=t^3*U
  have g:P=t^(4*k)*V:=by rw[hU,pow_add,mul_assoc]
  have b:t^(4*k+4*k+5)∣al2 J E P Q:=by
   have m:agH P Q=t^(4*k)*agH V Q:=by
    rw[agH,g,mul_assoc];exact uvl x k (V*Q)
   have l:asw P Q=t^(4*k)*asw V Q:=by
    have h:hasseDeriv 2 (t^(4*k)*V)=t^(4*k)*hasseDeriv 2 V:=uyw x k V
    rw[asw,g,h,asw];ring
   have d:P.derivative=t^(4*k)*V.derivative:=by rw[g];exact uvl x k V
   rw[pow_add,pow_add]
   apply dvd_trans (mul_dvd_mul (dvd_refl _) (show t^5∣al2 J E V Q from lt8 x J E U Q))
   apply dvd_of_eq
   rw[al2,al2,m,l,d,g]
   ring
  have q:=(le_rootMultiplicity_iff a).mpr b
  omega
lemma hVn(x:F){J E P Q:F[X]}
  (o:J≠0)(y:E≠0)(j:P≠0)(k:Q≠0)(c:IsCoprime P Q)
  (r:agH P Q≠0)(z:ajD J E P Q=0)
  (m:J.rootMultiplicity x=1)(G:E.rootMultiplicity x=0)
  (h4:4∣((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))):
  2<=((agH P Q).rootMultiplicity x:ℤ) - |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|:=by
 have e:=u1c x j k c
 let μ:=J.rootMultiplicity x
 let p:=P.rootMultiplicity x
 let q:=Q.rootMultiplicity x
 have d:4∣p/\4∣q:=by
  rcases uxa x j k c with f | g
  ·refine⟨by dsimp only[p];rw[f];exact dvd_zero 4, ?_⟩
   dsimp only[p,q] at f ⊢
   omega
  ·refine⟨?_,by dsimp only[q];rw[g];exact dvd_zero 4⟩
   dsimp only[p,q] at g ⊢
   omega
 obtain⟨kp,hkp⟩:=d.1
 obtain⟨kq,hkq⟩:=d.2
 have v:al2 J E P Q=0:=by
  by_contra N
  exact(uw1 J E P Q o j).mpr N z
 obtain⟨U,pu,nu⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd P j x
 obtain⟨V,qv,_⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q k x
 change P=(X-C x)^p*U at pu
 change Q=(X-C x)^q*V at qv
 rw[hkp] at pu
 rw[hkq] at qv
 let t:=X-C x
 have w:agH P Q=t^(p+q)*agH U V:=by
  rw[agH,derivative_mul,pu,qv,uvl,uvl,
    hkp,hkq,pow_add,agH,derivative_mul];unfold t;ring
 have H:asw P Q=t^(p+q)*asw U V:=by
  rw[asw,pu,qv,uyw,uyw,
    hkp,hkq,pow_add,asw];unfold t;ring
 have l:al2 J E P Q=t^(p+q)*t^p*al2 J E U V:=by
  rw[al2,H,w,pu,uvl,hkp,al2];unfold t;ring
 rw[l] at v
 have b:al2 J E U V=0:=(mul_eq_zero.mp v).resolve_left
  (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero x)) (pow_ne_zero _ (X_sub_C_ne_zero x)))
 obtain⟨J₀,je,jn⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd J o x
 rw[m,pow_one] at je
 have M:J.eval x=0:=by rw[je];simp
 have I:J₀.eval x≠0:=fun n=>jn (dvd_iff_isRoot.mpr n)
 have O:U.eval x≠0:=fun n=>nu (dvd_iff_isRoot.mpr n)
 have B:E.eval x≠0:=by
  intro h
  have a:1<=E.rootMultiplicity x:=(le_rootMultiplicity_iff y).mpr (by rw[pow_one];exact dvd_iff_isRoot.mpr h)
  omega
 have u:J.derivative.eval x≠0:=by
  rw[je,derivative_mul,derivative_X_sub_C]
  simpa using I
 have a:=congrArg (Polynomial.eval x) b
 simp only[al2,Ny,hasseDeriv_one,eval_add,eval_mul,M,zero_mul,mul_zero,add_zero,zero_add,eval_zero] at a
 have D:(agH U V).eval x=0:=by
  by_contra h
  exact(mul_ne_zero (mul_ne_zero B u) (mul_ne_zero h (mul_ne_zero u O))) a
 have A:t^(p+q+1)∣agH P Q:=by
  rw[w,pow_succ]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr D)
 have R:=(le_rootMultiplicity_iff r).mpr A
 have s:=diG x P Q r
 rw[e]
 change 2<=_-((p:ℤ)+(q:ℤ))
 omega
