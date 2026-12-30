import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalData6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaSecondInfinity6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Ym
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 5900
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T} {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
theorem AFC.CHH (d:AFC A B r):
  udG p q r≠0:=
 d.det.symm ▸ pow_ne_zero _ d.C6Z
theorem AFC.S_ne (d:AFC A B r):d.S≠0:=mul_ne_zero d.CHH d.BDp
theorem AFC.direction_degrees (d:AFC A B r) (bn:D.gj 1≠0)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403):
  let k:=Mb (udG p q r)
  let fo:=Mb (ABB A.Ow.next)
  let AHT:=Mb B.next
  Mb d.S=k+Mb d.direction/\
   2*Mb d.S=2*k+2*Mb R-1048576-fo+AHT:=by
 let k:=udG p q r
 let z:=KT (A.WT B)
 have zN:=nz _ d.Ba0
 have L6:=(A.uln B bn width).2
 have K4:=congrArg Mb d.EKO
 rw[uc8 zN d.BDp,AAJ,L6] at K4
 have K7:=congrArg Mb B.odd_eq
 have dN:=nz _ B.ASI
 rw[uc8 B.next_ne (pow_ne_zero _ dN),udA dN,AAJ] at K7
 have K2:Mb d.S=Mb k+Mb d.direction:=
  uc8 d.CHH d.BDp
 refine ⟨K2,?_⟩
 rw[K2]
 push_cast at K4 K7
 change 2*(Mb k+Mb d.direction)=
  2*Mb k+2*Mb R-1048576-Mb (ABB A.Ow.next)+Mb B.next
 linarith only[K4,K7]
theorem AFC.signed_degree_rows (d:AFC A B r) (bn:D.gj 1≠0) (qn:q≠0)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403):
  let k:=Mb (udG p q r)
  let e:=Mb (KT q*ud5 s q r)
  let φ:=Mb (ABB (udN D))
  let AHl:=Mb A.Ow.next
  let AHT:=Mb B.next
  let dp:=Mb A.P
  e=1048576+φ+AHl+dp-AHT+2*Mb d.S-2*k/\
   2*Mb (A.AZE B)=dp+AHT/\
   k=2*Mb A.AY2:=by
 let W:=KT (A.AFX B)
 let g:=KT (C A.gamma)
 let pG:=KT A.G
 let AS6:=KT q*ud5 s q r
 let k:=udG p q r
 have Wn:=nz _ d.Cpz
 have gn:=nz _ (C_ne_zero.mpr A.AoP)
 have qN:=nz _ qn
 have qeq:KT q=A.Ow.next*pG^2:=A.Ow.tX
 have Gn:pG≠0:=fun z=>qN (by rw[qeq,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have H9C:A.phi≠0:=d.BJv.symm ▸ mul_ne_zero (mul_ne_zero gn Wn) d.BDp
 have FWA:=congrArg Mb (A.B07 B)
 change Mb A.P=Mb (B.next*W^2) at FWA
 rw[uc8 B.next_ne (pow_ne_zero _ Wn),udA Wn] at FWA
 have EMq:Mb g=0:=by dsimp only[g];rw[AAJ,natDegree_C,Nat.cast_zero]
 have L8:Mb pG=524288+(A.Ow.den.natDegree:ℤ):=by
  dsimp only[pG]
  rw[AAJ,A.Fli bn qn q2 width]
  push_cast
  ring
 have K6:=congrArg Mb d.BJv
 change Mb A.phi=Mb (g*W*d.direction) at K6
 rw[uc8 (mul_ne_zero gn Wn) d.BDp,uc8 gn Wn,EMq,zero_add] at K6
 have K3:=congrArg Mb d.Lq6
 change Mb AS6=Mb ((A.Ow.next*pG*A.phi)^2) at K3
 rw[udA (mul_ne_zero (mul_ne_zero A.Ow.next_ne Gn) H9C),
  uc8 (mul_ne_zero A.Ow.next_ne Gn) H9C,uc8 A.Ow.next_ne Gn,L8] at K3
 have K5:=congrArg Mb A.Ow.odd_eq
 have yn:=nz _ A.Ow.ASI
 rw[uc8 A.Ow.next_ne (pow_ne_zero _ yn),udA yn,AAJ] at K5
 have H83:=congrArg Mb d.det
 rw[udA d.C6Z] at H83
 have L9:Mb (A.AZE B)=Mb B.next+Mb W:=by
  unfold AZE BGx
  rw[uc8 B.next_ne (mul_ne_zero gn Wn),uc8 gn Wn,EMq,zero_add]
 have K2:Mb d.S=Mb k+Mb d.direction:=
  uc8 d.CHH d.BDp
 refine ⟨?_,?_,?_⟩
 .change Mb AS6=1048576+Mb (ABB (udN D))+
   Mb A.Ow.next+Mb A.P-Mb B.next+2*Mb d.S-2*Mb k
  push_cast at K3 FWA K5
  linarith only[K3,K6,FWA,K5,K2]
 .rw[L9]
  push_cast at FWA
  linarith only[FWA]
 .push_cast at H83
  exact H83
theorem AFC.resultant_degree_cap (d:AFC A B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative):
  ((D.gj 2).natDegree:ℤ)+Mb A.Ow.next-2*Mb B.next+
   4*Mb d.S+2097176<=9*((D.Mg:ℤ)-5242874):=by
 let ARw:=ACN (C A.eta) B.num B.den
 have un:KT ARw≠0:=nz _ (uic B.coprime).ne_zero
 have an:=nz _ D.ucc
 have mn:KT LY≠0:=nz _ (fun z=>by
  have l:=udu
  rw[z,natDegree_zero] at l
  omega)
 have gn:=nz _ (C_ne_zero.mpr A.AoP)
 have hn:5242874<=D.Mg:=by
  have h:=D.ARc
  change 5242875<=D.Mg+1 at h
  omega
 have yd:=congrArg Mb B.factor
 change Mb A.Ow.next=Mb (B.next^2*KT ARw) at yd
 rw[uc8 (pow_ne_zero 2 B.next_ne) un,udA B.next_ne,
  AAJ] at yd
 have eq:=congrArg Mb (d.resultant p2 q2 r2)
 change Mb (KT D.APd)=Mb
  ((KT (C A.gamma))^4*(KT LY)^11*KT (D.gj 2)*KT ARw*d.S^4) at eq
 rw[uc8 (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (pow_ne_zero 4 gn) (pow_ne_zero 11 mn)) an) un) (pow_ne_zero 4 d.S_ne),
  uc8 (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gn) (pow_ne_zero 11 mn)) an) un,
  uc8 (mul_ne_zero (pow_ne_zero 4 gn) (pow_ne_zero 11 mn)) an,
  uc8 (pow_ne_zero 4 gn) (pow_ne_zero 11 mn),
  udA gn,udA mn,udA d.S_ne,
  AAJ,AAJ,AAJ,
  AAJ,AAJ,natDegree_C,udu] at eq
 have rp:=D.GAD
 change D.APd.natDegree<=9*D.Mg-26214375+5 at rp
 push_cast at yd eq
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Ym
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5700
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
private theorem LI (x:F) {u v w:E} (n:ℤ) (hn:u+v+w≠0)
  (a:u=0\/n<=ord x u) (b:v=0\/n<=ord x v) (c:w=0\/n<=ord x w):
  n<=ord x (u+v+w):=by
 by_cases z:u+v=0
 .rw[z,zero_add] at hn ⊢
  exact c.resolve_left hn
 have h:=uhn x z a b
 rw[min_self] at h
 simpa only [min_self] using uhn x hn (Or.inr h) c
theorem IAG (x:F) {a b c V H M R T:E}
  (an:a≠0) (bn:b≠0) (Mn:M≠0) (Tn:T≠0)
  (Md:Ou M≠0) (Md0:ord x (Ou M)=0)
  (norm:H/a=M^3*R^4+M^4*T^4) (line:H=a*V^4+b*V^2+c)
  (e i m:ℤ) (me:ord x M=e)
  (vO:V=0\/e-i-m<=ord x V) (cO:c=0\/3*(e-i)<=ord x c):
  let α:=ord x a
  let h:=ord x b-e
  let A2Q:=max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h))
  let W:=R^4+M*T^4
  W≠0/\ -A2Q<=ord x W/\ -(A2Q+1)<=4*ord x T:=by
 let α:=ord x a
 let h:=ord x b-e
 let A2Q:=max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h))
 let W:=R^4+M*T^4
 let n:=α+3*e-A2Q
 obtain ⟨Hn,TH⟩:=u4a x an Mn Tn Md Md0 norm
 rw[me] at TH
 have AZK:α+3*i<=A2Q:=le_max_left _ _
 have Ahd:4*m+4*i-e<=A2Q:=(le_max_left _ _).trans (le_max_right _ _)
 have BiF:2*m+α+2*i-h<=A2Q:=(le_max_right _ _).trans (le_max_right _ _)
 have aV:a*V^4=0\/n<=ord x (a*V^4):=by
  by_cases z:V=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(4:ℕ)≠0),mul_zero])
  rw[Tp x an (pow_ne_zero _ z),Vj x z]
  have GZn:=vO.resolve_left z
  right
  change n<=α+4*ord x V
  unfold n
  linarith only[GZn,Ahd]
 have bV:b*V^2=0\/n<=ord x (b*V^2):=by
  by_cases z:V=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
  rw[Tp x bn (pow_ne_zero _ z),Vj x z]
  have GZn:=vO.resolve_left z
  right
  have bh:ord x b=h+e:=by unfold h;ring
  change n<=ord x b+2*ord x V
  unfold n
  linarith only[GZn,BiF,bh]
 have c':c=0\/n<=ord x c:=cO.imp_right (by
  intro h
  unfold n
  linarith only[AZK,h])
 have low:=LI x n (line ▸ Hn) aV bV c'
 rw[<-line] at low
 have form:H/a=M^3*W:=by unfold W;rw[norm];ring
 have Wn:W≠0:=fun z=>div_ne_zero Hn an (by rw[form,z,mul_zero])
 have hb:=congrArg (ord x) form
 rw[AOi x Hn an,Tp x (pow_ne_zero _ Mn) Wn,Vj x Mn,me] at hb
 change ord x H-α=3*e+ord x W at hb
 refine ⟨Wn,?_,?_⟩
 .change -A2Q<=ord x W
  unfold n at low
  linarith only[hb,low]
 .change -(A2Q+1)<=4*ord x T
  change ord x H-α<=3*e+4*ord x T+1 at TH
  unfold n at low
  linarith only[TH,low]
theorem Ms1 (x:F) {R T W d num source lam Φ:E}
  (Rn:R≠0) (Tn:T≠0) (Wn:W≠0) (dn:d≠0) (Gn:num≠0)
  (Yn:source≠0) (ln:lam≠0) (Φn:Φ≠0)
  (linear:Φ=d*R+num*T) (mX:Φ^4+lam*source*T^4=d^4*W)
  (FVx:ord x lam=0) (A2Q:ℤ) (bound: -A2Q<=ord x W):
  let Qw:=max 0 (-ord x Φ)
  0<Qw ->
   Qw<=max (-(ord x d+ord x R)) (-(ord x num+ord x T))/\
   4*Qw<=max (A2Q-4*ord x d) (-ord x source-4*ord x T):=by
 let Qw:=max 0 (-ord x Φ)
 change 0<Qw ->
  Qw<=max (-(ord x d+ord x R)) (-(ord x num+ord x T))/\
   4*Qw<=max (A2Q-4*ord x d) (-ord x source-4*ord x T)
 intro hz
 have z:Qw= -ord x Φ:=by unfold Qw;rw[max_eq_right (by unfold Qw at hz;omega)]
 have lower:=ulG x (mul_ne_zero dn Rn) (mul_ne_zero Gn Tn)
  (linear ▸ Φn)
 rw[<-linear,Tp x dn Rn,Tp x Gn Tn] at lower
 have four:Φ^4=d^4*W+lam*source*T^4:=by rw[<-mX,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have upper:=ulG x (mul_ne_zero (pow_ne_zero _ dn) Wn)
  (mul_ne_zero (mul_ne_zero ln Yn) (pow_ne_zero _ Tn)) (four ▸ pow_ne_zero _ Φn)
 rw[<-four,Tp x (pow_ne_zero _ dn) Wn,Tp x (mul_ne_zero ln Yn) (pow_ne_zero _ Tn),
  Tp x ln Yn,Vj x dn,Vj x Tn,Vj x Φn,FVx,zero_add] at upper
 have K8:min (4*ord x d-A2Q) (ord x source+4*ord x T)<=4*ord x Φ:=
  (min_le_min (by omega) (by omega)).trans upper
 refine ⟨?_,?_⟩
 .rw[z]
  obtain h|h:=le_total (ord x d+ord x R) (ord x num+ord x T)
  .rw[min_eq_left h] at lower
   exact (by omega: -ord x Φ<= -(ord x d+ord x R)).trans (le_max_left _ _)
  .rw[min_eq_right h] at lower
   exact (by omega: -ord x Φ<= -(ord x num+ord x T)).trans (le_max_right _ _)
 .rw[z]
  obtain h|h:=le_total (4*ord x d-A2Q) (ord x source+4*ord x T)
  .rw[min_eq_left h] at K8
   exact (by omega:4*(-ord x Φ)<=A2Q-4*ord x d).trans (le_max_left _ _)
  .rw[min_eq_right h] at K8
   exact (by omega:4*(-ord x Φ)<= -ord x source-4*ord x T).trans (le_max_right _ _)
theorem Jiv (x:F) {a p q v M gamma R:E}
  (an:a≠0) (qn:q≠0) (Mn:M≠0) (γn:gamma≠0) (Rn:R≠0)
  (γ0:ord x gamma=0) (line:q*v+p=M*a*(gamma*R)^2)
  (e i m:ℤ) (me:ord x M=e) (m0:0<=m) (q0:0<=ord x q)
  (vO:v=0\/e-i-m<=ord x v) (pO:p=0\/(m+1)/2+(e-i)<=ord x p)
  (positive:0<m ->v≠0/\ord x v=e-i-m):
  min ((m+1)/2) (ord x q-m)-i<=ord x a+2*ord x R/\
  (ord x q-m<(m+1)/2 ->ord x q-m-i-ord x a=2*ord x R):=by
 have qv:q*v=0\/ord x q+e-i-m<=ord x (q*v):=by
  by_cases z:v=0
  .exact Or.inl (by rw[z,mul_zero])
  have h:=vO.resolve_left z
  rw[Tp x qn z]
  exact Or.inr (by omega)
 have total:=uhn x (line.symm ▸
  mul_ne_zero (mul_ne_zero Mn an) (pow_ne_zero _ (mul_ne_zero γn Rn))) qv pO
 rw[line,Tp x (mul_ne_zero Mn an) (pow_ne_zero _ (mul_ne_zero γn Rn)),
  Tp x Mn an,Vj x (mul_ne_zero γn Rn),Tp x γn Rn,γ0,zero_add,me] at total
 constructor
 .obtain h|h:=le_total (ord x q-m) ((m+1)/2)
  .rw[min_eq_right h]
   rw[min_eq_left (by omega)] at total
   omega
  .rw[min_eq_left h]
   rw[min_eq_right (by omega)] at total
   omega
 .intro h
  have mP:0<m:=by omega
  obtain ⟨vn,vo⟩:=positive mP
  have t:p=0\/ord x q+ord x v<ord x p:=pO.imp_right (by rw[vo];omega)
  have eq:=(F9p x qn vn Mn an γn γ0 line t).2
  rw[vo,me] at eq
  omega
end
section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4700
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
theorem u85 (x:F) {u p:E} (sq:Ou u=p^2)
  (n:ℤ) (lower:u=0\/n<=ord x u):p=0\/n/2<=ord x p:=by
 by_cases pn:p=0
 .exact Or.inl pn
 have dn:Ou u≠0:=sq.symm ▸ pow_ne_zero 2 pn
 have un:u≠0:=fun z=>dn (by rw[z,umm])
 have bound:=usS x un dn n (lower.resolve_left un)
 rw[sq,Vj x pn] at bound
 exact Or.inr (by omega)
theorem HCi (x:F) {p q r M k:E}
  (qn:q≠0) (mn:M≠0) (kn:k≠0) (eq:M^2*k=p^2+q*r)
  (a:ℤ) (pc:p=0\/a<=2*ord x p) (qc:r=0\/a<=ord x q+ord x r):
  a-2*ord x M<=ord x k:=by
 have one:p^2=0\/a<=ord x (p^2):=by
  by_cases z:p=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[Vj x z]
  exact Or.inr (pc.resolve_left z)
 have two:q*r=0\/a<=ord x (q*r):=by
  by_cases z:r=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[Tp x qn z]
  exact Or.inr (qc.resolve_left z)
 have s:=uhn x (eq ▸ mul_ne_zero (pow_ne_zero _ mn) kn) one two
 rw[min_self,<-eq,Tp x (pow_ne_zero _ mn) kn,Vj x mn] at s
 omega
theorem S2L (a h m k u z e i:ℤ)
  (low:i=0\/i=1) (e0:0<=e) (m0:0<=m) (hl: -i<=h)
  (mk:m<=k+2*i) (ak:a/2<=k+2*i) (z1:z<=1)
  (Uu: -(max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h)))<=z+4*u):
  -3*i<=k+u:=by
 have K0:0<=k+2*i:=by omega
 have bound:(max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h)))<=4*(k+2*i)+1+3*i:=by
  apply max_le
  .omega
  apply max_le
  .rcases low with z|z<;>omega
  .omega
 rcases low with z|z<;>omega
theorem M5f (a h m k u z:ℤ)
  (m0:0<=m) (h0: -1<=h) (z1:z<=1)
  (mk:m<=k+2) (ak:a/2<=k+2)
  (L5:
   (m<=k+1/\ -(max (a+2) (max (4*m+3) (2*m+a+2-h)))<=z+4*u) \/
   (-(a+2)<=z+4*u/\(k= -2 ->a+z<=1))):
  -2<=k+u:=by
 rcases L5 with ⟨mB,ord⟩|⟨ord,except⟩
 .have LL:0<=k+1:=by omega
  have up:max (a+2) (max (4*m+3) (2*m+a+2-h))<=4*(k+2)+2:=by
   apply max_le<;>try omega
  omega
 .by_cases low:k= -2
  .have h:=except low
   omega
  .omega
private theorem Kj (x:F) {a b c v H:E}
  (an:a≠0) (bn:b≠0) (hn:H≠0) (form:H=a*v^4+b*v^2+c)
  (n minV:ℤ) (vO:v=0\/minV<=ord x v)
  (aB:n<=ord x a+4*minV) (bB:n<=ord x b+2*minV) (cB:c=0\/n<=ord x c):
  n<=ord x H:=by
 have aV:a*v^4=0\/n<=ord x (a*v^4):=by
  by_cases z:v=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(4:ℕ)≠0),mul_zero])
  rw[Tp x an (pow_ne_zero 4 z),Vj x z]
  have v:=vO.resolve_left z
  exact Or.inr (by omega)
 have bV:b*v^2=0\/n<=ord x (b*v^2):=by
  by_cases z:v=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
  rw[Tp x bn (pow_ne_zero 2 z),Vj x z]
  have v:=vO.resolve_left z
  exact Or.inr (by omega)
 by_cases z:a*v^4+b*v^2=0
 .rw[form,z,zero_add] at hn ⊢
  exact cB.resolve_left hn
 have left:=uhn x z aV bV
 rw[min_self] at left
 have low:=uhn x (form ▸ hn) (Or.inr left) cB
 rwa [min_self,<-form] at low
theorem S1b (x:F) {a b c v p q r M k U H:E}
  (an:a≠0) (bn:b≠0) (qn:q≠0) (mn:M≠0) (kn:k≠0)
  (hn:H≠0) (form:H=a*v^4+b*v^2+c)
  (det:M^2*k=p^2+q*r) (me:ord x M=1)
  (a0:0<=ord x a) (b0:0<=ord x b) (c1:c=0\/1<=ord x c)
  (pd:Ou (a*c)=p^2) (qd:Ou (a*b)=q^2)
  (rd:Ou (b*c)=r^2)
  (qV:0<=ord x (q^2*v))
  (mix:v≠0 ->(p=0\/1<=2*ord x p+ord x v)/\(r=0\/1<=2*ord x r+ord x v))
  (o g y z f₂:ℤ) (o0: -1<=o) (g0:0<=g) (y0:0<=y) (y1:y<=1) (z1:z<=1)
  (fB:o=2*f₂+z) (fA:ord x a+ord x b-1=2*o+y)
  (qB:ord x q=o+2*g) (hB:ord x H=ord x a+3+z+4*ord x U):
  -2<=ord x k+ord x U:=by
 let α:=ord x a
 let β:=ord x b
 let θ:=ord x q
 let h:=β-1
 have a0':0<=α:=a0
 have b0':0<=β:=b0
 have pC:p=0\/(α+1)/2<=ord x p:=by
  apply u85 x pd
  by_cases z:c=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[Tp x an z]
  have cO:=c1.resolve_left z
  exact Or.inr (by unfold α;omega)
 have qC:(α+β)/2<=θ:=(u85 x qd (α+β)
  (Or.inr (by rw[Tp x an bn]))).resolve_left qn
 have rC:r=0\/(β+1)/2<=ord x r:=by
  apply u85 x rd
  by_cases z:c=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[Tp x bn z]
  have cO:=c1.resolve_left z
  exact Or.inr (by unfold β;omega)
 have kC:=HCi x qn mn kn det (α/2)
  (pC.imp_right (by omega)) (rC.imp_right (by intro rO;change _<=θ+_;omega))
 rw[me] at kC
 have fitBudget (SP:v=0\/1<=ord x v): -2<=ord x k+ord x U:=by
  have lo:=Kj x an bn hn form 1 1 SP
   (by omega) (by omega) c1
  rw[hB] at lo
  have ex (k2:ord x k= -2):α+z<=1:=by
   by_contra! ex
   have a1:α=1:=by omega
   have zEq:z=1:=by omega
   change α+β-1=2*o+y at fA
   have op:1<=o:=by omega
   have bp:2<=β:=by omega
   have qp:1<=θ:=by change θ=o+2*g at qB;omega
   have kd:=HCi x qn mn kn det 2
    (pC.imp_right (by omega)) (rC.imp_right (by intro rO;change _<=θ+_;omega))
   rw[me,k2] at kd
   omega
  have h': -(α+2)<=z+4*ord x U:=by change 1<=α+3+z+4*ord x U at lo;omega
  exact M5f α h 0 (ord x k) (ord x U) z (by omega)
   (by unfold h;omega) z1 (by omega) (by omega) (Or.inr ⟨h',ex⟩)
 by_cases SP:v=0\/1<=ord x v
 .exact fitBudget SP
 have vn:v≠0:=fun e=>SP (Or.inl e)
 have v0:ord x v<=0:=by by_contra! h;exact SP (Or.inr (by omega))
 let m:= -ord x v
 have vo:ord x v= -m:=by unfold m;ring
 have m0:0<=m:=by unfold m;omega
 obtain ⟨pV,rV⟩:=mix vn
 rw[Tp x (pow_ne_zero _ qn) vn,Vj x qn,vo] at qV
 rw[vo] at pV rV
 have L7:=HCi x qn mn kn det (m+1)
  (pV.imp_right (by omega)) (rV.imp_right (by omega))
 rw[me] at L7
 let P:=max (α+2) (max (4*m+3) (2*m+α+2-h))
 have aP:α+2<=P:=le_max_left _ _
 have mP:4*m+3<=P:=(le_max_left _ _).trans (le_max_right _ _)
 have bP:2*m+α+2-h<=P:=(le_max_right _ _).trans (le_max_right _ _)
 have wO:α+3-P<=ord x H:=by
  apply Kj x an bn hn form _ (-m) (Or.inr (by rw[vo]))
  .change α+3-P<=α+4*(-m)
   omega
  .change α+3-P<=β+2*(-m)
   unfold h at bP
   omega
  .exact c1.imp_right (by omega)
 rw[hB] at wO
 have uC: -P<=z+4*ord x U:=by change α+3-P<=α+3+z+4*ord x U at wO;omega
 exact M5f α h m (ord x k) (ord x U) z m0
  (by unfold h;omega) z1 (by omega) (by omega) (Or.inl ⟨by omega,uC⟩)
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open ubl ucP
open Polynomial ubY ujA udk ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 5800
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
theorem SlT {D:Mt} (s:Ra D)
  (i j:Fin 3) (p:K[X]) (pd:p^2=(D.gj i*D.gj j).derivative)
  (y:K[X]) (x:L):
  0<=ord x ((ext (KT p))^2*ext (iV s+KT y)):=by
 have h:=uy7 s i j
 rw[<-pd,map_pow] at h
 have eq:(KT p)^2*(iV s+KT y)=
  KT (D.gj i*(D.Pj j).comp (X^2)+D.gj j*(D.Pj i).comp (X^2)+p^2*y):=by
  simp only[mul_add,h,map_add,map_mul,map_pow]
 have m:=congrArg (ord x ∘ ext) eq
 simp only[Function.comp_apply,map_pow,map_mul,ucj] at m
 rw[m]
 positivity
theorem M5E {D:Mt} (p q r AKn:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative):
  let a:=ext (KT (D.gj 2))
  let b:=ext (KT (D.gj 1))
  let c:=ext (KT (D.f1.eval AKn))
  Ou (a*c)=(ext (KT (p+q*AKn)))^2/\
  Ou (a*b)=(ext (KT q))^2/\
  Ou (b*c)=(ext (KT (r+q*AKn^2)))^2:=by
 have pA:(p+q*AKn)^2=(D.gj 2*D.f1.eval AKn).derivative:=
  (urZ p q r AKn p2 q2 r2).1
 have rA:(r+q*AKn^2)^2=(D.gj 1*D.f1.eval AKn).derivative:=
  (urZ p q r AKn p2 q2 r2).2
 dsimp only
 constructor
 .rw[<-map_mul,<-map_mul,uh8,ufU,<-pA,map_pow,map_pow]
 constructor
 .rw[<-map_mul,<-map_mul,uh8,ufU,<-q2,map_pow,map_pow]
 .rw[<-map_mul,<-map_mul,uh8,ufU,<-rA,map_pow,map_pow]
theorem S2T {F:Type*} [Field F] [CharP F 2]
  (M k p q r y:F) (eq:M^2*k=p^2+q*r):
  M^2*k=(p+q*y)^2+q*(r+q*y^2):=by
 rw[add_pow_char _ _ 2]
 linear_combination eq-(q^2*y^2)*CharTwo.two_eq_zero (R:=F)
theorem G3Q (p q r y:K[X]):
  (ext (KT LY))^2*ext (udG p q r)=
   (ext (KT (p+q*y)))^2+ext (KT q)*ext (KT (r+q*y^2)):=by
 have Mn:LY≠0:=fun z=>by
  have h:=udu
  rw[z,natDegree_zero] at h
  omega
 have h:(KT LY)^2*udG p q r=(KT p)^2+KT q*KT r:=by
  unfold udG
  rw[mul_comm ((KT LY)^2),div_mul_cancel₀ _ (pow_ne_zero _ (nz _ Mn))]
 have K9:=congrArg ext h
 simp only[map_add,map_mul,map_pow] at K9 ⊢
 exact S2T _ _ _ _ _ _ K9
private theorem LC {D:Mt} (s:Ra D) (i:I) (one:D.k i=1)
  (p q r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Vn:iV s+KT (C (D.y i))≠0):
  let x:=BinaryIRSProfile.domain i
  let y:=C (D.y i)
  let V:=iV s+KT y
  let P:=KT (p+q*y)
  let R:=KT (r+q*y^2)
  (P=0\/1<=2*ord x P+ord x V)/\(R=0\/1<=2*ord x R+ord x V):=by
 let x:=BinaryIRSProfile.domain i
 let y:=C (D.y i)
 let c:=D.f1.eval y
 let δ:=s.p.comp (X^2)
 let u:=s.R+δ*y
 let V:=iV s+KT y
 have dn:δ≠0:=fun z=>s.hp ((uhb _).mp z)
 have eq:V=KT u/KT δ:=by
  unfold V u
  change KT s.R/KT δ+KT y=_
  rw[map_add,map_mul,add_div]
  field_simp[nz _ dn]<;>ring
 have un:u≠0:=fun z=>Vn (by change V=0;rw[eq,z,map_zero,zero_div])
 have oI:(X-C x)^8∣y-C (D.y i):=by unfold y;rw[sub_self];exact dvd_zero _
 obtain ⟨dc,db,da⟩:=u0q s i (by omega) y derivative_C oI
 have both (b w:K[X]) (sq:w^2=(b*c).derivative) (j:ℕ)
   (dw:(X-C x)^j*δ∣(b*u).derivative):
   KT w=0\/1<=2*ord x (KT w)+ord x V:=by
  by_cases wn:w=0
  .exact Or.inl (by rw[wn,map_zero])
  have cn:c≠0:=fun z=>pow_ne_zero 2 wn (by rw[sq,z,mul_zero,derivative_zero])
  have cc:1<=c.rootMultiplicity x:=by
   have c:=(le_rootMultiplicity_iff cn).mpr (uqS i)
   rw[one] at c
   exact c
  have h:=uw6 x b c u δ w j (2*D.k i) un dn wn sq dw dc
  rw[<-eq,one] at h
  right
  rw[AKm]
  exact (le_min (by omega) (by omega)).trans h
 exact ⟨both _ _ (urZ p q r y p2 q2 r2).1 _ da,
  both _ _ (urZ p q r y p2 q2 r2).2 _ db⟩
theorem ICq {D:Mt} (s:Ra D)
  (i:I) (one:D.k i=1) (p q r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (x:L) (ix:x=jK (BinaryIRSProfile.domain i)):
  let y:=C (D.y i)
  let V:=ext (iV s+KT y)
  let P:=ext (KT (p+q*y))
  let R:=ext (KT (r+q*y^2))
  V≠0->(P=0\/1<=2*ord x P+ord x V)/\(R=0\/1<=2*ord x R+ord x V):=by
 dsimp only
 intro vn
 have vN:iV s+KT (C (D.y i))≠0:=fun e=>vn (by rw[e,map_zero])
 obtain ⟨pa,ra⟩:=LC s i one p q r p2 q2 r2 vN
 rw[ix,Ccf jK _ _ vN]
 constructor
 .by_cases z:KT (p+q*C (D.y i))=0
  .exact Or.inl (by rw[z,map_zero])
  exact Or.inr (by rw[Ccf jK _ _ z];exact pa.resolve_left z)
 .by_cases z:KT (r+q*(C (D.y i))^2)=0
  .exact Or.inl (by rw[z,map_zero])
  exact Or.inr (by rw[Ccf jK _ _ z];exact ra.resolve_left z)
