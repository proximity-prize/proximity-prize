import ProximityPrize.SubmissionBinaryLower.LongRates78
import ProximityPrize.SubmissionBinaryLower.Geo74
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.CapsBilling65
import ProximityPrize.SubmissionBinaryLower.TJoin60
import ProximityPrize.SubmissionBinaryLower.TEdgePaid70
set_option Elab.async false
set_option linter.all false
section ProofsExpenseGoal69
section UnitExpenseGoal69
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table ube
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
open T60
class CLh:Prop where
 settle {x:ℕ ->ℚ} {z:ℚ} (row:DD2 x)
  (hz:z<=x 8)
  (Ac6:1000*x 1+1300*(2*x 4+x 5)<=318958000+1197*x 6)
  (Rl:1000*x 1+1317*(x 4+x 5)<=322680000+1145*x 6)
  (AIb:AMn x z)
  (AiF:uqt x z)
  (log:AZl x z):C5x x z
end ProximityPrize.SubmissionBinaryLower.ucl
end
end UnitExpenseGoal69
end ProofsExpenseGoal69
section ProofsTEdgeEnd70
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube ufC
open Polynomial ubl ubY ucB ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
attribute [local irreducible] LY
open ugh
set_option maxHeartbeats 2000000 in
theorem OoV {kind:ZR} {s:lI} {j l:ℕ} (q:VY) (p wt σ:ℤ) (rate:q.GoodW78 p wt σ ((2:ℤ)^l)) (hl:2<=l) {db dp dt b u n D:ℤ}
  (pr:AIk kind s) (mv:ukf db dp dt kind s)
  {NB:ℤ} (pos:0<=NB)
  (floor:8*(s.tE-2*db-dp)-4*(s.Np-s.W4+db)-34-31*kind.lowAllowance<=NB)
  (AFp:db=0 ->dp=0 ->uct.DQE kind s NB)
  (EGi:db=0 ->0<dp ->
    40*(s.tE-dp)-20*(s.Np-s.W4)+
      5*s.leading+5*s.RE-4*dp-28-7*kind.lowAllowance<=NB)
  (fj:l+2=j) (ft:Frame j l kind.lowAllowance b kind.threeCredit s.tE
    (2*s.Xq+s.RE) s.RE (s.Np-s.W4)
    s.Np s.leading s.kU u n D)
  {c x:ℤ} (AB3:DmS ((2:ℤ)^l) s.Np s.kU u n D c x)
  (node:s.Np=0  ->(kind.lowAllowance=1 \/kind.threeCredit=1)  ->s.RE=0)
  (WW:s.Np=0  ->2*s.Xq+s.RE=1  ->
    s.Np-s.W4=1  ->s.tE<=1)
  (Wu:0<s.Np  ->s.ABa<s.Np  ->
    0<s.leading+2*s.Np-(s.Np-s.W4)-
      (2*s.Xq+s.RE)  ->
    u=0/\ n-n%2<=D/\ min (s.leading+2*s.Np-(s.Np-s.W4)-
      (2*s.Xq+s.RE)) s.BQj<=(2:ℤ)^l*n):
  q.vZ db dp+wt*dt<=q.value kind.lowAllowance kind.threeCredit s.tE (2*s.Xq+s.RE)
  s.RE s.Np c x ((2:ℤ)^l*D)+p*NB+σ*(s.Np-s.W4+db):=by
 have GYq:0<s.Np ->kind.lowAllowance<=s.RE:=by
  intro gp
  have low:kind.lowAllowance=0 \/(kind.isNode=1/\ kind.lowAllowance=1):=by cases kind<;>decide
  rcases low with h|⟨hn,hi⟩
  .have:=pr.A7M;omega
  rw[pr.BO2 hn,if_pos gp,hi]
 have ord:=ft.ord
 obtain ⟨hσ,hp,hpn,hd,hx,hc,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .simpa only[VY.vZ,mul_zero,add_zero] using cost (E11 fj hl ft node WW AB3) GYq 0 (.inl rfl) NB pos (by simpa using floor)
    (fun gz=>Icg pr (AFp rfl rfl) gz ft.st.rn (by
     rcases ft.cases with part|part
     .exact part.2.1
     .have gp:=part.1;clear * - gp gz;omega))
 .obtain ⟨k,r,w,e⟩:=raw.RA pr
  have h2:(2:ℤ)*2^l∣2^j:=by
   rw[mul_comm,<-pow_succ];exact pow_dvd_pow _ (by omega)
  obtain ⟨z,hz⟩:=h2.trans ft.zd
  have hu:u=2*z:=by
   apply mul_left_cancel₀ (show (2:ℤ)^l≠0 by positivity)
   rw[ord,hz]
   linear_combination k-r+w
  have hd0:=ft.lo
  have hD:0<=D:=by omega
  have plus:=mul_nonneg hd (mul_nonneg (show (0:ℤ)<=2^l by positivity) hD)
  unfold VY.vZ VY.value
  rw[raw.low,raw.three]
  have no:=raw.noG
  rw[if_neg (by omega:¬ 0<s.Np)]
  have AFp:=mul_nonneg hc AB3.cn
  have extra:=mul_nonneg hx (ft.zn.trans AB3.cov)
  linear_combination mul_nonneg hpn pos+plus+AFp+extra-q.k*k-q.r*r-q.e*e-q.g*no-σ*w
 have ss:=raw.normalize pr
 have WU:0<s.Np  ->s.kU=0:=by
  intro h
  exact pr.A3N.resolve_left (by omega)
 have so:=raw.so pr 0 (by cases kind<;>decide) (by simp)
 have cc:0<=kind.lowAllowance:=by cases kind<;>decide
 have fs:=EgW (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) ft.gd ft.zd
   pr.Awx pr.BFv WU pr.AmB
   (by clear * - ord;omega) ft.lo
 obtain ⟨fr,ns,sh⟩:=fs (by
   intro gp cg lf
   have hn:=Wu gp cg (by clear * - lf;omega)
   unfold lI.BQj at hn
   clear * - hn
   omega)
 have adj:0<=dt-dt%2:=by have:=raw.pos;omega
 have A03:dt%2=0 \/(dt%2=1/\ (0:ℤ)=0/\ 3<=s.leading-4*dt+2*(dt%2)/\
    2-kind.lowAllowance<=2*s.Xq+s.RE-3*dt+dt%2/\
    2+s.RE-2*kind.lowAllowance<=2*s.Xq+s.RE-3*dt+dt%2):=by
   have ha:=raw.a
   have hb:=raw.b
   have hf:=pr.A0I
   have hs:=pr.A1c
   have he:=pr.Zd
   have hy:=pr.A7M
   have hd:=pr.AmH
   have hc:=pr.A1b
   have hi:kind.lowAllowance<=1:=by cases kind<;>decide
   clear * - ha hb hf hs he hy hd hc hi cc
   omega
 have h:=cost (E11 fj hl fr ns sh AB3) GYq (dt%2) A03 (NB+8*(dt-dt%2)) (by omega)
    (by clear * - adj floor; omega) (by
     intro gz
     have wi:=fr.cases
     have rn:=fr.st.rn
     have dp:=raw.pos
     have pc:=EGi rfl (by clear * - dp;omega)
     have ADK:=raw.a
     have se:=pr.A7M
     rcases wi with lowcase|highcase
     .have HDg:=lowcase.2.1
      clear * - HDg cc dp pos pc ADK se rn
      omega
     .have gp:=highcase.1;clear * - gp gz;omega)
 have extra:=mul_nonneg (sub_nonneg.mpr hp) adj
 have K6:=mul_nonneg hσ adj
 rw[raw.three]
 unfold VY.value at h ⊢
 unfold VY.vZ
 linear_combination h+extra+K6
set_option maxHeartbeats 750000 in
theorem O23 (data:A.AFC B r) (input:AaX A r)
    (MG Qw tP:K[X]) (hs:um0 data MG Qw tP)
    (j l:ℕ) (rate:VY) (X7 wt σ:ℤ) (RA:rate.GoodW78 X7 wt σ ((2:ℤ)^l)) (hl:2<=l) (hj:l+2=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
    (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
    (f:EL) (df:Ou f≠0) (hf:rho data=f^((2:ℕ)^l)) (x:L) {c ex:ℤ}
    (AB3:DmS ((2:ℤ)^l) (ord x (ext (KT (A.WT B))))
     (ord x (ext (KT B.den))) (ord x f) (ord x (f+1)) (ord x (Ou f/f)) c ex):
    let g:=ord x (ext (KT (A.WT B)))
    let y:=ord x (ext (A.AHp B))
    rate.vZ (ord x (ext (KT MG))) (ord x (ext (KT Qw)))+wt*ord x (ext (KT tP))<=
    rate.value (oM D x) (udQ D x)
      (ord x (ext A.AY2)) (2*ord x (ext (A.AZE B))+y) y
      g c ex
      ((2:ℤ)^l*ord x (Ou f/f))+X7*(uhB D MG Qw x:ℤ)+σ*(g-ord x (ext R)+ord x (ext (KT MG))):=by
 obtain ⟨kind,site⟩:=ujT D input.Kw x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.Kw input.ADn x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=DPG true data input j l (by omega) (by omega) (fun _=>by omega) J e Jn en lB Zm f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=Dti data input x
 have floor:=data.u7y input.p2 input.q2 input.r2 MG Qw x site pr
 have val:=OoV (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (Ou f/f)) rate X7 wt σ RA hl pr (hs x m kind site pr) (Int.natCast_nonneg _) floor
  (by
   intro hc ht
   rw[ucj] at hc ht
   exact uct.Fo8 data input.bn input.qn input.p2 input.q2 input.r2 MG Qw site pr
     (by exact_mod_cast hc) (by exact_mod_cast ht))
  (LEX data input MG Qw x site pr) hj
  ft AB3 node sh (LSr data x df hf pr)
 dsimp only[Ym.AFC.pointNumbers] at val
 exact val
theorem SBS (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
 (input:AaX A r) (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j)) (ON:Finset L):
 let H:ℤ:=((2^j:ℕ):ℤ)
 let K2:=ACN (C A.eta) B.num B.den
 Msk H K2.natDegree (ucG.AM7 (A.WT B) K2 ON):=by
 intro H K2
 have bn:=input.bn
 have width:=input.width
 have num:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B bn width).2
  rw[lB,natDegree_pow] at d
  exact d
 have Aa9:=ucG.usJ A B j J e Jn en lB Zm num ON
 have levels:H=16 \/H=32 \/H=64 \/H=128 \/H=256 \/H=512 \/1024<=H:=by
  by_cases up:10<=j
  .have b:(2:ℕ)^10<=2^j:=Nat.pow_le_pow_right (by decide) up
   unfold H;omega
  unfold H
  clear * - level up
  interval_cases j<;>norm_num
 let y:ℤ:=K2.natDegree
 let m:=ucG.AM7 (A.WT B) K2 ON
 have rows:(H=16) \/
   (H=32/\ y<=18560/\ 3*m<=17408+1*y) \/
   (H=32/\ 18624<=y) \/
   (H=64/\ y<=2560) \/
   (H=64/\ 2560<=y/\ y<=9344/\ 20*m<=0+11*y) \/
   (H=64/\ 9472<=y/\ y<=11904/\ 25*m<=0+13*y) \/
   (H=64/\ 12032<=y/\ y<=14208/\ 255*m<=13056+128*y) \/
   (H=64/\ 14336<=y) \/
   (H=128/\ 256<=y/\ y<=8192/\ 5*m<=400+2*y) \/
   (H=128/\ 8448<=y) \/
   (H=256/\ 512<=y/\ y<=3584/\ 3*m<=0+1*y) \/
   (H=256/\ 4096<=y) \/
   (H=512/\ 1024<=y/\ y<=3072/\ 8*m<=y-1016) \/
   (H=512/\ 4096<=y) \/
   (H=1024/\ 2048<=y/\ y<=2048/\ 1*m<=1+0*y) \/
   (1024<=H/\ 4096<=y):=by
  rcases levels with h|h|h|h|h|h|h
  .exact Or.inl h
  .have b:=(ucG.GXt A B j J e Jn en lB Zm num ON).Oel h
   have c:=Aa9.p32 h
   rw[h]
   clear * - b c y m
   unfold y m K2 at*
   norm_num<;>omega
  .have b:=ucG.SPy A B j J e Jn en lB Zm num ON h
   rw[h]
   clear * - b y m
   unfold y m K2 at*
   norm_num<;>omega
  .have b:=ucG.SPw A B j J e Jn en lB Zm num ON h
   rw[h]
   clear * - b y m
   unfold y m K2 at*
   norm_num<;>omega
  .have b:=Aa9.Ctp h
   rw[h]
   clear * - b y m
   unfold y m K2 at*
   norm_num<;>omega
  .have b:=Aa9.CZx h
   rw[h]
   clear * - b y m
   unfold y m K2 at*
   norm_num<;>omega
  have K8:2*H<=y:=by
   have hj:=A.EOb B bn width j J e lB Zm
   obtain ⟨low,high,ld,_,split⟩:=EOd j hj
   have deg:=A.u0d B j J e lB Zm low high ld split
   have val:y=max (2*H+4*(B.den.natDegree:ℤ)) (4*H*((J+high*e).natDegree:ℤ)):=by
    unfold y K2 H
    rw[deg,pow_add]
    push_cast
    ring_nf
   omega
  have last:(H=1024/\ 2048<=y/\ y<=2048/\ 1*m<=1+0*y) \/(1024<=H/\ 4096<=y):=by
   by_cases equal:H=1024
   .have b:=Aa9.DcC equal
    unfold y m K2 at*
    omega
   have high:=Aa9.pow (show 1024<H by omega)
   omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (last))))))))))))))
 exact rows
private theorem K3 {v:K[X]} (vn:v≠0) (S:Finset L)
  (hv:AAa (ext (KT v))⊆S):
   (∑ x∈S,ord x (ext (KT v)))=(v.natDegree:ℤ):=by
 have nz:KT v≠0:=fun he=>
  vn ((IsFractionRing.injective K[X] E) (by simpa [KT] using he))
 rw[yA _ S hv,uec _ _ nz,AAJ]
private theorem K4 (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (input:AaX A r) (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gd:A.WT B=J ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j))
  (ON:Finset L):
  4*(∑ x∈ON,uf0 j J x)+2*((2^j:ℕ):ℤ)<=
   4*(B.den.natDegree:ℤ)+((ACN (C A.eta) B.num B.den).natDegree:ℤ):=by
 let H:=(2:ℕ) ^ j
 let ARw:=ACN (C A.eta) B.num B.den
 obtain ⟨low,high,ld,lin,split⟩:=EOd j (A.EOb B input.bn input.width j J e gd ed)
 let P:=J+high*e
 have de:ARw.natDegree=max (2*H+4*B.den.natDegree) (4*(H*P.natDegree)):=by
  unfold ARw P H
  rw[A.u0d B j J e gd ed low high ld split,pow_add]
  ring_nf
 have BSg:B.den.natDegree=H*e.natDegree:=by rw[ed,natDegree_pow]
 have Gb2:4*(H*(J*e).derivative.natDegree)+2*H<=4*B.den.natDegree+ARw.natDegree:=by
  have eq:(J*e).derivative=high.derivative*e^2+(P*e).derivative:=by
   have exp:P*e=J*e+high*e^2:=by unfold P;ring
   rw[exp,derivative_add,derivative_mul (f:=high),show (e^2).derivative=0 by rw[derivative_pow];simp [CharTwo.two_eq_zero (R:=K)],mul_zero,add_zero]
   linear_combination -CharTwo.two_eq_zero (R:=K[X])*high.derivative*e^2
  have h:(high.derivative*e^2).natDegree<=2*e.natDegree:=
   natDegree_mul_le.trans (by rw[natDegree_pow];omega)
  have t:(P*e).derivative.natDegree<=P.natDegree+e.natDegree-1:=
   (natDegree_derivative_le (P*e)).trans (Nat.sub_le_sub_right natDegree_mul_le 1)
  have sum:=natDegree_add_le (high.derivative*e^2) (P*e).derivative
  rw[<-eq] at sum
  by_cases s1:(J*e).derivative.natDegree<=2*e.natDegree
  .have bl:=Nat.mul_le_mul_left H s1
   rw[mul_left_comm H 2] at bl
   omega
  have b:(J*e).derivative.natDegree+1<=P.natDegree+e.natDegree:=by omega
  have bl:=Nat.mul_le_mul_left H b
  rw[mul_add,mul_one,mul_add] at bl
  omega
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have J0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have e0:=(Polynomial.map_ne_zero_iff hjK).mpr en
 have diff:(J.map jK*e.map jK).derivative=((J*e).derivative).map jK:=by
  rw[<-Polynomial.map_mul,derivative_map]
 have nz:(J.map jK*e.map jK).derivative≠0:=by
  rw[diff];exact (Polynomial.map_ne_zero_iff hjK).mpr df
 have Etz:=HC7 (J.map jK) (e.map jK) J0 e0 nz ON
 rw[diff,natDegree_map_eq_of_injective hjK] at Etz
 have DnY:
   (∑ x∈ON,uf0 j J x)=
    ((H:ℤ)*(∑ x∈ON,(((J.map jK).rootMultiplicity x:ℤ) -
     ((J.map jK).rootMultiplicity x:ℤ) % 2))):=by
  unfold uf0
  rw[<-Finset.mul_sum]
 rw[DnY]
 have Ilb:4*((H:ℤ)*((J*e).derivative.natDegree:ℤ))+2*(H:ℤ)<=
   4*(B.den.natDegree:ℤ)+(ARw.natDegree:ℤ):=by
  exact_mod_cast Gb2
 have A96:4*((H:ℤ)*(∑ x∈ON,(((J.map jK).rootMultiplicity x:ℤ) -
   ((J.map jK).rootMultiplicity x:ℤ) % 2)))<=
   4*((H:ℤ)*((J*e).derivative.natDegree:ℤ)):=by
  have h4H:(0:ℤ)<=4*(H:ℤ):=by positivity
  have h:=mul_le_mul_of_nonneg_left Etz h4H
  linarith only[h]
 exact (add_le_add_left A96 (2*(H:ℤ))).trans Ilb
theorem Mxg (data:A.AFC B r) (input:AaX A r)
 (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
 (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j)) (root:EL)
 (hf:rho data=root^(2^(j-2))) (hdr:Ou root≠0)
 (hRz:Axb (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom=0):
 uoJ A B r:=by
 intro MG Qw tP tn cn pn AT3
 right
 right
 let l:=j-2
 let h:ℤ:=2^l
 let H:ℤ:=((2^j:ℕ):ℤ)
 let K2:=ACN (C A.eta) B.num B.den
 let y:ℤ:=K2.natDegree
 let log:=Ou root/root
 let ON:=((((CLn A B ∪ AAa (ext (KT tP))) ∪ AAa (ext (KT MG))) ∪
       AAa (ext (KT Qw))) ∪ AAa (ext (KT B.den))) ∪
       AAa log
 let m:=ucG.AM7 (A.WT B) K2 ON
 have lj:l+2=j:=by dsimp only[l];omega
 have hl:2<=l:=by omega
 have hh:H=4*h:=by dsimp only[H,h];rw[<-lj,Nat.cast_pow,Nat.cast_ofNat,pow_add];ring
 have rn:root≠0:=by intro z;exact CW2 data (by rw[hf,z,zero_pow (by positivity)])
 have dn:h*(∑ x∈ON,ord x log)<= -h:=by
  rw[yA _ ON Finset.subset_union_right]
  have ld:Mb log<= -1:=utG rn hdr
  have:=mul_le_mul_of_nonneg_left ld (show 0<=h by dsimp only[h];positivity)
  rwa[mul_neg_one] at this
 have ac:=AG2 data input j J e Jn en lB Zm df ON (by
  exact Finset.subset_union_left.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))))
 have ts:=K3 tn ON (Finset.subset_union_right.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))))
 have cs:=K3 cn ON (Finset.subset_union_right.trans
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)))
 have ps:=K3 pn ON (Finset.subset_union_right.trans
    (Finset.subset_union_left.trans Finset.subset_union_left))
 obtain ⟨AB3,AGO,bp⟩:=SBR data input j l level lj J e Jn en df lB Zm root hdr hRz
       ON (Finset.subset_union_right.trans Finset.subset_union_left)
 have ye:(y:ℚ)=LV (SV A B r):=by
  dsimp only[y,K2];rw[Int.cast_natCast,umx (A:=A) (B:=B) (r:=r)]
 have ht:2*H<=y:=by
  have ly:=ICW (B:=B) input j J e lB Zm (r:=r)
  rw[<-ye] at ly
  dsimp only[H];exact_mod_cast ly
 have bc:8*((∑ x∈ON,AB3 x:ℤ):ℚ)<=
     6*(SV A B r 18-SV A B r 19)+LV (SV A B r):=by
  have pp:=Int.cast_le (R:=ℚ).mpr AGO
  push_cast at pp
  rw[uqq (A:=A) (B:=B) (r:=r),
     umx (A:=A) (B:=B) (r:=r)] at pp
  push_cast
  linarith only[pp]
 have BfS:4*((∑ x∈ON,uf0 j J x:ℤ):ℚ)+8*h<=
     2*(SV A B r 18-SV A B r 19)+LV (SV A B r):=by
  have f:=K4 A B input j J e Jn en df lB Zm ON
  rw[show ((2^j:ℕ):ℤ)=4*h from hh] at f
  have pp:=Int.cast_le (R:=ℚ).mpr f
  push_cast at pp
  rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at pp
  push_cast
  linarith only[pp]
 have FpB:BK0 (SV A B r) h H y m MG.natDegree Qw.natDegree (ujD D MG Qw):=by
  have num:2^j*J.natDegree=524288+B.den.natDegree:=by
   have d:=(A.uln B input.bn input.width).2
   rw[lB,natDegree_pow] at d
   exact d
  have A0N:=ucG.usJ A B j J e Jn en lB Zm num ON
  have I7u:h<=256 \/512<=h:=by
   rcases le_or_gt l 8 with lo|hi
   .left;exact show (2:ℤ)^l<=2^8 from pow_le_pow_right₀ (by decide) lo
   .right;exact show (2:ℤ)^9<=2^l from pow_le_pow_right₀ (by decide) (by omega)
  refine ⟨?_,?_,ye,hh,ht,ucG.Mpg _ _ _,?_,?_,?_,?_,?_,?_,I7u⟩
  case refine_3=>
   intro h64
   refine ⟨?_,A0N.BmI h64⟩
   intro yl
   have c:=A0N.FnR h64
   have b:=A0N.GSE h64
   change 2304<y \/2*m<=y+8 \/(768<=y/\ 256*m<=8768+129*y) at c
   change y<=2304 \/(32768<=y/\ _) \/_ at b
   clear * - b c y m yl ht h64
   unfold y m K2 at*
   omega
  case refine_4=>
   intro BnX hy
   have low:=A0N.JtY BnX
   have tail:=A0N.FG8 BnX
   have hj:=A.EOb B input.bn input.width j J e lB Zm
   obtain ⟨AqA,A9F,ld9,_,EsI⟩:=EOd j hj
   have deg:=A.u0d B j J e lB Zm AqA A9F ld9 EsI
   have val:y=max (2*H+4*(B.den.natDegree:ℤ)) (4*H*((J+A9F*e).natDegree:ℤ)):=by
    unfold y K2 H
    rw[deg,pow_add]
    push_cast
    ring_nf
   have de:(B.den.natDegree:ℤ)=H*(e.natDegree:ℤ):=by
    rw[Zm,natDegree_pow,Nat.cast_mul]
   rw[de,BnX] at val
   by_cases short:y<=768
   .left
    refine ⟨short,?_⟩
    have K7:=(A0N.CWP BnX).1
    have K5:=A0N.BKU BnX
    clear * - val low short K7 K5 m y K2
    unfold y m K2 at*
    omega
   by_cases LN:y<=2048
   .exact Or.inr (Or.inl ⟨by omega,LN,by
      clear * - low short LN y m
      unfold y m K2 at*
      omega⟩)
   right;right
   by_cases medium:y<=3840
   .exact Or.inl ⟨by omega,medium,by
      clear * - low medium LN y m
      unfold y m K2 at*
      omega⟩
   right
   by_cases ZU:y<=6144
   .exact Or.inl ⟨by omega,ZU,by
      obtain ⟨_,p9,q9,r9,s9,t9⟩:=A0N.FDx BnX
      clear * - low ZU medium y m val p9 q9 r9 s9 t9 de B BnX
      rw[BnX] at de
      unfold y m K2 at*
      omega⟩
   exact Or.inr ⟨by omega,by
    clear * - tail ZU hy y m
    unfold y m K2 at*
    omega⟩
  case refine_5=>
   intro BnX hy yu
   have c:=A0N.EHT BnX
   have SP:1000*m<=899376+246*y-276*(B.den.natDegree:ℤ):=by
    clear * - c hy yu y m B
    unfold y m K2 at*
    omega
   have cast:=Int.cast_le (R:=ℚ).mpr SP
   push_cast at cast
   rw[uqq (A:=A) (B:=B) (r:=r)] at cast
   exact cast
  case refine_6=>
   intro FRa hy
   have c:=A0N.Ctp FRa
   clear * - c hy y m
   unfold y m K2 at*
   omega
  case refine_7=>
   intro h64 hy yu
   have c:=(A0N.EsA h64).1.1
   clear * - c hy yu y m
   unfold y m K2 at*
   omega
  .intro q proof
   refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ac,dn,bc,?_⟩
   have pp:=Finset.sum_le_sum (s:=ON) (fun x _=>
     SBP data input MG Qw tP (AT3 data) j l q proof hl lj J e Jn en lB Zm root hdr hf x (bp x))
   simp only[VY.vZ,VY.value,Finset.sum_sub_distrib,Finset.sum_add_distrib,
     <-Finset.mul_sum,cs,ps] at pp
   exact pp
  .intro q X7 proof
   refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,(∑x∈ON,(uhB D MG Qw x:ℤ)),_,ac,dn,bc,?_,?_⟩
   .exact_mod_cast usT D MG Qw ON
   have pp:=Finset.sum_le_sum (s:=ON) (fun x _=>
     SBQ data input MG Qw tP (AT3 data) j l q X7 proof hl lj J e Jn en lB Zm root hdr hf x (bp x))
   simp only[VY.vZ,VY.value,Finset.sum_sub_distrib,Finset.sum_add_distrib,
     <-Finset.mul_sum,cs,ps] at pp
   exact pp
  intro q X7 proof
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,(∑x∈ON,(uhB D MG Qw x:ℤ)),_,ac,BfS,dn,bc,?_,?_⟩
  .exact_mod_cast usT D MG Qw ON
  have pp:=Finset.sum_le_sum (s:=ON) (fun x _=>
    LIV data input MG Qw tP (AT3 data) j l q X7 0 (VY.freeP9 proof) hl lj J e Jn en lB Zm root hdr hf x (bp x))
  simp only[VY.vZ,VY.value,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    zero_mul,add_zero,<-Finset.mul_sum,cs,ps] at pp
  exact pp
 have po:CLk (SV A B r) h H y m MG.natDegree Qw.natDegree (ujD D MG Qw) tP.natDegree:=by
  refine ⟨?_,?_,?_,?_,?_⟩
  .intro BnX hy yu
   have num:2^j*J.natDegree=524288+B.den.natDegree:=by
    have deg:=(A.uln B input.bn input.width).2
    rw[lB,natDegree_pow] at deg
    exact deg
   have A0N:=ucG.usJ A B j J e Jn en lB Zm num ON
   have c:=A0N.EHT BnX
   have SP:1000*m<=899376+246*y-276*(B.den.natDegree:ℤ):=by
    clear * - c hy yu y m B
    unfold y m K2 at*
    omega
   have cast:=Int.cast_le (R:=ℚ).mpr SP
   push_cast at cast
   rw[uqq (A:=A) (B:=B) (r:=r)] at cast
   exact cast
  .intro BnX hy
   have hj:=A.EOb B input.bn input.width j J e lB Zm
   obtain ⟨AqA,A9F,ld9,_,EsI⟩:=EOd j hj
   have deg:=A.u0d B j J e lB Zm AqA A9F ld9 EsI
   have val:y=max (2*H+4*(B.den.natDegree:ℤ)) (4*H*((J+A9F*e).natDegree:ℤ)):=by
    unfold y K2 H
    rw[deg,pow_add]
    push_cast
    ring_nf
   have de:(B.den.natDegree:ℤ)=H*(e.natDegree:ℤ):=by
    rw[Zm,natDegree_pow,Nat.cast_mul]
   rw[de,BnX] at val
   rw[BnX] at de
   have step:139264<=16*y+2*(B.den.natDegree:ℤ):=by
    clear * - val de hy
    omega
   have cast:=Int.cast_le (R:=ℚ).mpr step
   push_cast at cast
   rw[uqq (A:=A) (B:=B) (r:=r)] at cast
   linarith only[cast]
  .intro q X7 wt proof
   refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,(∑x∈ON,(uhB D MG Qw x:ℤ)),_,ac,BfS,dn,bc,?_,?_⟩
   .exact_mod_cast usT D MG Qw ON
   have pp:=Finset.sum_le_sum (s:=ON) (fun x _=>
     LIV data input MG Qw tP (AT3 data) j l q X7 wt proof hl lj J e Jn en lB Zm root hdr hf x (bp x))
   simp only[VY.vZ,VY.value,Finset.sum_sub_distrib,Finset.sum_add_distrib,
     <-Finset.mul_sum,cs,ps,ts] at pp
   exact pp
  .rcases (M7X data input).1 with ⟨eq,_⟩|⟨eq,_⟩|⟨_,le⟩
   .exact Or.inl eq.le
   .exact Or.inr eq.le
   .exact Or.inl le
  intro q X7 wt σ proof
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,(∑x∈ON,(uhB D MG Qw x:ℤ)),_,ac,BfS,dn,bc,?_,?_⟩
  .exact_mod_cast usT D MG Qw ON
  have pp:=Finset.sum_le_sum (s:=ON) (fun x _=>
    O23 data input MG Qw tP (AT3 data) j l q X7 wt σ proof hl lj J e Jn en lB Zm root hdr hf x (bp x))
  simp only[VY.vZ,VY.value,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    <-Finset.mul_sum,cs,ps,ts] at pp
  exact pp
 exact Re7 FpB po (SBS B input j level J e Jn en lB Zm ON)
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeEnd70
