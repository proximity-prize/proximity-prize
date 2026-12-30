import ProximityPrize.SubmissionBinaryLower.TEdgePoint70
import ProximityPrize.SubmissionBinaryLower.TShiftPoint70
import ProximityPrize.SubmissionBinaryLower.TMovePoint69
import ProximityPrize.SubmissionBinaryLower.TLongCaps68
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
private theorem L5 {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
  (x:F) {B:FractionRing F[X]} (Bn:B≠0) (dB:Ou B≠0)
  (ne:B+1≠0) (unit:ord x B=0):
  ord x (B+1)-ord x (B+1) % 2<=ord x (Ou B/B):=by
 have d:Ou (B+1)=Ou B:=by
  rw[ufR,<-map_one (algebraMap F[X] (FractionRing F[X])),
   ufU,derivative_one,map_zero,add_zero]
 rw[AOi x dB Bn,unit,sub_zero,<-d]
 have lo:=ugV x ne (d.symm ▸ dB)
 omega
private theorem K6 (data:A.AFC B r) (x:L) {f:EL}
  (df:Ou f≠0) {l:ℕ} (hf:rho data=f^(2^l))
  {kind:ZR} {m:ℤ} (pr:AIk kind (data.pointNumbers x m))
  (hz:(data.pointNumbers x m).kU=0)
  (hF:0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).Np -
   ((data.pointNumbers x m).Np-(data.pointNumbers x m).W4) -
   (2*(data.pointNumbers x m).Xq+(data.pointNumbers x m).RE))
  (hS:0<(data.pointNumbers x m).BQj):
  let n:=data.pointNumbers x m
  ord x f=0/\f+1≠0/\
   min (n.leading+2*n.Np-(n.Np-n.W4)-
     (2*n.Xq+n.RE)) n.BQj<=
    ((2^l:ℕ):ℤ)*ord x (f+1):=by
 let n:=data.pointNumbers x m
 have h1:f+1≠0:=by
  intro h
  have e:f=1:=(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  apply df
  rw[e,<-map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero]
 have hp:rho data+1=(f+1)^(2^l):=by rw[hf,add_pow_char_pow _ _ 2 l,one_pow]
 have ea:ext (A6U data)≠0:=AWI
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (AXR B.ASI)
   (mul_ne_zero (pow_ne_zero _ (AXR (C_ne_zero.mpr A.AoP))) (AXR D.ucc)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.ulL B)))
 have eb:ext (B04 A B)≠0:=AWI
  (div_ne_zero (mul_ne_zero (AXR data.Ba0) (AXR A.Ow.ASI)) data.terminalCross_ne)
 have es:ext (A6U data)+ext (B04 A B)≠0:=by
  rw[<-uwA data,hp]
  exact pow_ne_zero _ h1
 have hm:=ulG x ea eb es
 rw[<-uwA data,hp,Vj x h1] at hm
 have ⟨oa,ob⟩:=u2r data x
 change ord x (ext (A6U data))=n.kU+n.leading+
  2*(n.Np-3*n.Xq)+n.Akp-2*n.BmC-n.RE at oa
 change ord x (ext (B04 A B))=n.BQj at ob
 have oa':ord x (ext (A6U data))=n.leading+2*n.Np-
   (n.Np-n.W4)-(2*n.Xq+n.RE):=by
  linarith only[oa,hz,pr.CNO,pr.BTx,pr.det_eq]
 rw[oa',ob] at hm
 have hn:0<ord x (f+1):=by
  have AVb:=lt_min hF hS
  have AGG:(0:ℤ)<((2^l:ℕ):ℤ):=by positivity
  by_contra! he
  exact (not_le_of_gt AVb) (hm.trans (mul_nonpos_of_nonneg_of_nonpos AGG.le he))
 have eq:(1:EL)+(f+1)=f:=by
  rw[add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have CRy:=uiJ x (one_ne_zero:(1:EL)≠0) h1 (by simpa only [ord_one] using hn)
 rw[eq,ord_one] at CRy
 exact ⟨CRy.2,h1,hm⟩
theorem IEh (data:A.AFC B r) (x:L)
    {f:EL} (df:Ou f≠0) (hf:rho data=f^((2:ℕ)^0))
    {kind:ZR} {m:ℤ} (pr:AIk kind (data.pointNumbers x m)):
    let s:=data.pointNumbers x m
    let i:=kind.lowAllowance
    let r:=2*s.Xq+s.RE
    let g:=s.Np
    let w:=g-s.W4
    let n:=ord x (f+1)
    ∀ c:ℤ,4*c<=s.leading ->2*c<=s.middle+i ->
    0<g ->r+i<2*g+3*c ->w+r<s.leading+2*g ->
     ord x f=0/\ 0<n/\ (s.leading+2*g-w-r<=n \/2*g+3*c-r-i<=2*n):=by
 intro s i r g w n c ca cb gp sr sf
 have fc:3*c<=s.AVK+i:=by
  have a:=pr.A0I
  have b:=pr.A1c
  change s.leading+s.middle=2*s.AVK+s.AUI at a
  change s.AUI=0\/s.AUI=1 at b
  have ip:0<=i:=by change 0<=kind.lowAllowance;cases kind<;>decide
  clear * - a b ca cb ip
  omega
 have er:r=s.AVK+2*s.ABa:=by
  have a:=pr.Zd
  have b:=pr.AmH
  change s.AVK=2*s.Aiw+s.RE at a
  change s.Xq=s.Aiw+s.ABa at b
  unfold r
  omega
 have ls:2*g+3*c-r-i<=2*s.BQj:=by
  have fp:=pr.AmB
  change 0<=s.AOs at fp
  change 2*g+3*c-r-i<=2*(g+s.AOs-s.ABa)
  clear * - fc er fp
  omega
 have hz:=pr.A3N.resolve_left (ne_of_gt gp)
 have lf:0<s.leading+2*g-w-r:=by omega
 have lg:0<s.BQj:=by omega
 obtain ⟨un,_,pm⟩:=K6 data x df (l:=0) hf pr hz lf lg
 change min (s.leading+2*g-w-r) s.BQj<=((2^0:ℕ):ℤ)*n at pm
 norm_num at pm
 refine ⟨un,?_⟩
 clear * - lf lg pm ls
 omega
set_option maxHeartbeats 180000 in
private theorem L6 (data:A.AFC B r) (x:L)
    {f:EL} (df:Ou f≠0) (hf:rho data=f^((2:ℕ)^6))
    {kind:ZR} {m:ℤ} (pr:AIk kind (data.pointNumbers x m)):
    let s:=data.pointNumbers x m
    0<s.Np ->s.ABa<s.Np ->
      0<s.leading+2*s.Np-(s.Np-s.W4)-
        (2*s.Xq+s.RE) ->
      ord x f=0/\ ord x (f+1)-ord x (f+1)%2<=ord x (Ou f/f)/\
       min (s.leading+2*s.Np-(s.Np-s.W4)-
          (2*s.Xq+s.RE)) s.BQj<=64*ord x (f+1):=by
 intro s gp cg lf
 have hz:=pr.A3N.resolve_left (ne_of_gt gp)
 have hS:0<s.BQj:=by
  unfold lI.BQj
  exact sub_pos.mpr (lt_of_lt_of_le cg (le_add_of_nonneg_right pr.AmB))
 have fn:f≠0:=by intro hn;exact CW2 data (by rw[hf,hn,zero_pow (by decide)])
 obtain ⟨un,plus,pm⟩:=K6 data x df (l:=6) hf pr hz lf hS
 exact ⟨un,L5 x fn df plus un,pm⟩
set_option maxHeartbeats 600000 in
theorem SRO (data:A.AFC B r) (input:AaX A r)
    (MG Qw tP:K[X]) (hs:um0 data MG Qw tP)
    (j:ℕ) (hj:9<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
    (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
    (f:EL) (df:Ou f≠0) (hf:rho data=f^((2:ℕ)^6)) (x:L):
    let g:=ord x (ext (KT (A.WT B)))
    let y:=ord x (ext (A.AHp B))
    166*ord x (ext (KT MG))+104*ord x (ext (KT Qw))<=
      52*ord x (ext A.AY2)+52*(2*ord x (ext (A.AZE B))+y)-104*y-
      10*(g-ord x (ext R))-52*g+92*oM D x-
      208*udQ D x+52*(64*ord x (Ou f/f))+320*(if 0<g then y else 0)+(uhB D MG Qw x:ℤ):=by
 obtain ⟨kind,site⟩:=ujT D input.Kw x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.Kw input.ADn x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=CWZ data input j 6 (OB hj) (.inl hj) J e Jn en lB Zm f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=Dti data input x
 have direct:=data.uso input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
  input.norm input.width input.Kw input.ADn x site MG Qw pr
 have AOE:=data.utH input.p2 input.q2 input.r2 MG Qw x site pr input.bn input.qn direct
 have val:=SRS (j:=j) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (Ou f/f)) pr (hs x m kind site pr) (Int.natCast_nonneg _) AOE hj
  ft node sh (L6 data x df hf pr)
 dsimp only[Ym.AFC.pointNumbers] at val
 exact val
set_option maxHeartbeats 180000 in
theorem SRN (data:A.AFC B r) (input:AaX A r)
    (MG Qw tP:K[X]) (hs:um0 data MG Qw tP)
    (j:ℕ) (hj:9<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
    (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
    (f:EL) (df:Ou f≠0) (hf:rho data=f^((2:ℕ)^6)) (x:L):
    let g:=ord x (ext (KT (A.WT B)))
    let y:=ord x (ext (A.AHp B))
    169*ord x (ext (KT MG))+106*ord x (ext (KT Qw))<=
      53*ord x (ext A.AY2)+53*(2*ord x (ext (A.AZE B))+y)-106*y-
      10*(g-ord x (ext R))-53*g+63*oM D x-
      212*udQ D x+53*(64*ord x (Ou f/f))+142*(if 0<g then y else 0):=by
 obtain ⟨kind,site⟩:=ujT D input.Kw x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.Kw input.ADn x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=CWZ data input j 6 (OB hj) (.inl hj) J e Jn en lB Zm f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=Dti data input x
 have val:=SRR (j:=j) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (Ou f/f)) pr (hs x m kind site pr) hj
  ft node sh (L6 data x df hf pr)
 dsimp only[Ym.AFC.pointNumbers] at val
 exact val
set_option maxHeartbeats 180000 in
private theorem K3 (data:A.AFC B r) (x:L)
    {l:ℕ} {f:EL} (df:Ou f≠0) (hf:rho data=f^((2:ℕ)^l))
    {kind:ZR} {m:ℤ} (pr:AIk kind (data.pointNumbers x m)):
    let s:=data.pointNumbers x m
    0<s.Np ->s.ABa<s.Np ->
      0<s.leading+2*s.Np-(s.Np-s.W4)-
        (2*s.Xq+s.RE) ->
      ord x f=0/\ ord x (f+1)-ord x (f+1)%2<=ord x (Ou f/f)/\
       min (s.leading+2*s.Np-(s.Np-s.W4)-
          (2*s.Xq+s.RE)) s.BQj<=(2:ℤ)^l*ord x (f+1):=by
 intro s gp cg lf
 have hz:=pr.A3N.resolve_left (ne_of_gt gp)
 have hS:0<s.BQj:=by
  unfold lI.BQj
  exact sub_pos.mpr (lt_of_lt_of_le cg (le_add_of_nonneg_right pr.AmB))
 have fn:f≠0:=by intro hn;exact CW2 data (by rw[hf,hn,zero_pow (by positivity)])
 obtain ⟨un,plus,pm⟩:=K6 data x df (l:=l) hf pr hz lf hS
 refine ⟨un,L5 x fn df plus un,?_⟩
 simpa only [Nat.cast_pow,Nat.cast_ofNat] using pm
set_option maxHeartbeats 180000 in
theorem utD (data:A.AFC B r) (input:AaX A r)
    (MG Qw tP:K[X]) (hs:um0 data MG Qw tP)
    (j l:ℕ) (rate:ueU) (RA:rate.AJK j l) (hl:1<=l) (hj:l+3<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
    (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
    (f:EL) (df:Ou f≠0) (hf:rho data=f^((2:ℕ)^l)) (x:L):
    let g:=ord x (ext (KT (A.WT B)))
    let y:=ord x (ext (A.AHp B))
    rate.vZ (ord x (ext (KT MG))) (ord x (ext (KT Qw)))<=
    rate.value (ord x (ext A.AY2)) (2*ord x (ext (A.AZE B))+y) y
      (g-ord x (ext R)) g (oM D x) (udQ D x)
      ((2:ℤ)^l*ord x (Ou f/f)):=by
 obtain ⟨kind,site⟩:=ujT D input.Kw x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.Kw input.ADn x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=CWZ data input j l (OB hj) (.inl hj) J e Jn en lB Zm f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=Dti data input x
 have val:=SlR (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (Ou f/f)) rate RA hl pr (hs x m kind site pr) hj
  ft node sh (K3 data x df hf pr)
 dsimp only[Ym.AFC.pointNumbers] at val
 exact val
open ugh
private def K4 (kind:ZR) (s:lI) (O7:ℤ):Prop:=
 kind.isNode=1 ->kind.lowAllowance=0 ->kind.threeCredit=0 ->
 s.middle=0 ->s.leading=1 ->s.tE=2 ->
 s.Np-s.W4=0 ->s.RE=0 ->
 uct.Limits s kind.isNode 3 ->4<=O7
set_option maxHeartbeats 1500000 in
private theorem Kj (data:A.AFC B r) (input:AaX A r)
 (MG Qw:K[X]) {x:L} {kind:ZR} (AGx:BYj D x kind)
 {m:ℤ} (pr:AIk kind (data.pointNumbers x m))
 (c:rootMultiplicity x (MG.map (algebraMap K L))=0)
 (t:rootMultiplicity x (Qw.map (algebraMap K L))=0):
 K4 kind (data.pointNumbers x m) (uhB D MG Qw x):=by
 let n:=data.pointNumbers x m
 intro hn hi hv hm ha hk hw he lm
 have v:=uct.valid data input.bn input.qn input.p2 input.q2 AGx pr (O:=3)
   (by rw[hn,hi,hv];decide) (by simpa using lm)
 obtain ⟨me,al,_⟩:=AGx.site_values
 have av:ord x (ext (KT (D.gj 2)))=1:=ha
 have bv:ord x (ext (KT (D.gj 1)))=1:=by
  have eq:ord x (ext (KT (D.gj 1)))=n.middle+kind.isNode:=by
   rw[<-me];exact (sub_add_cancel _ _).symm
  rw[eq,show n.middle=0 from hm,hn,zero_add]
 have ro:ord x (ext (KT D.APd))=11*ord x (ext (KT LY))+n.leading+n.RE+
   4*n.Akp:=data.resultant_order input.p2 input.q2 input.r2 x
 have sv:n.Akp=n.oA+n.W4-n.Np:=pr.BTx
 have dm:n.oA=2*n.tE:=pr.det_eq
 rw[me,hn,sv,dm,ucj] at ro
 rw[ucj] at me av bv
 change n.tE=2 at hk
 change n.leading=1 at ha
 change n.Np-n.W4=0 at hw
 change n.RE=0 at he
 have rr:(D.APd.map (algebraMap K L)).rootMultiplicity x=28:=by clear * - ro ha he hw hk;omega
 have br:((D.gj 1).map (algebraMap K L)).rootMultiplicity x=1:=by exact_mod_cast bv
 have ar:((D.gj 2).map (algebraMap K L)).rootMultiplicity x=1:=by exact_mod_cast av
 have nr:((LY.map (algebraMap K L)).rootMultiplicity x)=1:=by omega
 have bound:4<=uct.O7 D x 28 45:=by
  have ex:∃u,uct.Valid D x u:=⟨3,v⟩
  have lo:=Nat.find_min' ex v
  rw[uct.O7,uct.EGx,br,if_pos (by decide),uct.Ba7,uct.At3,dif_pos ex,ar,br]
  split_ifs<;>omega
 apply Int.ofNat_le.mpr
 unfold uhB
 rw[c,t,al,hi,nr,rr,ite_eq_left (show (0:ℕ)=0/\(0:ℕ)=0 from ⟨rfl,rfl⟩)]
 exact le_trans bound (le_trans (le_max_right _ _) (le_max_right _ _))
set_option maxHeartbeats 1200000 in
private theorem K9 {kind:ZR} {s:lI} {O7:ℤ}
    (pr:AIk kind s) (UZ:uct.DQE kind s O7)
    (B3E:K4 kind s O7)
    (ki:2<=s.tE) (zr:2*s.Xq+s.RE=0)
    (zw:s.Np-s.W4=0) (zg:s.Np=0)
    (zi:kind.lowAllowance=0) (zv:kind.threeCredit=0):
    max 4 (20*s.tE-43)<=O7:=by
 have st:0<=kind.isNode/\ kind.isNode<=1:=by cases kind<;>decide
 have zz:0<=s.leading/\ 0<=s.middle/\ s.leading+s.middle<=1/\ s.AVK=0/\
     s.ABa=0/\ s.RE=0/\ s.Xq=0:=by
  have L8:=pr.BL8
  have LI:=pr.Avg
  have LP:=pr.uiX
  have L7:=pr.A1b
  have K8:=pr.A1c
  have K7:=pr.A7M
  have LC:=pr.A0I
  have L9:=pr.Zd
  have It8:=pr.AmH
  clear * - zr zi L8 LI LP L7 K8 K7 LC L9 It8
  rcases K8 with hu|hu<;>rcases K7 with hy|hy<;>
   refine ⟨?_,?_,?_,?_,?_,?_,?_⟩<;>omega
 have wq:s.AI5=2*s.leading:=by
  have h1:=pr.tX
  have h2:=pr.CCq
  have h3:=pr.Cwn
  have h4:=pr.Cfw
  have h5:=pr.BJv
  have h6:=pr.BmB
  have h7:=pr.DO5
  clear * - h1 h2 h3 h4 h5 h6 h7 zg zw zz ki
  omega
 have lm:uct.Limits s kind.isNode (1+2*kind.isNode):=by
  unfold uct.Limits
  dsimp only
  clear * - wq st zz zg zw
  omega
 have b := (UZ _ lm (by clear * - st zi zv; omega)).1
 have AA0:20*s.tE-43<=O7:=by
  clear * - b st zi zv zz zw
  split_ifs at b<;>omega
 apply max_le _ AA0
 by_cases ok:kind.isNode=1/\ s.leading=1/\ s.tE=2
 .obtain ⟨hn,ha,hk⟩:=ok
  apply B3E hn zi zv (by omega) ha hk zw (by omega)
  rwa [show 1+2*kind.isNode=3 by omega] at lm
 clear * - b st zz zi ki zw ok
 split_ifs at b<;>omega
namespace ueU
def EXz (a:ueU) (p:ℤ) (j l:ℕ):Prop:=
 0<=a.d/\ 0<=p/\ 4*p<=a.r+a.w/\
 ∀ {i b v k r e w g u z y n D:ℤ},
  Frame j l i b v k r e w g u z y n D ->
  (g=0 ->(i=1 \/v=1) ->e=0) ->
  (g=0 ->r=1 ->w=1 ->k<=1) ->
  ∀ O7:ℤ,0<=O7 ->8*k-4*w-34-31*i<=O7 ->
  (2<=k ->r=0 ->w=0 ->g=0 ->i=0 ->v=0 ->max 4 (20*k-43)<=O7) ->
  0<=a.value k r e w g i v ((2:ℤ)^l*D)+p*O7
end ueU
theorem O5Y {kind:ZR} {s:lI} {j l:ℕ} (q:ueU) (p:ℤ) (rate:q.EXz p j l) (hl:1<=l) {db dp dt b u n D:ℤ}
  (pr:AIk kind s) (mv:ukf db dp dt kind s)
  {O7:ℤ} (pos:0<=O7)
  (floor:8*(s.tE-2*db-dp)-4*(s.Np-s.W4+db)-34-31*kind.lowAllowance<=O7)
  (AFp:db=0 ->dp=0 ->uct.DQE kind s O7/\ K4 kind s O7)
  (EGi:db=0 ->0<dp ->
    40*(s.tE-dp)-20*(s.Np-s.W4)+
      5*s.leading+5*s.RE-4*dp-28-7*kind.lowAllowance<=O7)
  (fj:l+3<=j) (ft:Frame j l kind.lowAllowance b kind.threeCredit s.tE
    (2*s.Xq+s.RE) s.RE (s.Np-s.W4)
    s.Np s.leading s.kU u n D)
  (node:s.Np=0 ->(kind.lowAllowance=1 \/kind.threeCredit=1) ->s.RE=0)
  (WW:s.Np=0 ->2*s.Xq+s.RE=1 ->
    s.Np-s.W4=1 ->s.tE<=1)
  (Wu:0<s.Np ->s.ABa<s.Np ->
    0<s.leading+2*s.Np-(s.Np-s.W4)-
      (2*s.Xq+s.RE) ->
    u=0/\ n-n%2<=D/\ min (s.leading+2*s.Np-(s.Np-s.W4)-
      (2*s.Xq+s.RE)) s.BQj<=(2:ℤ)^l*n):
  q.vZ db dp<=q.value s.tE (2*s.Xq+s.RE)
  s.RE (s.Np-s.W4) s.Np kind.lowAllowance
  kind.threeCredit ((2:ℤ)^l*D)+p*(O7+2*dp):=by
 have ord:=ft.ord
 obtain ⟨hd,hp0,hp,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .simpa only[ueU.vZ,mul_zero,add_zero] using cost ft node WW O7 pos (by simpa using floor) (K9 pr (AFp rfl rfl).1 (AFp rfl rfl).2)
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
  unfold ueU.vZ ueU.value
  rw[raw.low,raw.three]
  have no:=raw.noG
  rw[if_neg (by omega:¬ 0<s.Np)]
  have H9D:0<=O7+2*s.leading:=by have:=pr.BL8;omega
  linear_combination mul_nonneg hp0 H9D+plus-q.k*k-q.r*r-q.w*w-q.e*e-q.g*no
 have ss:=raw.normalize pr
 have WU:0<s.Np ->s.kU=0:=by
  intro h
  exact pr.A3N.resolve_left (by omega)
 have so:=raw.so pr 0 (by cases kind<;>decide) (by simp)
 have cc:0<=kind.lowAllowance:=by cases kind<;>decide
 have fs:=EgW (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) ft.gd ft.zd
   pr.Awx pr.BFv WU pr.AmB
   (OB ord) ft.lo
 obtain ⟨fr,ns,sh⟩:=fs (by
   intro gp cg lf
   have hn:=Wu gp cg (OB lf)
   unfold lI.BQj at hn
   clear * - hn
   omega)
 have adj:0<=dt-dt%2:=by have:=raw.pos;omega
 have K2:=raw.pos
 have AB3 (hk:2<=s.tE-2*dt)
    (_hr:2*s.Xq+s.RE-3*dt+dt%2=0)
    (hw:s.Np-s.W4-dt+dt%2=0)
    (_hg:s.Np=0) (hi:kind.lowAllowance=0) (_hv:(0:ℤ)=0):
    max 4 (20*(s.tE-2*dt)-43)<=O7+2*(2*dt)+4*(dt-dt%2):=by
  have pc:=EGi rfl (OB K2)
  have ADK:=raw.a
  have source:=pr.A7M
  apply max_le <;> clear * - pc ADK source hk hw hi K2 <;> omega
 have h:=cost fr ns sh (O7+2*(2*dt)+4*(dt-dt%2))
   (by omega) (OC floor K2) AB3
 have extra:=mul_nonneg (sub_nonneg.mpr hp) adj
 rw[raw.three]
 unfold ueU.value at h ⊢
 unfold ueU.vZ
 linear_combination h+extra
set_option maxHeartbeats 500000 in
private theorem K5 (data:A.AFC B r) (input:AaX A r)
    (MG Qw:K[X]) (x:L) {kind:ZR} {m:ℤ}
    (site:BYj D x kind)
    (pr:AIk kind (data.pointNumbers x m))
    (hc:ord x (ext (KT MG))=0) (hp:0<ord x (ext (KT Qw))):
    let n:=data.pointNumbers x m
    let dp:=ord x (ext (KT Qw))
    40*(n.tE-dp)-20*(n.Np-n.W4)+
      5*n.leading+5*n.RE-4*dp-28-7*kind.lowAllowance<=(uhB D MG Qw x:ℤ):=by
 let n:=data.pointNumbers x m
 let Rn:=(D.APd.map (algebraMap K L)).rootMultiplicity x
 let dp:=(Qw.map (algebraMap K L)).rootMultiplicity x
 rw[ucj] at hc hp
 have Ih8:(MG.map (algebraMap K L)).rootMultiplicity x=0:=by exact_mod_cast hc
 have GW0:0<dp:=by exact_mod_cast hp
 have mult:(Rn:ℤ)=11*kind.isNode+8*n.tE-
      4*(n.Np-n.W4)+n.leading+n.RE:=by
  have ro:=data.resultant_order input.p2 input.q2 input.r2 x
  have node:=site.site_values.1
  have shift:n.Akp=n.oA+n.W4-n.Np:=pr.BTx
  have det:n.oA=2*n.tE:=pr.det_eq
  rw[node,ucj] at ro
  change (Rn:ℤ)=11*kind.isNode+n.leading+n.RE+4*n.Akp at ro
  rw[shift,det] at ro
  linarith only[ro]
 have Pjo:0<=kind.lowAllowance:=by cases kind<;>decide
 have Iim:0<=kind.isNode:=by cases kind<;>decide
 have KX:(u02 Rn 0 dp kind.lowAllowance.toNat:ℤ)<=(uhB D MG Qw x:ℤ):=by
  apply Int.ofNat_le.mpr
  unfold uhB
  rw[Ih8,site.site_values.2.1]
  have nonzero:(Qw.map (algebraMap K L)).rootMultiplicity x≠0:=GW0.ne'
  rw[if_neg (fun h=>nonzero h.2.1)]
  exact le_trans (le_max_left _ _) (le_max_right _ _)
 have Icx:5*(Rn:ℤ)-44*(dp:ℤ)-28-7*kind.lowAllowance<=
     (u02 Rn 0 dp kind.lowAllowance.toNat:ℤ):=by
  unfold u02
  rw[if_neg GW0.ne']
  have Kw:=min_le_right (14*dp) 28
  omega
 dsimp only
 rw[ucj]
 linarith only[mult,KX,Icx,Iim]
set_option maxHeartbeats 600000 in
theorem FLx (data:A.AFC B r) (input:AaX A r)
    (MG Qw tP:K[X]) (hs:um0 data MG Qw tP)
    (j l:ℕ) (rate:ueU) (X7:ℤ) (RA:rate.EXz X7 j l) (hl:1<=l) (hj:l+3<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
    (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
    (f:EL) (df:Ou f≠0) (hf:rho data=f^((2:ℕ)^l)) (x:L):
    let g:=ord x (ext (KT (A.WT B)))
    let y:=ord x (ext (A.AHp B))
    rate.vZ (ord x (ext (KT MG))) (ord x (ext (KT Qw)))<=
    rate.value (ord x (ext A.AY2)) (2*ord x (ext (A.AZE B))+y) y
      (g-ord x (ext R)) g (oM D x) (udQ D x)
      ((2:ℤ)^l*ord x (Ou f/f))+X7*((uhB D MG Qw x:ℤ)+2*ord x (ext (KT Qw))):=by
 obtain ⟨kind,site⟩:=ujT D input.Kw x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.Kw input.ADn x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=CWZ data input j l (OB hj) (.inl hj) J e Jn en lB Zm f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=Dti data input x
 have floor:=data.u7y input.p2 input.q2 input.r2 MG Qw x site pr
 have val:=O5Y (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (Ou f/f)) rate X7 RA hl pr (hs x m kind site pr) (Int.natCast_nonneg _) floor
  (by
   intro hc ht
   rw[ucj] at hc ht
   constructor
   .exact uct.Fo8 data input.bn input.qn input.p2 input.q2 input.r2 MG Qw site pr
     (by exact_mod_cast hc) (by exact_mod_cast ht)
   .exact Kj data input MG Qw site pr (by exact_mod_cast hc) (by exact_mod_cast ht))
  (K5 data input MG Qw x site pr) hj
  ft node sh (K3 data x df hf pr)
 dsimp only[Ym.AFC.pointNumbers] at val
 exact val
set_option maxHeartbeats 1800000 in
private theorem LL {kind:ZR} {s:lI} {O7:ℤ}
    (pr:AIk kind s) (UZ:uct.DQE kind s O7)
    (hk:6<=s.tE) (hr:2*s.Xq+s.RE=0)
    (hw:s.Np-s.W4=1) (hg:s.Np=0)
    (hi:kind.lowAllowance=1):
    20*s.tE-54<=O7:=by
 have hn:kind.isNode=1/\ kind.threeCredit=0:=by
  cases kind<;>first | decide | contradiction
 have hu:s.AVK=0/\ s.RE=0:=by
  have h1:=pr.uiX
  have h2:=pr.Zd
  have h3:=pr.AmH
  have h4:=pr.A1b
  have h5:=pr.A7M
  clear * - h1 h2 h3 h4 h5 hi hr
  omega
 have ha:0<=s.leading/\ -1<=s.middle/\ s.leading+s.middle<=1/\ 0<=s.AI5:=by
  have h1:=pr.tX
  have h2:=pr.BmB
  have h3:=pr.BL8
  have h4:=pr.Avg
  have h5:=pr.A0I
  have h6:=pr.A1c
  clear * - h1 h2 h3 h4 h5 h6 hu hi
  omega
 have lm:uct.Limits s kind.isNode 1:=by
  unfold uct.Limits
  dsimp only
  clear * - ha hu hn hg hw hr
  omega
 have KX:=(UZ 1 lm (OC hi hn)).1
 clear * - KX ha hu hi hn hw
 split_ifs at KX<;>omega
namespace ueU
def Idp (a:ueU) (p:ℤ) (j l:ℕ):Prop:=
 0<=a.d/\ 0<=p/\ 4*p<=a.r+a.w/\
 ∀ {i b v k r e w g u z y n D:ℤ},
  Frame j l i b v k r e w g u z y n D ->
  (g=0 ->(i=1 \/v=1) ->e=0) ->
  (g=0 ->r=1 ->w=1 ->k<=1) ->
  ∀ O7:ℤ,0<=O7 ->8*k-4*w-34-31*i<=O7 ->
  (2<=k ->r=0 ->w=0 ->g=0 ->i=0 ->v=0 ->max 4 (20*k-43)<=O7) ->
  (6<=k ->r=0 ->w=1 ->g=0 ->i=1 ->20*k-54<=O7) ->
  0<=a.value k r e w g i v ((2:ℤ)^l*D)+p*O7
end ueU
theorem OjH {kind:ZR} {s:lI} {j l:ℕ} (q:ueU) (p:ℤ) (rate:q.Idp p j l) (hl:1<=l) {db dp dt b u n D:ℤ}
  (pr:AIk kind s) (mv:ukf db dp dt kind s)
  {O7:ℤ} (pos:0<=O7)
  (floor:8*(s.tE-2*db-dp)-4*(s.Np-s.W4+db)-34-31*kind.lowAllowance<=O7)
  (AFp:db=0 ->dp=0 ->uct.DQE kind s O7/\ K4 kind s O7)
  (EGi:db=0 ->0<dp ->
    40*(s.tE-dp)-20*(s.Np-s.W4)+
      5*s.leading+5*s.RE-4*dp-28-7*kind.lowAllowance<=O7)
  (fj:l+3<=j) (ft:Frame j l kind.lowAllowance b kind.threeCredit s.tE
    (2*s.Xq+s.RE) s.RE (s.Np-s.W4)
    s.Np s.leading s.kU u n D)
  (node:s.Np=0 ->(kind.lowAllowance=1 \/kind.threeCredit=1) ->s.RE=0)
  (WW:s.Np=0 ->2*s.Xq+s.RE=1 ->
    s.Np-s.W4=1 ->s.tE<=1)
  (Wu:0<s.Np ->s.ABa<s.Np ->
    0<s.leading+2*s.Np-(s.Np-s.W4)-
      (2*s.Xq+s.RE) ->
    u=0/\ n-n%2<=D/\ min (s.leading+2*s.Np-(s.Np-s.W4)-
      (2*s.Xq+s.RE)) s.BQj<=(2:ℤ)^l*n):
  q.vZ db dp<=q.value s.tE (2*s.Xq+s.RE)
  s.RE (s.Np-s.W4) s.Np kind.lowAllowance
  kind.threeCredit ((2:ℤ)^l*D)+p*(O7+2*dp):=by
 have ord:=ft.ord
 obtain ⟨hd,hp0,hp,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .simpa only[ueU.vZ,mul_zero,add_zero] using cost ft node WW O7 pos (by simpa using floor) (K9 pr (AFp rfl rfl).1 (AFp rfl rfl).2) (LL pr (AFp rfl rfl).1)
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
  unfold ueU.vZ ueU.value
  rw[raw.low,raw.three]
  have no:=raw.noG
  rw[if_neg (by omega:¬ 0<s.Np)]
  have H9D:0<=O7+2*s.leading:=by have:=pr.BL8;omega
  linear_combination mul_nonneg hp0 H9D+plus-q.k*k-q.r*r-q.w*w-q.e*e-q.g*no
 have ss:=raw.normalize pr
 have WU:0<s.Np ->s.kU=0:=by
  intro h
  exact pr.A3N.resolve_left (by omega)
 have so:=raw.so pr 0 (by cases kind<;>decide) (by simp)
 have cc:0<=kind.lowAllowance:=by cases kind<;>decide
 have fs:=EgW (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) ft.gd ft.zd
   pr.Awx pr.BFv WU pr.AmB
   (OB ord) ft.lo
 obtain ⟨fr,ns,sh⟩:=fs (by
   intro gp cg lf
   have hn:=Wu gp cg (OB lf)
   unfold lI.BQj at hn
   clear * - hn
   omega)
 have adj:0<=dt-dt%2:=by have:=raw.pos;omega
 have K2:=raw.pos
 have AB3 (hk:2<=s.tE-2*dt)
    (_hr:2*s.Xq+s.RE-3*dt+dt%2=0)
    (hw:s.Np-s.W4-dt+dt%2=0)
    (_hg:s.Np=0) (hi:kind.lowAllowance=0) (_hv:(0:ℤ)=0):
    max 4 (20*(s.tE-2*dt)-43)<=O7+2*(2*dt)+4*(dt-dt%2):=by
  have pc:=EGi rfl (OB K2)
  have ADK:=raw.a
  have source:=pr.A7M
  apply max_le <;> clear * - pc ADK source hk hw hi K2 <;> omega
 have AqA (hk:6<=s.tE-2*dt)
    (_hr:2*s.Xq+s.RE-3*dt+dt%2=0)
    (hw:s.Np-s.W4-dt+dt%2=1)
    (_hg:s.Np=0) (hi:kind.lowAllowance=1):
    20*(s.tE-2*dt)-54<=O7+2*(2*dt)+4*(dt-dt%2):=by
  have pc:=EGi rfl (OB K2)
  have ADK:=raw.a
  have source:=pr.A7M
  clear * - pc ADK source hk hw hi K2
  omega
 have h:=cost fr ns sh (O7+2*(2*dt)+4*(dt-dt%2))
   (by omega) (OC floor K2) AB3 AqA
 have extra:=mul_nonneg (sub_nonneg.mpr hp) adj
 rw[raw.three]
 unfold ueU.value at h ⊢
 unfold ueU.vZ
 linear_combination h+extra
set_option maxHeartbeats 600000 in
theorem Os9 (data:A.AFC B r) (input:AaX A r)
    (MG Qw tP:K[X]) (hs:um0 data MG Qw tP)
    (j l:ℕ) (rate:ueU) (X7:ℤ) (RA:rate.Idp X7 j l) (hl:1<=l) (hj:l+3<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
    (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
    (f:EL) (df:Ou f≠0) (hf:rho data=f^((2:ℕ)^l)) (x:L):
    let g:=ord x (ext (KT (A.WT B)))
    let y:=ord x (ext (A.AHp B))
    rate.vZ (ord x (ext (KT MG))) (ord x (ext (KT Qw)))<=
    rate.value (ord x (ext A.AY2)) (2*ord x (ext (A.AZE B))+y) y
      (g-ord x (ext R)) g (oM D x) (udQ D x)
      ((2:ℤ)^l*ord x (Ou f/f))+X7*((uhB D MG Qw x:ℤ)+2*ord x (ext (KT Qw))):=by
 obtain ⟨kind,site⟩:=ujT D input.Kw x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.Kw input.ADn x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=CWZ data input j l (OB hj) (.inl hj) J e Jn en lB Zm f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=Dti data input x
 have floor:=data.u7y input.p2 input.q2 input.r2 MG Qw x site pr
 have val:=OjH (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (Ou f/f)) rate X7 RA hl pr (hs x m kind site pr) (Int.natCast_nonneg _) floor
  (by
   intro hc ht
   rw[ucj] at hc ht
   constructor
   .exact uct.Fo8 data input.bn input.qn input.p2 input.q2 input.r2 MG Qw site pr
     (by exact_mod_cast hc) (by exact_mod_cast ht)
   .exact Kj data input MG Qw site pr (by exact_mod_cast hc) (by exact_mod_cast ht))
  (K5 data input MG Qw x site pr) hj
  ft node sh (K3 data x df hf pr)
 dsimp only[Ym.AFC.pointNumbers] at val
 exact val
set_option maxHeartbeats 600000 in
theorem urc (data:A.AFC B r) (input:AaX A r)
    (MG Qw tP:K[X]) (hs:um0 data MG Qw tP)
    (j l:ℕ) (rate:ueU) (X7:ℤ) (RA:rate.Afq X7 j l) (hl:1<=l) (hj:l+3<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
    (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
    (f:EL) (df:Ou f≠0) (hf:rho data=f^((2:ℕ)^l)) (x:L):
    let g:=ord x (ext (KT (A.WT B)))
    let y:=ord x (ext (A.AHp B))
    rate.vZ (ord x (ext (KT MG))) (ord x (ext (KT Qw)))<=
    rate.value (ord x (ext A.AY2)) (2*ord x (ext (A.AZE B))+y) y
      (g-ord x (ext R)) g (oM D x) (udQ D x)
      ((2:ℤ)^l*ord x (Ou f/f))+X7*(uhB D MG Qw x:ℤ):=by
 obtain ⟨kind,site⟩:=ujT D input.Kw x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.Kw input.ADn x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=CWZ data input j l (OB hj) (.inl hj) J e Jn en lB Zm f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=Dti data input x
 have floor:=data.u7y input.p2 input.q2 input.r2 MG Qw x site pr
 have val:=SlS (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (Ou f/f)) rate X7 RA hl pr (hs x m kind site pr) (Int.natCast_nonneg _) floor hj
  ft node sh (K3 data x df hf pr)
 dsimp only[Ym.AFC.pointNumbers] at val
 exact val
set_option maxHeartbeats 300000 in
theorem SBQ (data:A.AFC B r) (input:AaX A r)
    (MG Qw tP:K[X]) (hs:um0 data MG Qw tP)
    (j l:ℕ) (rate:VY) (X7:ℤ) (RA:rate.Afq X7 ((2:ℤ)^l)) (hl:2<=l) (hj:l+2=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
    (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
    (f:EL) (df:Ou f≠0) (hf:rho data=f^((2:ℕ)^l)) (x:L) {c ex:ℤ}
    (AB3:DmS ((2:ℤ)^l) (ord x (ext (KT (A.WT B))))
     (ord x (ext (KT B.den))) (ord x f) (ord x (f+1)) (ord x (Ou f/f)) c ex):
    let g:=ord x (ext (KT (A.WT B)))
    let y:=ord x (ext (A.AHp B))
    rate.vZ (ord x (ext (KT MG))) (ord x (ext (KT Qw)))<=
    rate.value (oM D x) (udQ D x)
      (ord x (ext A.AY2)) (2*ord x (ext (A.AZE B))+y) y
      g c ex
      ((2:ℤ)^l*ord x (Ou f/f))+X7*(uhB D MG Qw x:ℤ):=by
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
 have val:=SBU (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (Ou f/f)) rate X7 RA hl pr (hs x m kind site pr) (Int.natCast_nonneg _) floor hj
  ft AB3 node sh (K3 data x df hf pr)
 dsimp only[Ym.AFC.pointNumbers] at val
 exact val
set_option maxHeartbeats 2200000 in
theorem Icg {kind:ZR} {s:lI} {O7:ℤ}
 (pr:AIk kind s) (UZ:uct.DQE kind s O7)
 (zg:s.Np=0)
 (rn:0<=2*s.Xq+s.RE)
 (wi:s.Np-s.W4<=2*s.Xq+s.RE+kind.lowAllowance):
 20*s.tE+10*(s.Np-s.W4)-30*(2*s.Xq+s.RE)-60-46*kind.lowAllowance<=O7:=by
 have site:0<=kind.isNode/\ kind.isNode<=1/\ 0<=kind.lowAllowance/\ kind.lowAllowance<=1/\
     3*kind.isNode+kind.threeCredit-2*kind.lowAllowance<=4:=by cases kind<;>decide
 have mid:0<=s.leading/\ -kind.lowAllowance<=s.middle/\
    s.leading+s.middle<=2*(2*s.Xq+s.RE)+1/\ 0<=s.RE/\ s.RE<=1:=by
  have f:=pr.A0I
  have h:=pr.A1c
  have a:=pr.BL8
  have m:=pr.Avg
  have e:=pr.A7M
  have eq:=pr.Zd
  have dx:=pr.AmH
  have xx:=pr.A1b
  clear * - f h a m e eq dx xx
  omega
 let O:=2*(2*s.Xq+s.RE)+4-2*(s.Np-s.W4)+2*kind.lowAllowance
 have lm:uct.Limits s kind.isNode O:=by
  unfold uct.Limits
  dsimp only[O]
  have ow:=pr.tX
  have ux:=pr.uiX
  have nn:=pr.BmB
  clear * - site mid wi rn zg ow ux nn
  refine ⟨?_,.inr ?_,?_,?_,?_⟩<;>omega
 have c:3*kind.isNode+kind.threeCredit-2*kind.lowAllowance<=max 1 O:=by dsimp only[O];clear * - site wi;omega
 have hh:=(UZ O lm c).1
 dsimp only[O] at hh
 clear * - hh site mid
 split_ifs at hh<;>omega
set_option maxHeartbeats 2000000 in
theorem OVR {kind:ZR} {s:lI} {j l:ℕ} (q:VY) (p wt:ℤ) (rate:q.GoodP9 p wt ((2:ℤ)^l)) (hl:2<=l) {db dp dt b u n D:ℤ}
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
  s.RE s.Np c x ((2:ℤ)^l*D)+p*NB:=by
 have GYq:0<s.Np ->kind.lowAllowance<=s.RE:=by
  intro gp
  have low:kind.lowAllowance=0 \/(kind.isNode=1/\ kind.lowAllowance=1):=by cases kind<;>decide
  rcases low with h|⟨hn,hi⟩
  .have:=pr.A7M;omega
  rw[pr.BO2 hn,if_pos gp,hi]
 have ord:=ft.ord
 obtain ⟨hp,hpn,hd,hx,hc,cost⟩:=rate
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
  linear_combination mul_nonneg hpn pos+plus+AFp+extra-q.k*k-q.r*r-q.e*e-q.g*no
 have ss:=raw.normalize pr
 have WU:0<s.Np  ->s.kU=0:=by
  intro h
  exact pr.A3N.resolve_left (by omega)
 have so:=raw.so pr 0 (by cases kind<;>decide) (by simp)
 have cc:0<=kind.lowAllowance:=by cases kind<;>decide
 have fs:=EgW (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) ft.gd ft.zd
   pr.Awx pr.BFv WU pr.AmB
   (OB ord) ft.lo
 obtain ⟨fr,ns,sh⟩:=fs (by
   intro gp cg lf
   have hn:=Wu gp cg (OB lf)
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
    (OC adj floor) (by
     intro gz
     have wi:=fr.cases
     have rn:=fr.st.rn
     have dp:=raw.pos
     have pc:=EGi rfl (OB dp)
     have ADK:=raw.a
     have se:=pr.A7M
     rcases wi with lowcase|highcase
     .have HDg:=lowcase.2.1
      clear * - HDg cc dp pos pc ADK se rn
      omega
     .have gp:=highcase.1;clear * - gp gz;omega)
 have extra:=mul_nonneg (sub_nonneg.mpr hp) adj
 rw[raw.three]
 unfold VY.value at h ⊢
 unfold VY.vZ
 linear_combination h+extra
set_option maxHeartbeats 750000 in
theorem LIV (data:A.AFC B r) (input:AaX A r)
    (MG Qw tP:K[X]) (hs:um0 data MG Qw tP)
    (j l:ℕ) (rate:VY) (X7 wt:ℤ) (RA:rate.GoodP9 X7 wt ((2:ℤ)^l)) (hl:2<=l) (hj:l+2=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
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
      ((2:ℤ)^l*ord x (Ou f/f))+X7*(uhB D MG Qw x:ℤ):=by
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
 have val:=OVR (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (Ou f/f)) rate X7 wt RA hl pr (hs x m kind site pr) (Int.natCast_nonneg _) floor
  (by
   intro hc ht
   rw[ucj] at hc ht
   exact uct.Fo8 data input.bn input.qn input.p2 input.q2 input.r2 MG Qw site pr
     (by exact_mod_cast hc) (by exact_mod_cast ht))
  (K5 data input MG Qw x site pr) hj
  ft AB3 node sh (K3 data x df hf pr)
 dsimp only[Ym.AFC.pointNumbers] at val
 exact val
set_option maxHeartbeats 600000 in
theorem SBP (data:A.AFC B r) (input:AaX A r)
    (MG Qw tP:K[X]) (hs:um0 data MG Qw tP)
    (j l:ℕ) (rate:VY) (RA:rate.AJK ((2:ℤ)^l)) (hl:2<=l) (hj:l+2=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
    (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
    (f:EL) (df:Ou f≠0) (hf:rho data=f^((2:ℕ)^l)) (x:L) {c ex:ℤ}
    (AB3:DmS ((2:ℤ)^l) (ord x (ext (KT (A.WT B))))
     (ord x (ext (KT B.den))) (ord x f) (ord x (f+1)) (ord x (Ou f/f)) c ex):
    let g:=ord x (ext (KT (A.WT B)))
    let y:=ord x (ext (A.AHp B))
    rate.vZ (ord x (ext (KT MG))) (ord x (ext (KT Qw)))<=
    rate.value (oM D x) (udQ D x)
      (ord x (ext A.AY2)) (2*ord x (ext (A.AZE B))+y) y
      g c ex
      ((2:ℤ)^l*ord x (Ou f/f)):=by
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
 have val:=SBT (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (Ou f/f)) rate RA hl pr (hs x m kind site pr) hj
  ft AB3 node sh (K3 data x df hf pr)
 dsimp only[Ym.AFC.pointNumbers] at val
 exact val
end
end ProximityPrize.SubmissionBinaryLower.T60
