import ProximityPrize.SubmissionBinaryLower.TMoveAt69
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
set_option Elab.async false
set_option linter.all false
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
private theorem K4 {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
  (x:F) {B:FractionRing F[X]} (Bn:B≠0) (dB:Ou B≠0)
  (ne:B+1≠0) (unit:ord x B=0):
  ord x (B+1)-ord x (B+1) % 2<=ord x (Ou B/B):=by
 have d:Ou (B+1)=Ou B:=by
  rw[ufR,<-map_one (algebraMap F[X] (FractionRing F[X])),
   ufU,derivative_one,map_zero,add_zero]
 rw[AOi x dB Bn,unit,sub_zero,<-d]
 have lo:=ugV x ne (d.symm ▸ dB)
 omega
private theorem K5 (data:A.AFC B r) (x:L) {f:EL}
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
set_option maxHeartbeats 180000 in
theorem LSr (data:A.AFC B r) (x:L)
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
 obtain ⟨un,plus,pm⟩:=K5 data x df (l:=l) hf pr hz lf hS
 refine ⟨un,K4 x fn df plus un,?_⟩
 simpa only [Nat.cast_pow,Nat.cast_ofNat] using pm
open ugh
set_option maxHeartbeats 500000 in
theorem LEX (data:A.AFC B r) (input:AaX A r)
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
namespace ueU
def GSp (a:ueU) (p:ℤ) (j l:ℕ):Prop:=
 0<=a.d/\ 0<=p/\ 8*p<=a.r+a.w/\
 ∀ {i b v k r e w g u z y n D:ℤ},
  Frame j l i b v k r e w g u z y n D ->
  (g=0 ->(i=1 \/v=1) ->e=0) ->
  (g=0 ->r=1 ->w=1 ->k<=1) ->
  ∀ O7:ℤ,0<=O7 ->8*k-4*w-34-31*i<=O7 ->
  (g=0 ->20*k+10*w-30*r-60-46*i<=O7) ->
  0<=a.value k r e w g i v ((2:ℤ)^l*D)+p*O7
end ueU
theorem OXX {kind:ZR} {s:lI} {j l:ℕ} (q:ueU) (p:ℤ) (rate:q.GSp p j l) (hl:1<=l) {db dp dt b u n D:ℤ}
  (pr:AIk kind s) (mv:ukf db dp dt kind s)
  {O7:ℤ} (pos:0<=O7)
  (floor:8*(s.tE-2*db-dp)-4*(s.Np-s.W4+db)-34-31*kind.lowAllowance<=O7)
  (AFp:db=0 ->dp=0 ->uct.DQE kind s O7)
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
  kind.threeCredit ((2:ℤ)^l*D)+p*O7:=by
 have ord:=ft.ord
 obtain ⟨hd,hp0,hp,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .simpa only[ueU.vZ,mul_zero,add_zero] using cost ft node WW O7 pos (by simpa using floor) (fun gz=>Icg pr (AFp rfl rfl) gz ft.st.rn (by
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
  unfold ueU.vZ ueU.value
  rw[raw.low,raw.three]
  have no:=raw.noG
  rw[if_neg (by omega:¬ 0<s.Np)]
  have H9D:0<=O7+2*s.leading:=by have:=pr.BL8;omega
  linear_combination mul_nonneg hp0 pos+plus-q.k*k-q.r*r-q.w*w-q.e*e-q.g*no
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
 have h:=cost fr ns sh (O7+8*(dt-dt%2)) (by omega)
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
 unfold ueU.value at h ⊢
 unfold ueU.vZ
 linear_combination h+extra
set_option maxHeartbeats 600000 in
theorem IdQ (data:A.AFC B r) (input:AaX A r)
    (MG Qw tP:K[X]) (hs:um0 data MG Qw tP)
    (j l:ℕ) (rate:ueU) (X7:ℤ) (RA:rate.GSp X7 j l) (hl:1<=l) (hj:l+3<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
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
 have val:=OXX (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (Ou f/f)) rate X7 RA hl pr (hs x m kind site pr) (Int.natCast_nonneg _) floor
  (by
   intro hc ht
   rw[ucj] at hc ht
   exact uct.Fo8 data input.bn input.qn input.p2 input.q2 input.r2 MG Qw site pr
     (by exact_mod_cast hc) (by exact_mod_cast ht))
  (LEX data input MG Qw x site pr) hj ft node sh (LSr data x df hf pr)
 dsimp only[Ym.AFC.pointNumbers] at val
 exact val

private theorem K2 {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
 (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j):
 let h:ℤ:=2^l
 let d:=h*D
 let t:=k-r+w
 0<h/\ -h<=d/\ 8*h∣g/\ h∣d/\ h∣t/\
 (t<= -h \/h<=t \/t=0)/\ (d<0 ->(t<= -3*h \/3*h<=t \/t=h \/t= -h)/\ 2*h∣t-h):=by
 let h:ℤ:=2^l
 have hp:0<h:=by unfold h;positivity
 have hd:8*h∣(2:ℤ)^j:=by
   change (2:ℤ)^3*2^l∣_
   rw [mul_comm,<-pow_add];exact pow_dvd_pow _ lj
 have zz:h∣z:=(show h∣8*h from dvd_mul_left _ _).trans (hd.trans ft.zd)
 obtain ⟨AUl,hz⟩:=zz
 have hc:h*(u-AUl)=k-r+w:=by rw[mul_sub,<-hz];have ho:=ft.ord;change h*u=_ at ho;omega
 have lo: -h<=h*D:=by
  have ACX:D>= -1:=by have:=ft.lo;omega
  simpa only[mul_neg_one] using mul_le_mul_of_nonneg_left ACX hp.le
 refine ⟨hp,lo,hd.trans ft.gd,dvd_mul_right _ _,⟨u-AUl,hc.symm⟩,?_,?_⟩
 .rw [<-hc]
  rcases lt_trichotomy (u-AUl) 0 with h0|h0|h0
  .left;simpa only[mul_neg_one] using mul_le_mul_of_nonneg_left (show u-AUl<= -1 by omega) hp.le
  .right;right;rw[h0,mul_zero]
  .right;left;simpa only[mul_one] using mul_le_mul_of_nonneg_left (show 1<=u-AUl by omega) hp.le
 .intro neg
  have nd:D<0:=lt_of_not_ge (fun dn=>not_lt.mpr (mul_nonneg hp.le dn) neg)
  have Axs:u%2=1:=by have:=ft.lo;omega
  obtain ⟨AVr,hb⟩:=hd.trans ft.zd
  have ev:AUl=8*AVr:=by apply mul_left_cancel₀ hp.ne';rw [<-hz,hb,mul_assoc,mul_left_comm]
  rw [<-hc]
  constructor
  .rcases (show u-AUl<= -3 \/3<=u-AUl \/u-AUl=1 \/u-AUl= -1 by omega) with h0|h0|h0|h0
   .left;simpa only[mul_comm h (-3)] using mul_le_mul_of_nonneg_left h0 hp.le
   .right;left;simpa only[mul_comm h 3] using mul_le_mul_of_nonneg_left h0 hp.le
   .right;right;left;rw[h0,mul_one]
   .right;right;right;rw[h0,mul_neg_one]
  .have he:2∣u-AUl-1:=by omega
   rw[mul_comm 2]
   simpa only[mul_sub,mul_one] using mul_dvd_mul_left h he
def HXG:ueU:=⟨4,9,-7,1,-9,19,0,9,0⟩
theorem OoE {j l:ℕ} (lj:l+3<=j) (hl:l=3):HXG.GSp 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor zeroPay
 have hd:(8:ℤ)∣(2:ℤ)^l:=pow_dvd_pow (2:ℤ) (show 3≤l by omega)
 have lh:(8:ℤ)<=(2:ℤ)^l:=Int.le_of_dvd (by positivity) hd
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=K2 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=OC so₀ bn
 have YU:0<=(2:ℤ)^l*D∨k-r+w<= -3*(2:ℤ)^l∨3*(2:ℤ)^l<=k-r+w∨k-r+w=(2:ℤ)^l∨k-r+w= -(2:ℤ)^l:=by
  by_cases hh:0<=(2:ℤ)^l*D
  .exact Or.inl hh
  exact Or.inr (ng (lt_of_not_ge hh)).1
 have odd:0<=(2:ℤ)^l*D∨16∣(k-r+w-(2:ℤ)^l):=by
  by_cases hh:0<=(2:ℤ)^l*D
  .exact Or.inl hh
  exact Or.inr ((show (2:ℤ)*8∣2*2^l from mul_dvd_mul_left _ hd).trans (ng (lt_of_not_ge hh)).2)
 have gd:=(show (8:ℤ)*8∣8*(2:ℤ)^l from mul_dvd_mul_left _ hd).trans gg
 have td:=hd.trans tt
 have nd:=hd.trans dd
 have h8:4≤g→8*(2:ℤ)^l≤g:=fun h0=>Int.le_of_dvd (by omega) gg
 simp only[cond_true] at cs
 simp only[ueU.value,HXG,zero_mul,add_zero,one_mul]
 have eqh:(2:ℤ)^l=8:=by rw[hl];decide
 generalize (2:ℤ)^l*D=d at cs YU nd lo odd ⊢
 generalize (2:ℤ)^l=H at lo stp lh YU odd cs eqh h8 hd
 clear * - hl floor pos zeroPay node WW lo stp YU odd eqh lh h8 hd gd nd td cs an ii vn iv en eu er rn ki so
 subst H
 obtain ⟨Gq,hg⟩:=gd
 obtain ⟨Dq,hdq⟩:=nd
 obtain ⟨Tq,htq⟩:=td
 obtain ⟨Eq,heq⟩:=Int.dvd_of_emod_eq_zero er
 have iv0:i=0∧v=0∨i=1∧v=0∨i=0∧v=1:=by omega
 have el:e=0∨e=1:=by omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have K3:=node g0
  have sh:=WW g0
  have MO:=zeroPay g0
  clear h8 node WW zeroPay
  rcases iv0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases el with rfl|rfl<;>first | omega | lia (splits:=80)
 have G:=h8 ge
 clear h8 zeroPay node WW
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .rcases iv0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases el with rfl|rfl<;>first | omega | lia (splits:=80)
 .clear nv0 un np;rcases iv0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases el with rfl|rfl<;>first | omega | lia (splits:=80)
 .rcases iv0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases el with rfl|rfl<;>first | omega | lia (splits:=80)
def HXH:ueU:=⟨2,9,9,2,-9,0,0,9,0⟩
theorem OoF {j l:ℕ} (lj:l+3<=j) (hl:l=4):HXH.GSp 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor zeroPay
 have hd:(16:ℤ)∣(2:ℤ)^l:=pow_dvd_pow (2:ℤ) (show 4≤l by omega)
 have lh:(16:ℤ)<=(2:ℤ)^l:=Int.le_of_dvd (by positivity) hd
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=K2 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=OC so₀ bn
 have YU:0<=(2:ℤ)^l*D∨k-r+w<= -3*(2:ℤ)^l∨3*(2:ℤ)^l<=k-r+w∨k-r+w=(2:ℤ)^l∨k-r+w= -(2:ℤ)^l:=by
  by_cases hh:0<=(2:ℤ)^l*D
  .exact Or.inl hh
  exact Or.inr (ng (lt_of_not_ge hh)).1
 have odd:0<=(2:ℤ)^l*D∨32∣(k-r+w-(2:ℤ)^l):=by
  by_cases hh:0<=(2:ℤ)^l*D
  .exact Or.inl hh
  exact Or.inr ((show (2:ℤ)*16∣2*2^l from mul_dvd_mul_left _ hd).trans (ng (lt_of_not_ge hh)).2)
 have gd:=(show (8:ℤ)*16∣8*(2:ℤ)^l from mul_dvd_mul_left _ hd).trans gg
 have td:=hd.trans tt
 have nd:=hd.trans dd
 have h8:4≤g→8*(2:ℤ)^l≤g:=fun h0=>Int.le_of_dvd (by omega) gg
 simp only[cond_true] at cs
 simp only[ueU.value,HXH,zero_mul,add_zero,one_mul]
 have eqh:(2:ℤ)^l=16:=by rw[hl];decide
 generalize (2:ℤ)^l*D=d at cs YU nd lo odd ⊢
 generalize (2:ℤ)^l=H at lo stp lh YU odd cs eqh h8 hd
 clear * - hl floor pos zeroPay node WW lo stp YU odd eqh lh h8 hd gd nd td cs an ii vn iv en eu er rn ki so
 subst H
 obtain ⟨Gq,hg⟩:=gd
 obtain ⟨Dq,hdq⟩:=nd
 obtain ⟨Tq,htq⟩:=td
 obtain ⟨Eq,heq⟩:=Int.dvd_of_emod_eq_zero er
 have iv0:i=0∧v=0∨i=1∧v=0∨i=0∧v=1:=by omega
 have el:e=0∨e=1:=by omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have K3:=node g0
  have sh:=WW g0
  have MO:=zeroPay g0
  clear h8 node WW zeroPay
  rcases iv0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases el with rfl|rfl<;>first | omega | lia (splits:=80)
 have G:=h8 ge
 clear h8 zeroPay node WW
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .rcases iv0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases el with rfl|rfl<;>first | omega | lia (splits:=80)
 .clear nv0 un np;rcases iv0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases el with rfl|rfl<;>first | omega | lia (splits:=80)
 .rcases iv0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases el with rfl|rfl<;>first | omega | lia (splits:=80)
def HXI:ueU:=⟨3,13,0,3,-13,0,-2,13,0⟩
theorem OoG {j l:ℕ} (lj:l+3<=j) (hl:4<=l):HXI.GSp 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor zeroPay
 have hd:(16:ℤ)∣(2:ℤ)^l:=pow_dvd_pow (2:ℤ) (show 4≤l by omega)
 have lh:(16:ℤ)<=(2:ℤ)^l:=Int.le_of_dvd (by positivity) hd
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=K2 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=OC so₀ bn
 have YU:0<=(2:ℤ)^l*D∨k-r+w<= -3*(2:ℤ)^l∨3*(2:ℤ)^l<=k-r+w∨k-r+w=(2:ℤ)^l∨k-r+w= -(2:ℤ)^l:=by
  by_cases hh:0<=(2:ℤ)^l*D
  .exact Or.inl hh
  exact Or.inr (ng (lt_of_not_ge hh)).1
 have odd:0<=(2:ℤ)^l*D∨32∣(k-r+w-(2:ℤ)^l):=by
  by_cases hh:0<=(2:ℤ)^l*D
  .exact Or.inl hh
  exact Or.inr ((show (2:ℤ)*16∣2*2^l from mul_dvd_mul_left _ hd).trans (ng (lt_of_not_ge hh)).2)
 have gd:=(show (8:ℤ)*16∣8*(2:ℤ)^l from mul_dvd_mul_left _ hd).trans gg
 have td:=hd.trans tt
 have nd:=hd.trans dd
 have h8:4≤g→8*(2:ℤ)^l≤g:=fun h0=>Int.le_of_dvd (by omega) gg
 simp only[cond_true] at cs
 simp only[ueU.value,HXI,zero_mul,add_zero,one_mul]
 have eqh:=lh
 generalize (2:ℤ)^l*D=d at cs YU nd lo odd ⊢
 generalize (2:ℤ)^l=H at lo stp lh YU odd cs eqh h8 hd
 clear * - hl floor pos zeroPay node WW lo stp YU odd eqh lh h8 hd gd nd td cs an ii vn iv en eu er rn ki so
 obtain ⟨Gq,hg⟩:=gd
 obtain ⟨Dq,hdq⟩:=nd
 obtain ⟨Tq,htq⟩:=td
 obtain ⟨Eq,heq⟩:=Int.dvd_of_emod_eq_zero er
 have iv0:i=0∧v=0∨i=1∧v=0∨i=0∧v=1:=by omega
 have el:e=0∨e=1:=by omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have K3:=node g0
  have sh:=WW g0
  have MO:=zeroPay g0
  clear h8 node WW zeroPay
  rcases iv0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases el with rfl|rfl<;>first | omega | lia (splits:=80)
 have G:=h8 ge
 clear h8 zeroPay node WW
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .rcases iv0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases el with rfl|rfl<;>first | omega | lia (splits:=80)
 .clear nv0 un np;rcases iv0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases el with rfl|rfl<;>first | omega | lia (splits:=80)
 .rcases iv0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases el with rfl|rfl<;>first | omega | lia (splits:=80)
end
end ProximityPrize.SubmissionBinaryLower.T60
