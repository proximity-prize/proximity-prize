import ProximityPrize.SubmissionBinaryLower.TEdgePoint70
import ProximityPrize.SubmissionBinaryLower.TMoveAt69
import ProximityPrize.SubmissionBinaryLower.TSpill73
import ProximityPrize.SubmissionBinaryLower.EvenCuts47
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.T60
open Polynomial ubl ubY ucB ubQ ugh ube ucl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
/-- Native EdgeTail rate extending `EdgeRate70` with a linear `w = g - r_v` term (`q.w`).
    Matches `TEdgePoint70.uCAO`, `TMoveAt69.uCAJ`, and `ExpenseGoal69.EdgeLedger70` directly
    on all `H = 4 * h >= 64` (`j >= 6`, `l = j - 2 >= 4`) EdgeTail goals. -/
structure EdgeRate77 where
 k:ℤ
 r:ℤ
 e:ℤ
 g:ℤ
 i:ℤ
 v:ℤ
 d:ℤ
 m:ℤ
 c:ℤ
 x:ℤ
 w:ℤ
def EdgeRate77.value (q:EdgeRate77) (i v k r e g w c x D:ℤ):ℤ:=
 q.k*k+q.r*r+q.e*e+q.g*g+q.i*i+q.v*v +
 q.d*D+q.m*(if 0 < g then e else 0)+q.c*c+q.x*x+q.w*w
def EdgeRate77.due (q:EdgeRate77) (db dp:ℤ):ℤ:=
 (2*q.k+q.r-q.w)*db+(q.k+q.r)*dp
def EdgeRate77.Good77 (q:EdgeRate77) (p:ℤ) (h:ℤ):Prop:=
 4*p<=q.r+q.w/\0<=p/\0<=q.d/\0<=q.x/\0<=q.c/\
 ∀ {i v k r e w g a c x D:ℤ},
  uAQo i v k r e w g a c x D h->
  ∀ fund:ℤ,0 ≤ fund->8*k-4*w-34-31*i ≤ fund->
  0<=q.value i v k r e g w c x D+p*fund
/-- Exact point-level lift of `EdgeRate77.Good77` across all 3 `ukf` move branches
    (free, cut `raw.paid`, and pole `raw.normalize`), direct analogue of `TEdgePoint70.uCAO`. -/
theorem uCAO_77 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {j l:ℕ}
 (q:EdgeRate77) (p:ℤ) (rate:q.Good77 p ((2:ℤ) ^ l)) (hl:2<=l)
 {db dp dt b u n D:ℤ}
 (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
 {fund:ℤ} (pos:0<=fund)
 (floor:8*(s.determinantRoot-2*db-dp) -
  4*(s.secondNumerator-s.firstDirection+db)-34-31*kind.lowAllowance<=fund)
 (fj:l+2=j)
 (ft:Frame j l kind.lowAllowance b kind.threeCredit s.determinantRoot
  (2*s.terminalDenominator+s.finalSource) s.finalSource
  (s.secondNumerator-s.firstDirection) s.secondNumerator s.leading
  s.secondDenominator u n D)
 {c x:ℤ} (bonus:wq9 ((2:ℤ) ^ l) s.secondNumerator s.secondDenominator u n D c x)
 (node:s.secondNumerator=0->(kind.lowAllowance=1\/kind.threeCredit=1)->s.finalSource=0)
 (sharp:s.secondNumerator=0->2*s.terminalDenominator+s.finalSource=1->
  s.secondNumerator-s.firstDirection=1->s.determinantRoot<=1)
 (near:0 < s.secondNumerator->s.crossPolynomial < s.secondNumerator->
  0 < s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection) -
   (2*s.terminalDenominator+s.finalSource)->
  u=0/\n-n % 2<=D/\
  min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection) -
   (2*s.terminalDenominator+s.finalSource)) s.logSecond<=(2:ℤ) ^ l*n) :
 q.due db dp<=
  q.value kind.lowAllowance kind.threeCredit s.determinantRoot
   (2*s.terminalDenominator+s.finalSource) s.finalSource s.secondNumerator
   (s.secondNumerator-s.firstDirection) c x ((2:ℤ) ^ l*D)+p*fund:=by
 have ord:=ft.ord
 obtain ⟨hp,hpn,hd,hx,hc,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,_⟩ | ⟨rfl,_,raw⟩ | ⟨rfl,rfl,B,m,raw⟩
 ·simpa only [EdgeRate77.due,mul_zero,add_zero] using
   cost (VMK fj hl ft node sharp bonus) fund pos (by simpa using floor)
 ·obtain ⟨k,r,w,e⟩:=raw.paid pr
  have h2:(2:ℤ)*2 ^ l ∣ 2 ^ j:=by
   rw [mul_comm,<- pow_succ];exact pow_dvd_pow _ (by omega)
  obtain ⟨z,hz⟩:=h2.trans ft.zd
  have hu:u=2*z:=by
   apply mul_left_cancel₀ (show (2:ℤ) ^ l ≠ 0 by positivity)
   rw [ord,hz]
   linear_combination k-r+w
  have hd0:=ft.lo
  have hD:0<=D:=by omega
  have plus:=mul_nonneg hd (mul_nonneg (show (0:ℤ)<=2 ^ l by positivity) hD)
  unfold EdgeRate77.due EdgeRate77.value
  rw [raw.low,raw.three]
  have no:=raw.noG
  rw [if_neg (by omega : ¬ 0 < s.secondNumerator)]
  have credit:=mul_nonneg hc bonus.cn
  have extra:=mul_nonneg hx (ft.zn.trans bonus.cov)
  linear_combination mul_nonneg hpn pos+plus+credit+extra -
   q.k*k-q.r*r-q.e*e-q.g*no-q.w*w
 ·have ss:=raw.normalize pr
  have cop:0 < s.secondNumerator->s.secondDenominator=0:=by
   intro h
   exact pr.coprime_second.resolve_left (by omega)
  have so:=raw.so pr 0 (by cases kind <;> decide) (by simp)
  have cc:0<=kind.lowAllowance:=by cases kind <;> decide
  have fs:=FIj (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw;have:=raw.three;omega) ft.gd ft.zd
   pr.second_numerator_nonneg pr.second_denominator_nonneg cop pr.first_denominator_nonneg
   (by clear * - ord;omega) ft.lo
  obtain ⟨fr,ns,sh⟩:=fs (by
   intro gp cg lf
   have hn:=near gp cg (by clear * - lf;omega)
   unfold TerminalPointNumbers.logSecond at hn
   clear * - hn
   omega)
  have adj:0<=dt-dt % 2:=by have:=raw.pos;omega
  have h:=cost (VMK fj hl fr ns sh bonus) (fund+4 * (dt - dt % 2)) (by omega) (by clear * - floor;omega)
  have extra:=mul_nonneg (sub_nonneg.mpr hp) adj
  rw [raw.three]
  unfold EdgeRate77.value at h ⊢
  unfold EdgeRate77.due
  linear_combination h+extra
section GlobalLift
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D : ubN} {s : ubh D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private theorem uA8R_local {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
 (x:F) {B:FractionRing F[X]} (Bn:B ≠ 0) (dB:rationalDerivative B ≠ 0)
 (ne:B+1 ≠ 0) (unit:ord x B=0) :
 ord x (B+1)-ord x (B+1) % 2<=ord x (rationalDerivative B / B):=by
 have d:rationalDerivative (B+1)=rationalDerivative B:=by
  rw [ufR,<- map_one (algebraMap F[X] (FractionRing F[X])),
   ufU,derivative_one,map_zero,add_zero]
 rw [ord_div x dB Bn,unit,sub_zero,<- d]
 have lo:=ugV x ne (d.symm ▸ dB)
 omega
private theorem uAlL_local (data:A.TerminalData B r) (x:L) {f:EL}
 (df:rationalDerivative f ≠ 0) {l:ℕ} (hf:rho data=f ^ ((2:ℕ) ^ l))
 {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
 (hz:(data.pointNumbers x m).secondDenominator=0)
 (hF:0 < (data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
  ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
  (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
 (hS:0 < (data.pointNumbers x m).logSecond) :
 let n:=data.pointNumbers x m
 ord x f=0/\f+1 ≠ 0/\
  min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection) -
   (2*n.terminalDenominator+n.finalSource)) n.logSecond<=
  ((2 ^ l:ℕ):ℤ)*ord x (f+1):=by
 let n:=data.pointNumbers x m
 have h1:f+1 ≠ 0:=by
  intro h
  have e:f=1:=(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  apply df
  rw [e,<- map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero]
 have hp:rho data+1=(f+1) ^ ((2:ℕ) ^ l):=by
  rw [hf,add_pow_char_pow _ _ 2 l,one_pow]
 have ea:ext (rhoErrorA data) ≠ 0:=extend_ne
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (plane_ne B.den_ne)
   (mul_ne_zero (pow_ne_zero _ (plane_ne (C_ne_zero.mpr A.gamma_ne))) (plane_ne D.ucc)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.ulL B)))
 have eb:ext (rhoErrorB A B) ≠ 0:=extend_ne
  (div_ne_zero (mul_ne_zero (plane_ne data.secondG_ne) (plane_ne A.layer.den_ne)) data.terminalCross_ne)
 have es:ext (rhoErrorA data)+ext (rhoErrorB A B) ≠ 0:=by
  rw [<- uwA data,hp]
  exact pow_ne_zero _ h1
 have hm:=ulG x ea eb es
 rw [<- uwA data,hp,ord_pow x h1] at hm
 have ⟨oa,ob⟩:=u2r data x
 change ord x (ext (rhoErrorA data))=n.secondDenominator+n.leading +
  2*(n.secondNumerator-3*n.terminalDenominator)+n.resultantDirection -
  2*n.terminalVOrder-n.finalSource at oa
 change ord x (ext (rhoErrorB A B))=n.logSecond at ob
 have oa' : ord x (ext (rhoErrorA data))=n.leading+2*n.secondNumerator -
  (n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource):=by
  linarith only [oa,hz,pr.V_eq,pr.S_eq,pr.det_eq]
 rw [oa',ob] at hm
 have hn:0 < ord x (f+1):=by
  have hmin:=lt_min hF hS
  have hpos:(0:ℤ) < ((2 ^ l:ℕ):ℤ):=by positivity
  by_contra! he
  exact (not_le_of_gt hmin) (hm.trans (mul_nonpos_of_nonneg_of_nonpos hpos.le he))
 have eq:(1:EL)+(f+1)=f:=by
  rw [add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have fn:f ≠ 0:=by intro hn';exact rho_ne data (by rw [hf,hn',zero_pow (by positivity)])
 have h1' : (1:EL) ≠ 0:=one_ne_zero
 have hord1:ord x (1:EL)=0:=ord_one x
 have hlo:ord x f=0:=by
  have h12:=ulG x h1' h1 (by rw [eq];exact fn)
  rw [eq,hord1] at h12
  have h21:ord x (1:EL)>=min (ord x f) (ord x (f+1)):=by
   have h0:=ulG x fn h1 (by
    have:f+(f+1)=1:=by rw [<- add_assoc,CharTwo.add_self_eq_zero,zero_add]
    rw [this];exact h1')
   have:f+(f+1)=1:=by rw [<- add_assoc,CharTwo.add_self_eq_zero,zero_add]
   rw [this] at h0;exact h0
  rw [hord1] at h21
  omega
 exact ⟨hlo,h1,hm⟩
private theorem FRo_local (data:A.TerminalData B r) (x:L) {f:EL}
 (df:rationalDerivative f ≠ 0) {l:ℕ} (hf:rho data=f ^ ((2:ℕ) ^ l))
 {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m)) :
 let s:=data.pointNumbers x m
 0 < s.secondNumerator->s.crossPolynomial < s.secondNumerator->
  0 < s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection) -
   (2*s.terminalDenominator+s.finalSource)->
  ord x f=0/\ord x (f+1)-ord x (f+1) % 2<=ord x (rationalDerivative f / f)/\
   min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection) -
    (2*s.terminalDenominator+s.finalSource)) s.logSecond<=(2:ℤ) ^ l*ord x (f+1):=by
 intro s gp cg lf
 have hz:=pr.coprime_second.resolve_left (ne_of_gt gp)
 have hS:0 < s.logSecond:=by
  unfold TerminalPointNumbers.logSecond
  exact sub_pos.mpr (lt_of_lt_of_le cg (le_add_of_nonneg_right pr.first_denominator_nonneg))
 have fn:f ≠ 0:=by intro hn;exact rho_ne data (by rw [hf,hn,zero_pow (by positivity)])
 obtain ⟨un,plus,pm⟩:=uAlL_local data x df (l:=l) hf pr hz lf hS
 refine ⟨un,uA8R_local x fn df plus un,?_⟩
 simpa only [Nat.cast_pow,Nat.cast_ofNat] using pm
theorem uCAJ_77 (data:A.TerminalData B r) (input:NativeInputs A r)
 (cut pole T₀ : K[X]) (hs:um0 data cut pole T₀)
 (j l:ℕ) (rate:EdgeRate77) (price:ℤ) (paid:rate.Good77 price ((2:ℤ) ^ l))
 (hl:2<=l) (hj:l+2=j) (J e:K[X]) (Jn:J ≠ 0) (en:e ≠ 0)
 (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
 (f:EL) (df:rationalDerivative f ≠ 0) (hf:rho data=f ^ ((2:ℕ) ^ l)) (x:L)
 {c ex:ℤ}
 (bonus:wq9 ((2:ℤ) ^ l) (ord x (ext (planeMap (A.secondG B))))
  (ord x (ext (planeMap B.den))) (ord x f) (ord x (f+1)) (ord x (rationalDerivative f / f)) c ex) :
 let g:=ord x (ext (planeMap (A.secondG B)))
 let y:=ord x (ext (A.terminalY B))
 rate.due (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole)))<=
  rate.value (ucY D x) (udQ D x)
   (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+y) y
   g (g-ord x (ext R)) c ex
   ((2:ℤ) ^ l*ord x (rationalDerivative f / f))+price*(uhB D cut pole x:ℤ):=by
 obtain ⟨kind,site⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=flex_frame true data input j l (by omega) (by omega) (fun _ => by omega) J e Jn en gPow dPow f df hf x
 have node:=u26 data input x
 rw [ai,av] at ft node
 dsimp only
 rw [ai,av]
 have sh:=uAB1 data input x
 have floor:=data.u7y input.p2 input.q2 input.r2 cut pole x site pr
 have val:=uCAO_77 (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f / f)) rate price paid hl pr
  (hs x m kind site pr) (Int.natCast_nonneg _) floor hj ft bonus node sh (FRo_local data x df hf pr)
 dsimp only [NativeAlphaData.TerminalData.pointNumbers] at val
 exact val
theorem edgeLedger77_due (data:A.TerminalData B r) (input:NativeInputs A r)
 (cut pole T₀ : K[X]) (cn:cut ≠ 0) (pn:pole ≠ 0) (hs:um0 data cut pole T₀)
 (j l:ℕ) (rate:EdgeRate77) (price:ℤ) (paid:rate.Good77 price ((2:ℤ) ^ l))
 (hl:2<=l) (hj:l+2=j) (J e:K[X]) (Jn:J ≠ 0) (en:e ≠ 0)
 (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
 (df₂ : (J*e).derivative ≠ 0)
 (f:EL) (df:rationalDerivative f ≠ 0) (hf:rho data=f ^ ((2:ℕ) ^ l))
 (sites:Finset L)
 (hwhy:why A B ⊆ sites)
 (hcut:terminalSupport (ext (planeMap cut)) ⊆ sites)
 (hpole:terminalSupport (ext (planeMap pole)) ⊆ sites)
 (hlog:terminalSupport (rationalDerivative f / f) ⊆ sites)
 {cFn exFn:L->ℤ}
 (bp : ∀ x ∈ sites,wq9 ((2:ℤ) ^ l) (ord x (ext (planeMap (A.secondG B))))
  (ord x (ext (planeMap B.den))) (ord x f) (ord x (f+1))
  (ord x (rationalDerivative f / f)) (cFn x) (exFn x))
 (hc:4*((∑ x ∈ sites,cFn x:ℤ):ℚ)<=
  2*(terminalCoordinates A B r 18-terminalCoordinates A B r 19)+yDegree (terminalCoordinates A B r))
 (hx:8*((∑ x ∈ sites,exFn x:ℤ):ℚ)<=
  6*(terminalCoordinates A B r 18-terminalCoordinates A B r 19)+yDegree (terminalCoordinates A B r)) :
 let x:=terminalCoordinates A B r
 let h:ℤ:=(2:ℤ) ^ l
 let m:ℤ:=∑ t ∈ sites,if 0 < ord t (ext (planeMap (A.secondG B))) then ord t (ext (A.terminalY B)) else 0
 ∃ i b v k rv e0 w g a z0 c d bn cash:ℤ,∃ z:ℚ,
  Account x z i b v k rv e0 w g a z0 c/\
  d<=-h/\
  8*(bn:ℚ)<=6*(x 18-x 19)+yDegree x/\
  (cash:ℚ)<=(ujD D cut pole:ℚ)/\
  rate.due cut.natDegree pole.natDegree<=
   rate.k*k+rate.r*(2*rv+e0)+rate.e*e0+rate.g*g +
   rate.i*i+rate.v*v+rate.d*d+rate.m*m+rate.c*c +
   rate.x*bn+rate.w*(g-w)+price*cash:=by
 intro x h m
 have ac0:=account data input j J e Jn en gPow dPow df₂ sites hwhy
 have ac:Account x ((uby.denominator (D.gj 2)).natDegree:ℚ)
  (∑ t ∈ sites,ucY D t) (∑ t ∈ sites,uem D t) (∑ t ∈ sites,udQ D t)
  (∑ t ∈ sites,ord t (ext A.terminalK)) (∑ t ∈ sites,ord t (ext (A.terminalD B)))
  (∑ t ∈ sites,ord t (ext (A.terminalY B))) (∑ t ∈ sites,ord t (ext R))
  (∑ t ∈ sites,ord t (ext (planeMap (A.secondG B))))
  (∑ t ∈ sites,ord t (ext (planeMap (D.gj 2))))
  (∑ t ∈ sites,ord t (ext (planeMap (D.gj 2))) % 2)
  (∑ t ∈ sites,cFn t):=
  ⟨ac0.ii,ac0.ib,ac0.iv,ac0.ik,ac0.ir,ac0.ie,ac0.iw,ac0.ig,ac0.ia,ac0.iz,hc⟩
 have fn:f ≠ 0:=by
  intro hfz;exact rho_ne data (by rw [hf,hfz,zero_pow (by positivity)])
 have hd:(2:ℤ) ^ l * ∑ t ∈ sites,ord t (rationalDerivative f / f)<=-h:=by
  rw [ucW _ sites hlog]
  have hle:spatialDegree (rationalDerivative f / f)<=-1:=by
   have:=utG fn df;omega
  dsimp only [h]
  nlinarith [show (0:ℤ)<=(2:ℤ) ^ l by positivity]
 have cs : ∑ t ∈ sites,ord t (ext (planeMap cut))=(cut.natDegree:ℤ):=by
  rw [ucW _ sites hcut,uec (algebraMap K L) _ (plane_ne cn)]
  exact spatialDegree_algebraMap cut
 have ps : ∑ t ∈ sites,ord t (ext (planeMap pole))=(pole.natDegree:ℤ):=by
  rw [ucW _ sites hpole,uec (algebraMap K L) _ (plane_ne pn)]
  exact spatialDegree_algebraMap pole
 have pp:=Finset.sum_le_sum (s:=sites) (fun t ht =>
  uCAJ_77 data input cut pole T₀ hs j l rate price paid hl hj J e Jn en gPow dPow f df hf t (bp t ht))
 simp only [EdgeRate77.due,EdgeRate77.value,Finset.sum_sub_distrib,Finset.sum_add_distrib,
  <- Finset.mul_sum,cs,ps] at pp
 refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,(∑ t ∈ sites,(uhB D cut pole t:ℤ)),_,ac,hd,hx,
  by exact_mod_cast usT D cut pole sites,?_⟩
 unfold EdgeRate77.due
 dsimp only [m]
 linarith only [pp]
end GlobalLift
/-- Universal `∀ h ≥ 16` EdgeTail cut 1 (`due = 320 * (db + dp)`).
    Closes 10/13 open `EdgeProof74x8` goals (`L2201..L2241, L2701, L3151, L6991, L9041, L9441`). -/
def q_edge77_1:EdgeRate77:=⟨44,276,-320,-239,320,-320,160,320,120,16,44⟩
/-- Universal `∀ h ≥ 32` EdgeTail cut 2 (`m = 0`, `due = 1000 * (db + dp)`).
    Together with `q_edge77_1`, closes ALL 13/13 open `EdgeProof74x8` goals (`L2711, L3581, L10251`). -/
def q_edge77_2:EdgeRate77:=⟨134,866,-1000,-738,1000,-1000,493,0,370,37,134⟩
private theorem q_edge77_1_c0 {i v k r e w g a c x D h fund:ℤ}
 (hh:16<=h) (o:EdgeCore70 i v k r e w g a c x D h)
 (p:EdgeCase070 i v k r e w g a c x D h)
 (df:0<=fund) (pf:8*k-4*w-34-31*i<=fund) :
 0<=q_edge77_1.value i v k r e g w c x D+11*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12a,t12b⟩:=o
 obtain ⟨⟨t13a,t13b⟩,t14,t15,t16,_,_,_,t20,t21,t22⟩:=p
 have hg : ¬ 0 < g:=by omega
 simp only [EdgeRate77.value,q_edge77_1,if_neg hg]
 by_contra! hbad
 have hneg:(44)*k+(276)*r+(-320)*e+(-239)*g+(320)*i+(-320)*v+(160)*D+(320)*0+(120)*c+(16)*x+(44)*w+(11)*fund<=-1:=by omega
 rcases t20 with t20 | t20 | t20 | t20
 ·rcases t21 with t21 | t21 | ⟨t21a,t21b⟩
  ·rcases t15 with t15 | t15
   ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t15 t2 t20 t21 t3 t4 t5 t6 t7 t8 t9;linarith)
   ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t15 t2 t20 t21 t3 t4 t5 t6 t7 t8 t9;linarith)
  ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t2 t20 t21 t3 t4 t5 t6 t7 t8 t9;linarith)
  ·rcases t16 with t16 | ⟨t16a,t16b⟩
   ·rcases (show e<=0\/1<=e by omega) with hb_0 | hb_0
    ·(clear * - df hb_0 hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t16 t2 t20 t21a t21b t3 t4 t5 t6 t7 t8 t9;linarith)
    ·rcases (show ((r-e) / 2)<=-1\/0<=((r-e) / 2) by omega) with hb_1 | hb_1
     ·(clear * - df hb_0 hb_1 hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t16 t2 t20 t21a t21b t3 t4 t5 t6 t7 t8 t9;linarith)
     ·(clear * - df hb_0 hb_1 hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t16 t2 t20 t21a t21b t3 t4 t5 t6 t7 t8 t9;linarith)
   ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t16a t16b t2 t20 t21a t21b t3 t4 t5 t6 t7 t8 t9;linarith)
 ·rcases t15 with t15 | t15
  ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t15 t2 t20 t3 t4 t5 t6 t7 t8 t9;linarith)
  ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t15 t2 t20 t3 t4 t5 t6 t7 t8 t9;linarith)
 ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t2 t20 t3 t4 t5 t6 t7 t8 t9;linarith)
 ·rcases t22 with t22 | t22 | t22
  ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t2 t20 t22 t3 t4 t5 t6 t7 t8 t9;linarith)
  ·rcases t15 with t15 | t15
   ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t15 t2 t20 t22 t3 t4 t5 t6 t7 t8 t9;linarith)
   ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t15 t2 t20 t22 t3 t4 t5 t6 t7 t8 t9;linarith)
  ·rcases t16 with t16 | ⟨t16a,t16b⟩
   ·rcases (show ((r-e) / 2)<=-1\/0<=((r-e) / 2) by omega) with hb_0 | hb_0
    ·(clear * - df hb_0 hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t16 t2 t20 t22 t3 t4 t5 t6 t7 t8 t9;linarith)
    ·(clear * - df hb_0 hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t16 t2 t20 t22 t3 t4 t5 t6 t7 t8 t9;linarith)
   ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t16a t16b t2 t20 t22 t3 t4 t5 t6 t7 t8 t9;linarith)
private theorem q_edge77_1_c1 {i v k r e w g a c x D h fund:ℤ}
 (hh:16<=h) (o:EdgeCore70 i v k r e w g a c x D h)
 (p:EdgeCase170 i v k r e w g a c x D h)
 (df:0<=fund) (pf:8*k-4*w-34-31*i<=fund) :
 0<=q_edge77_1.value i v k r e g w c x D+11*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12a,t12b⟩:=o
 obtain ⟨t13,t14,_,t16,_,_,_,_,_,_,_,t24,_,t26,_,t28⟩:=p
 have hg:0 < g:=by omega
 simp only [EdgeRate77.value,q_edge77_1,if_pos hg]
 by_contra! hbad
 have hneg:(44)*k+(276)*r+(-320)*e+(-239)*g+(320)*i+(-320)*v+(160)*D+(320)*e+(120)*c+(16)*x+(44)*w+(11)*fund<=-1:=by omega
 rcases t26 with t26 | t26
 ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t2 t24 t26 t28 t3 t4 t5 t6 t7 t8 t9;linarith)
 ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t2 t24 t26 t28 t3 t4 t5 t6 t7 t8 t9;linarith)
private theorem q_edge77_1_c2 {i v k r e w g a c x D h fund:ℤ}
 (hh:16<=h) (o:EdgeCore70 i v k r e w g a c x D h)
 (p:EdgeCase270 i v k r e w g a c x D h)
 (df:0<=fund) (pf:8*k-4*w-34-31*i<=fund) :
 0<=q_edge77_1.value i v k r e g w c x D+11*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12a,t12b⟩:=o
 obtain ⟨t13,t14,_,t16,t17,_,_,_,_,_,_,⟨t24a,t24b⟩,t25,_,t27,t28,t29,t30⟩:=p
 have hg:0 < g:=by omega
 simp only [EdgeRate77.value,q_edge77_1,if_pos hg]
 by_contra! hbad
 have hneg:(44)*k+(276)*r+(-320)*e+(-239)*g+(320)*i+(-320)*v+(160)*D+(320)*e+(120)*c+(16)*x+(44)*w+(11)*fund<=-1:=by omega
 rcases t17 with t17 | t17 | t17
 ·rcases (show v<=0\/1<=v by omega) with hb_0 | hb_0
  ·(clear * - df hb_0 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t28 t3 t4 t5 t6 t7 t8 t9;linarith)
  ·rcases (show ((r-e) / 2)<=-1\/0<=((r-e) / 2) by omega) with hb_1 | hb_1
   ·(clear * - df hb_0 hb_1 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t28 t3 t4 t5 t6 t7 t8 t9;linarith)
   ·(clear * - df hb_0 hb_1 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t28 t3 t4 t5 t6 t7 t8 t9;linarith)
 ·rcases t30 with t30 | t30 | t30 | t30
  ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t28 t3 t30 t4 t5 t6 t7 t8 t9;linarith)
  ·rcases (show v<=0\/1<=v by omega) with hb_0 | hb_0
   ·(clear * - df hb_0 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t28 t3 t30 t4 t5 t6 t7 t8 t9;linarith)
   ·rcases (show ((r-e) / 2)<=-1\/0<=((r-e) / 2) by omega) with hb_1 | hb_1
    ·(clear * - df hb_0 hb_1 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t28 t3 t30 t4 t5 t6 t7 t8 t9;linarith)
    ·(clear * - df hb_0 hb_1 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t28 t3 t30 t4 t5 t6 t7 t8 t9;linarith)
  ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t28 t3 t30 t4 t5 t6 t7 t8 t9;linarith)
  ·rcases t29 with t29 | t29
   ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t28 t29 t3 t30 t4 t5 t6 t7 t8 t9;linarith)
   ·rcases (show v<=0\/1<=v by omega) with hb_0 | hb_0
    ·(clear * - df hb_0 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t28 t29 t3 t30 t4 t5 t6 t7 t8 t9;linarith)
    ·rcases (show ((r-e) / 2)<=15\/16<=((r-e) / 2) by omega) with hb_1 | hb_1
     ·(clear * - df hb_0 hb_1 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t28 t29 t3 t30 t4 t5 t6 t7 t8 t9;linarith)
     ·(clear * - df hb_0 hb_1 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t28 t29 t3 t30 t4 t5 t6 t7 t8 t9;
       have:h<=(r - e) / 2:=by clear * - t0 t1 t2 t4 t12a t12b t13 t14 t17 t30 hb_0;omega
       linarith)
 ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t28 t3 t4 t5 t6 t7 t8 t9;linarith)
private theorem q_edge77_1_c3 {i v k r e w g a c x D h fund:ℤ}
 (hh:16<=h) (o:EdgeCore70 i v k r e w g a c x D h)
 (p:EdgeCase370 i v k r e w g a c x D h)
 (df:0<=fund) (pf:8*k-4*w-34-31*i<=fund) :
 0<=q_edge77_1.value i v k r e g w c x D+11*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12a,t12b⟩:=o
 obtain ⟨t13,t14,_,t16,_,t18,_,_,_,_,_,⟨t24a,t24b⟩,t25,t26,t27⟩:=p
 have hg:0 < g:=by omega
 simp only [EdgeRate77.value,q_edge77_1,if_pos hg]
 by_contra! hbad
 have hneg:(44)*k+(276)*r+(-320)*e+(-239)*g+(320)*i+(-320)*v+(160)*D+(320)*e+(120)*c+(16)*x+(44)*w+(11)*fund<=-1:=by omega
 rcases t18 with t18 | t18 | t18 | t18
 ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t18 t2 t24a t24b t25 t26 t3 t4 t5 t6 t7 t8 t9;linarith)
 ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t18 t2 t24a t24b t25 t26 t3 t4 t5 t6 t7 t8 t9;linarith)
 ·rcases (show w<=82\/83<=w by omega) with hb_0 | hb_0
  ·(clear * - df hb_0 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t18 t2 t24a t24b t25 t26 t3 t4 t5 t6 t7 t8 t9;linarith)
  ·rcases (show v<=0\/1<=v by omega) with hb_1 | hb_1
   ·(clear * - df hb_0 hb_1 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t18 t2 t24a t24b t25 t26 t3 t4 t5 t6 t7 t8 t9;linarith)
   ·rcases (show ((r-e) / 2)<=22\/23<=((r-e) / 2) by omega) with hb_2 | hb_2
    ·(clear * - df hb_0 hb_1 hb_2 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t18 t2 t24a t24b t25 t26 t3 t4 t5 t6 t7 t8 t9;linarith)
    ·rcases (show k<=44\/45<=k by omega) with hb_3 | hb_3
     ·(clear * - df hb_0 hb_1 hb_2 hb_3 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t18 t2 t24a t24b t25 t26 t3 t4 t5 t6 t7 t8 t9;linarith)
     ·(clear * - df hb_0 hb_1 hb_2 hb_3 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t18 t2 t24a t24b t25 t26 t3 t4 t5 t6 t7 t8 t9;
       have ha0:a < 1:=by linarith
       have hD0:D+h < 1:=by linarith
       have hg0:g-4*h < 1:=by linarith
       have hc0:c < 1:=by linarith
       have hk0:5*h-k+2*r-a-2*g < 1:=by linarith
       have ha1:a=0:=by clear * - t8 ha0;omega
       have hD1:D=-h:=by clear * - t11 hD0;omega
       have hg1:g=4 * h:=by clear * - t13 hg0;omega
       have hc1:c=0:=by clear * - t9 hc0;omega
       have hk1:5 * h - k+2 * r - a - 2 * g=0:=by clear * - t18 t24a t24b hk0;omega
       have h5lo : -1 < 5*((r-e) / 2)-7*h:=by linarith
       have h5hi:5*((r-e) / 2)-7*h < 0:=by linarith
       clear * - h5lo h5hi;omega)
 ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t18 t2 t24a t24b t25 t26 t3 t4 t5 t6 t7 t8 t9;linarith)
theorem q_edge77_1_good {h:ℤ} (hh:16<=h):q_edge77_1.Good77 11 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hq fund df pf
 rcases hq with ⟨o,c0 | c1 | c2 | c3⟩
 ·exact q_edge77_1_c0 hh o c0 df pf
 ·exact q_edge77_1_c1 hh o c1 df pf
 ·exact q_edge77_1_c2 hh o c2 df pf
 ·exact q_edge77_1_c3 hh o c3 df pf
private theorem q_edge77_2_c0 {i v k r e w g a c x D h fund:ℤ}
 (hh:32<=h) (o:EdgeCore70 i v k r e w g a c x D h)
 (p:EdgeCase070 i v k r e w g a c x D h)
 (df:0<=fund) (pf:8*k-4*w-34-31*i<=fund) :
 0<=q_edge77_2.value i v k r e g w c x D+34*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12a,t12b⟩:=o
 obtain ⟨⟨t13a,t13b⟩,t14,t15,t16,_,_,_,t20,t21,t22⟩:=p
 have hg : ¬ 0 < g:=by omega
 simp only [EdgeRate77.value,q_edge77_2,if_neg hg]
 by_contra! hbad
 have hneg:(134)*k+(866)*r+(-1000)*e+(-738)*g+(1000)*i+(-1000)*v+(493)*D+(0)*0+(370)*c+(37)*x+(134)*w+(34)*fund<=-1:=by omega
 rcases t20 with t20 | t20 | t20 | t20
 ·rcases t21 with t21 | t21 | ⟨t21a,t21b⟩
  ·rcases t15 with t15 | t15
   ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t15 t2 t20 t21 t3 t4 t5 t6 t7 t8 t9;linarith)
   ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t15 t2 t20 t21 t3 t4 t5 t6 t7 t8 t9;linarith)
  ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t2 t20 t21 t3 t4 t5 t6 t7 t8 t9;linarith)
  ·rcases t16 with t16 | ⟨t16a,t16b⟩
   ·rcases (show e<=0\/1<=e by omega) with hb_0 | hb_0
    ·(clear * - df hb_0 hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t16 t2 t20 t21a t21b t3 t4 t5 t6 t7 t8 t9;linarith)
    ·rcases (show ((r-e) / 2)<=-1\/0<=((r-e) / 2) by omega) with hb_1 | hb_1
     ·(clear * - df hb_0 hb_1 hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t16 t2 t20 t21a t21b t3 t4 t5 t6 t7 t8 t9;linarith)
     ·(clear * - df hb_0 hb_1 hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t16 t2 t20 t21a t21b t3 t4 t5 t6 t7 t8 t9;linarith)
   ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t16a t16b t2 t20 t21a t21b t3 t4 t5 t6 t7 t8 t9;linarith)
 ·rcases t15 with t15 | t15
  ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t15 t2 t20 t3 t4 t5 t6 t7 t8 t9;linarith)
  ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t15 t2 t20 t3 t4 t5 t6 t7 t8 t9;linarith)
 ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t2 t20 t3 t4 t5 t6 t7 t8 t9;linarith)
 ·rcases t22 with t22 | t22 | t22
  ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t2 t20 t22 t3 t4 t5 t6 t7 t8 t9;linarith)
  ·rcases t15 with t15 | t15
   ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t15 t2 t20 t22 t3 t4 t5 t6 t7 t8 t9;linarith)
   ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t15 t2 t20 t22 t3 t4 t5 t6 t7 t8 t9;linarith)
  ·rcases t16 with t16 | ⟨t16a,t16b⟩
   ·rcases (show ((r-e) / 2)<=-1\/0<=((r-e) / 2) by omega) with hb_0 | hb_0
    ·(clear * - df hb_0 hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t16 t2 t20 t22 t3 t4 t5 t6 t7 t8 t9;linarith)
    ·(clear * - df hb_0 hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t16 t2 t20 t22 t3 t4 t5 t6 t7 t8 t9;linarith)
   ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13a t13b t14 t16a t16b t2 t20 t22 t3 t4 t5 t6 t7 t8 t9;linarith)
private theorem q_edge77_2_c1 {i v k r e w g a c x D h fund:ℤ}
 (hh:32<=h) (o:EdgeCore70 i v k r e w g a c x D h)
 (p:EdgeCase170 i v k r e w g a c x D h)
 (df:0<=fund) (pf:8*k-4*w-34-31*i<=fund) :
 0<=q_edge77_2.value i v k r e g w c x D+34*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12a,t12b⟩:=o
 obtain ⟨t13,t14,_,t16,_,_,_,_,_,_,_,t24,_,t26,_,t28⟩:=p
 have hg:0 < g:=by omega
 simp only [EdgeRate77.value,q_edge77_2,if_pos hg]
 by_contra! hbad
 have hneg:(134)*k+(866)*r+(-1000)*e+(-738)*g+(1000)*i+(-1000)*v+(493)*D+(0)*e+(370)*c+(37)*x+(134)*w+(34)*fund<=-1:=by omega
 rcases t26 with t26 | t26
 ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t2 t24 t26 t28 t3 t4 t5 t6 t7 t8 t9;linarith)
 ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t2 t24 t26 t28 t3 t4 t5 t6 t7 t8 t9;linarith)
private theorem q_edge77_2_c2 {i v k r e w g a c x D h fund:ℤ}
 (hh:32<=h) (o:EdgeCore70 i v k r e w g a c x D h)
 (p:EdgeCase270 i v k r e w g a c x D h)
 (df:0<=fund) (pf:8*k-4*w-34-31*i<=fund) :
 0<=q_edge77_2.value i v k r e g w c x D+34*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12a,t12b⟩:=o
 obtain ⟨t13,t14,_,t16,t17,_,_,_,_,_,_,⟨t24a,t24b⟩,t25,_,t27,t28,t29,t30⟩:=p
 have hg:0 < g:=by omega
 simp only [EdgeRate77.value,q_edge77_2,if_pos hg]
 by_contra! hbad
 have hneg:(134)*k+(866)*r+(-1000)*e+(-738)*g+(1000)*i+(-1000)*v+(493)*D+(0)*e+(370)*c+(37)*x+(134)*w+(34)*fund<=-1:=by omega
 rcases t17 with t17 | t17 | t17
 ·rcases t27 with t27 | t27
  ·rcases (show e<=0\/1<=e by omega) with hb_0 | hb_0
   ·(clear * - df hb_0 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t27 t28 t3 t4 t5 t6 t7 t8 t9;linarith)
   ·rcases (show ((r-e) / 2)<=-1\/0<=((r-e) / 2) by omega) with hb_1 | hb_1
    ·(clear * - df hb_0 hb_1 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t27 t28 t3 t4 t5 t6 t7 t8 t9;linarith)
    ·(clear * - df hb_0 hb_1 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t27 t28 t3 t4 t5 t6 t7 t8 t9;linarith)
  ·rcases (show v<=0\/1<=v by omega) with hb_0 | hb_0
   ·(clear * - df hb_0 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t27 t28 t3 t4 t5 t6 t7 t8 t9;linarith)
   ·rcases (show ((r-e) / 2)<=0\/1<=((r-e) / 2) by omega) with hb_1 | hb_1
    ·(clear * - df hb_0 hb_1 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t27 t28 t3 t4 t5 t6 t7 t8 t9;linarith)
    ·(clear * - df hb_0 hb_1 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t27 t28 t3 t4 t5 t6 t7 t8 t9;linarith)
 ·rcases t30 with t30 | t30 | t30 | t30
  ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t28 t3 t30 t4 t5 t6 t7 t8 t9;linarith)
  ·rcases t27 with t27 | t27
   ·rcases (show i<=0\/1<=i by omega) with hb_0 | hb_0
    ·rcases (show ((r-e) / 2)<=-1\/0<=((r-e) / 2) by omega) with hb_1 | hb_1
     ·(clear * - df hb_0 hb_1 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t27 t28 t3 t30 t4 t5 t6 t7 t8 t9;linarith)
     ·(clear * - df hb_0 hb_1 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t27 t28 t3 t30 t4 t5 t6 t7 t8 t9;linarith)
    ·(clear * - df hb_0 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t27 t28 t3 t30 t4 t5 t6 t7 t8 t9;linarith)
   ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t27 t28 t3 t30 t4 t5 t6 t7 t8 t9;linarith)
  ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t28 t3 t30 t4 t5 t6 t7 t8 t9;linarith)
  ·rcases t29 with t29 | t29
   ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t28 t29 t3 t30 t4 t5 t6 t7 t8 t9;linarith)
   ·rcases (show v<=0\/1<=v by omega) with hb_0 | hb_0
    ·(clear * - df hb_0 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t28 t29 t3 t30 t4 t5 t6 t7 t8 t9;linarith)
    ·rcases (show ((r-e) / 2)<=31\/32<=((r-e) / 2) by omega) with hb_1 | hb_1
     ·(clear * - df hb_0 hb_1 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t28 t29 t3 t30 t4 t5 t6 t7 t8 t9;linarith)
     ·(clear * - df hb_0 hb_1 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t28 t29 t3 t30 t4 t5 t6 t7 t8 t9;
       have:h<=(r - e) / 2:=by clear * - t0 t1 t2 t4 t12a t12b t13 t14 t17 t30 hb_0;omega
       linarith)
 ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t17 t2 t24a t24b t25 t28 t3 t4 t5 t6 t7 t8 t9;linarith)
private theorem q_edge77_2_c3 {i v k r e w g a c x D h fund:ℤ}
 (hh:32<=h) (o:EdgeCore70 i v k r e w g a c x D h)
 (p:EdgeCase370 i v k r e w g a c x D h)
 (df:0<=fund) (pf:8*k-4*w-34-31*i<=fund) :
 0<=q_edge77_2.value i v k r e g w c x D+34*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12a,t12b⟩:=o
 obtain ⟨t13,t14,_,t16,_,t18,_,_,_,_,_,⟨t24a,t24b⟩,t25,t26,t27⟩:=p
 have hg:0 < g:=by omega
 simp only [EdgeRate77.value,q_edge77_2,if_pos hg]
 by_contra! hbad
 have hneg:(134)*k+(866)*r+(-1000)*e+(-738)*g+(1000)*i+(-1000)*v+(493)*D+(0)*e+(370)*c+(37)*x+(134)*w+(34)*fund<=-1:=by omega
 rcases t18 with t18 | t18 | t18 | t18
 ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t18 t2 t24a t24b t25 t26 t3 t4 t5 t6 t7 t8 t9;linarith)
 ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t18 t2 t24a t24b t25 t26 t3 t4 t5 t6 t7 t8 t9;linarith)
 ·rcases t27 with t27 | ⟨t27a,t27b⟩
  ·rcases (show ((r-e) / 2)<=44\/45<=((r-e) / 2) by omega) with hb_0 | hb_0
   ·(clear * - df hb_0 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t18 t2 t24a t24b t25 t26 t27 t3 t4 t5 t6 t7 t8 t9;linarith)
   ·rcases (show k<=84\/85<=k by omega) with hb_1 | hb_1
    ·(clear * - df hb_0 hb_1 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t18 t2 t24a t24b t25 t26 t27 t3 t4 t5 t6 t7 t8 t9;linarith)
    ·rcases (show i<=0\/1<=i by omega) with hb_2 | hb_2
     ·rcases (show ((r-e) / 2)<=45\/46<=((r-e) / 2) by omega) with hb_3 | hb_3
      ·(clear * - df hb_0 hb_1 hb_2 hb_3 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t18 t2 t24a t24b t25 t26 t27 t3 t4 t5 t6 t7 t8 t9;linarith)
      ·(clear * - df hb_0 hb_1 hb_2 hb_3 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t18 t2 t24a t24b t25 t26 t27 t3 t4 t5 t6 t7 t8 t9;
        have h1a:5 < 3*((r-e) / 2)-4*h:=by linarith
        have h1b:3*((r-e) / 2)-4*h < 7:=by linarith
        have h2a : -3 < 5*((r-e) / 2)-7*h:=by linarith
        have h2b:5*((r-e) / 2)-7*h < -1:=by linarith
        have hh36:h=36/\(r - e) / 2=50:=by clear * - h1a h1b h2a h2b;omega
        linarith)
     ·(clear * - df hb_0 hb_1 hb_2 hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t18 t2 t24a t24b t25 t26 t27 t3 t4 t5 t6 t7 t8 t9;linarith)
  ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t18 t2 t24a t24b t25 t26 t27a t27b t3 t4 t5 t6 t7 t8 t9;linarith)
 ·(clear * - df hh hneg pf t0 t1 t10 t11 t12a t12b t13 t14 t16 t18 t2 t24a t24b t25 t26 t3 t4 t5 t6 t7 t8 t9;linarith)
theorem q_edge77_2_good {h:ℤ} (hh:32<=h):q_edge77_2.Good77 34 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D hq fund df pf
 rcases hq with ⟨o,c0 | c1 | c2 | c3⟩
 ·exact q_edge77_2_c0 hh o c0 df pf
 ·exact q_edge77_2_c1 hh o c1 df pf
 ·exact q_edge77_2_c2 hh o c2 df pf
 ·exact q_edge77_2_c3 hh o c3 df pf
end ProximityPrize.SubmissionBinaryLower.T60
