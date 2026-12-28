import ProximityPrize.SubmissionBinaryLower.TEdgePoint70
import ProximityPrize.SubmissionBinaryLower.TShiftPoint70
import ProximityPrize.SubmissionBinaryLower.TMovePoint69
import ProximityPrize.SubmissionBinaryLower.TLongCaps68
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private theorem a9 {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
  (x:F) {B:FractionRing F[X]} (Bn:B≠0) (dB:xmE B≠0)
  (ne:B+1≠0) (unit:ord x B=0) :
  ord x (B+1)-ord x (B+1) % 2<=ord x (xmE B/B):=by
 have d:xmE (B+1)=xmE B:=by
  rw[ufR,← map_one (algebraMap F[X] (FractionRing F[X])),
   ufU,derivative_one,map_zero,add_zero]
 rw[ord_div x dB Bn,unit,sub_zero,← d]
 have lo:=ugV x ne (d.symm ▸ dB)
 omega
private theorem a8 (data:A.TerminalData B r) (x:L) {f:EL}
  (df:xmE f≠0) {l:ℕ} (hf:rho data=f^(2^l))
  {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
  (hz:(data.pointNumbers x m).secondDenominator=0)
  (hF:0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
   ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
   (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
  (hS:0<(data.pointNumbers x m).logSecond) :
  let n:=data.pointNumbers x m
  ord x f=0/\f+1≠0/\
   min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-
     (2*n.terminalDenominator+n.finalSource)) n.logSecond<=
    ((2^l:ℕ):ℤ)*ord x (f+1):=by
 let n:=data.pointNumbers x m
 have h1:f+1≠0:=by
  intro h
  have e:f=1:=(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  apply df
  rw[e,← map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero]
 have hp:rho data+1=(f+1)^(2^l):=by rw[hf,add_pow_char_pow _ _ 2 l,one_pow]
 have ea:ext (YKM data)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (plane_ne B.den_ne)
   (mul_ne_zero (pow_ne_zero _ (plane_ne (C_ne_zero.mpr A.gamma_ne))) (plane_ne D.ucc)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.ulL B)))
 have eb:ext (YKQ A B)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (plane_ne data.secondG_ne) (plane_ne A.layer.den_ne)) data.terminalCross_ne)
 have es:ext (YKM data)+ext (YKQ A B)≠0:=by
  rw[← uwA data,hp]
  exact pow_ne_zero _ h1
 have hm:=ulG x ea eb es
 rw[← uwA data,hp,ord_pow x h1] at hm
 have ⟨oa,ob⟩:=u2r data x
 change ord x (ext (YKM data))=n.secondDenominator+n.leading+
  2*(n.secondNumerator-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource at oa
 change ord x (ext (YKQ A B))=n.logSecond at ob
 have oa':ord x (ext (YKM data))=n.leading+2*n.secondNumerator-
   (n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource):=by
  linarith only[oa,hz,pr.V_eq,pr.S_eq,pr.det_eq]
 rw[oa',ob] at hm
 have hn:0<ord x (f+1):=by
  have al:=lt_min hF hS
  have ak:(0:ℤ)<((2^l:ℕ):ℤ):=by positivity
  by_contra! he
  exact (not_le_of_gt al) (hm.trans (mul_nonpos_of_nonneg_of_nonpos ak.le he))
 have eq:(1:EL)+(f+1)=f:=by
  rw[add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have aj:=uiJ x (one_ne_zero:(1:EL)≠0) h1 (by simpa only [ord_one] using hn)
 rw[eq,ord_one] at aj
 exact ⟨aj.2,h1,hm⟩
theorem kWd (data:A.TerminalData B r) (x:L)
   {f:EL} (df:xmE f≠0) (hf:rho data=f^((2:ℕ)^0))
   {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m)) :
   let s:=data.pointNumbers x m
   let i:=kind.lowAllowance
   let r:=2*s.terminalDenominator+s.finalSource
   let g:=s.secondNumerator
   let w:=g-s.firstDirection
   let n:=ord x (f+1)
   ∀ c:ℤ,4*c<=s.leading->2*c<=s.middle+i →
   0<g->r+i<2*g+3*c->w+r<s.leading+2*g →
    ord x f=0/\0<n/\(s.leading+2*g-w-r<=n\/2*g+3*c-r-i<=2*n):=by
 intro s i r g w n c ca cb gp sr sf
 have fc:3*c<=s.firstCoefficient+i:=by
  have a:=pr.first_factor
  have b:=pr.first_source_simple
  change s.leading+s.middle=2*s.firstCoefficient+s.initialSource at a
  change s.initialSource=0\/s.initialSource=1 at b
  have ip:0<=i:=by change 0<=kind.lowAllowance;cases kind <;> decide
  clear * - a b ca cb ip
  omega
 have er:r=s.firstCoefficient+2*s.crossPolynomial:=by
  have a:=pr.second_factor
  have b:=pr.D_eq
  change s.firstCoefficient=2*s.secondCoefficient+s.finalSource at a
  change s.terminalDenominator=s.secondCoefficient+s.crossPolynomial at b
  unfold r
  omega
 have ls:2*g+3*c-r-i<=2*s.logSecond:=by
  have fp:=pr.first_denominator_nonneg
  change 0<=s.firstDenominator at fp
  change 2*g+3*c-r-i<=2*(g+s.firstDenominator-s.crossPolynomial)
  clear * - fc er fp
  omega
 have hz:=pr.coprime_second.resolve_left (ne_of_gt gp)
 have lf:0<s.leading+2*g-w-r:=by omega
 have lg:0<s.logSecond:=by omega
 obtain ⟨un,_,pm⟩:=a8 data x df (l:=0) hf pr hz lf lg
 change min (s.leading+2*g-w-r) s.logSecond<=((2^0:ℕ):ℤ)*n at pm
 norm_num at pm
 refine ⟨un,?_⟩
 clear * - lf lg pm ls
 omega
set_option maxHeartbeats 180000 in
private theorem ab (data:A.TerminalData B r) (x:L)
   {f:EL} (df:xmE f≠0) (hf:rho data=f^((2:ℕ)^6))
   {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m)) :
   let s:=data.pointNumbers x m
   0<s.secondNumerator->s.crossPolynomial<s.secondNumerator →
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) →
    ord x f=0/\ord x (f+1)-ord x (f+1)%2<=ord x (xmE f/f)/\
     min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
       (2*s.terminalDenominator+s.finalSource)) s.logSecond<=64*ord x (f+1):=by
 intro s gp cg lf
 have hz:=pr.coprime_second.resolve_left (ne_of_gt gp)
 have hS:0<s.logSecond:=by
  unfold TerminalPointNumbers.logSecond
  exact sub_pos.mpr (lt_of_lt_of_le cg (le_add_of_nonneg_right pr.first_denominator_nonneg))
 have fn:f≠0:=by intro hn;exact rho_ne data (by rw[hf,hn,zero_pow (by decide)])
 obtain ⟨un,plus,pm⟩:=a8 data x df (l:=6) hf pr hz lf hS
 exact ⟨un,a9 x fn df plus un,pm⟩
set_option maxHeartbeats 600000 in
theorem kWe (data:A.TerminalData B r) (input:NativeInputs A r)
   (cut pole T₀:K[X]) (hs:um0 data cut pole T₀)
   (j:ℕ) (hj:9<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
   (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
   (f:EL) (df:xmE f≠0) (hf:rho data=f^((2:ℕ)^6)) (x:L) :
   let g:=ord x (ext (planeMap (A.secondG B)))
   let y:=ord x (ext (A.terminalY B))
   166*ord x (ext (planeMap cut))+104*ord x (ext (planeMap pole))<=
    52*ord x (ext A.terminalK)+52*(2*ord x (ext (A.terminalD B))+y)-104*y-
    10*(g-ord x (ext R))-52*g+92*ucY D x-
    208*udQ D x+52*(64*ord x (xmE f/f))+320*(if 0<g then y else 0)+(uhB D cut pole x:ℤ):=by
 obtain ⟨kind,site⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=at_frame data input j 6 (by clear * - hj;omega) (.inl hj) J e Jn en gPow dPow f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=kZQ data input x
 have direct:=data.uso input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
  input.norm input.width input.cap input.primitive x site cut pole pr
 have ticket:=data.utH input.p2 input.q2 input.r2 cut pole x site pr input.bn input.qn direct
 have val:=Kcb (j:=j) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (xmE f/f)) pr (hs x m kind site pr) (Int.natCast_nonneg _) ticket hj
  ft node sh (ab data x df hf pr)
 dsimp only[NativeAlphaData.TerminalData.pointNumbers] at val
 exact val
set_option maxHeartbeats 180000 in
theorem kWf (data:A.TerminalData B r) (input:NativeInputs A r)
   (cut pole T₀:K[X]) (hs:um0 data cut pole T₀)
   (j:ℕ) (hj:9<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
   (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
   (f:EL) (df:xmE f≠0) (hf:rho data=f^((2:ℕ)^6)) (x:L) :
   let g:=ord x (ext (planeMap (A.secondG B)))
   let y:=ord x (ext (A.terminalY B))
   169*ord x (ext (planeMap cut))+106*ord x (ext (planeMap pole))<=
    53*ord x (ext A.terminalK)+53*(2*ord x (ext (A.terminalD B))+y)-106*y-
    10*(g-ord x (ext R))-53*g+63*ucY D x-
    212*udQ D x+53*(64*ord x (xmE f/f))+142*(if 0<g then y else 0):=by
 obtain ⟨kind,site⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=at_frame data input j 6 (by clear * - hj;omega) (.inl hj) J e Jn en gPow dPow f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=kZQ data input x
 have val:=Kca (j:=j) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (xmE f/f)) pr (hs x m kind site pr) hj
  ft node sh (ab data x df hf pr)
 dsimp only[NativeAlphaData.TerminalData.pointNumbers] at val
 exact val
set_option maxHeartbeats 180000 in
private theorem a7 (data:A.TerminalData B r) (x:L)
   {l:ℕ} {f:EL} (df:xmE f≠0) (hf:rho data=f^((2:ℕ)^l))
   {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m)) :
   let s:=data.pointNumbers x m
   0<s.secondNumerator->s.crossPolynomial<s.secondNumerator →
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) →
    ord x f=0/\ord x (f+1)-ord x (f+1)%2<=ord x (xmE f/f)/\
     min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
       (2*s.terminalDenominator+s.finalSource)) s.logSecond<=(2:ℤ)^l*ord x (f+1):=by
 intro s gp cg lf
 have hz:=pr.coprime_second.resolve_left (ne_of_gt gp)
 have hS:0<s.logSecond:=by
  unfold TerminalPointNumbers.logSecond
  exact sub_pos.mpr (lt_of_lt_of_le cg (le_add_of_nonneg_right pr.first_denominator_nonneg))
 have fn:f≠0:=by intro hn;exact rho_ne data (by rw[hf,hn,zero_pow (by positivity)])
 obtain ⟨un,plus,pm⟩:=a8 data x df (l:=l) hf pr hz lf hS
 refine ⟨un,a9 x fn df plus un,?_⟩
 simpa only [Nat.cast_pow,Nat.cast_ofNat] using pm
set_option maxHeartbeats 180000 in
theorem utD (data:A.TerminalData B r) (input:NativeInputs A r)
   (cut pole T₀:K[X]) (hs:um0 data cut pole T₀)
   (j l:ℕ) (rate:ueU) (paid:rate.Good j l) (hl:1<=l) (hj:l+3<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
   (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
   (f:EL) (df:xmE f≠0) (hf:rho data=f^((2:ℕ)^l)) (x:L) :
   let g:=ord x (ext (planeMap (A.secondG B)))
   let y:=ord x (ext (A.terminalY B))
   rate.due (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole)))<=
   rate.value (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+y) y
    (g-ord x (ext R)) g (ucY D x) (udQ D x)
    ((2:ℤ)^l*ord x (xmE f/f)):=by
 obtain ⟨kind,site⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=at_frame data input j l (by clear * - hj;omega) (.inl hj) J e Jn en gPow dPow f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=kZQ data input x
 have val:=K1Q (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (xmE f/f)) rate paid hl pr (hs x m kind site pr) hj
  ft node sh (a7 data x df hf pr)
 dsimp only[NativeAlphaData.TerminalData.pointNumbers] at val
 exact val
set_option maxHeartbeats 600000 in
theorem urc (data:A.TerminalData B r) (input:NativeInputs A r)
   (cut pole T₀:K[X]) (hs:um0 data cut pole T₀)
   (j l:ℕ) (rate:ueU) (price:ℤ) (paid:rate.Good72 price j l) (hl:1<=l) (hj:l+3<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
   (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
   (f:EL) (df:xmE f≠0) (hf:rho data=f^((2:ℕ)^l)) (x:L) :
   let g:=ord x (ext (planeMap (A.secondG B)))
   let y:=ord x (ext (A.terminalY B))
   rate.due (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole)))<=
   rate.value (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+y) y
    (g-ord x (ext R)) g (ucY D x) (udQ D x)
    ((2:ℤ)^l*ord x (xmE f/f))+price*(uhB D cut pole x:ℤ):=by
 obtain ⟨kind,site⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=at_frame data input j l (by clear * - hj;omega) (.inl hj) J e Jn en gPow dPow f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=kZQ data input x
 have floor:=data.u7y input.p2 input.q2 input.r2 cut pole x site pr
 have val:=K1R (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (xmE f/f)) rate price paid hl pr (hs x m kind site pr) (Int.natCast_nonneg _) floor hj
  ft node sh (a7 data x df hf pr)
 dsimp only[NativeAlphaData.TerminalData.pointNumbers] at val
 exact val
set_option maxHeartbeats 2000000 in
theorem kVP (data:A.TerminalData B r) (input:NativeInputs A r)
   (cut pole T₀:K[X]) (hs:um0 data cut pole T₀)
   (j l:ℕ) (rate:ueU) (price extra:ℤ) (paid:rate.Good75 price extra j l) (hl:1<=l) (hj:l+3<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
   (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
   (f:EL) (df:xmE f≠0) (hf:rho data=f^((2:ℕ)^l)) (x:L) :
   let g:=ord x (ext (planeMap (A.secondG B)))
   let y:=ord x (ext (A.terminalY B))
   rate.due (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole)))<=
   rate.value (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+y) y
    (g-ord x (ext R)) g (ucY D x) (udQ D x)
    ((2:ℤ)^l*ord x (xmE f/f))+price*(uhB D cut pole x:ℤ)+extra*ord x (ext (planeMap pole)):=by
 obtain ⟨kind,site⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=at_frame data input j l (by clear * - hj;omega) (.inl hj) J e Jn en gPow dPow f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=kZQ data input x
 have floor:=data.u7y input.p2 input.q2 input.r2 cut pole x site pr
 have val:=K1P (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (xmE f/f)) rate price extra paid hl pr (hs x m kind site pr) (Int.natCast_nonneg _) floor (by
   intro c0 p0
   have direct:=data.uso input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
    input.norm input.width input.cap input.primitive x site cut pole pr
   have ticket:=data.utH input.p2 input.q2 input.r2 cut pole x site pr input.bn input.qn direct
   rw[c0,p0] at ticket
   exact data.bonus75 input.p2 input.q2 input.r2 cut pole x site pr input.bn input.qn c0 p0 (up7.free pr ticket)) hj
  ft node sh (a7 data x df hf pr)
 dsimp only[NativeAlphaData.TerminalData.pointNumbers] at val
 exact val
set_option maxHeartbeats 300000 in
theorem kWg (data:A.TerminalData B r) (input:NativeInputs A r)
   (cut pole T₀:K[X]) (hs:um0 data cut pole T₀)
   (j l:ℕ) (rate:EdgeRate70) (price:ℤ) (paid:rate.Good72 price ((2:ℤ)^l)) (hl:2<=l) (hj:l+2=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
   (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
   (f:EL) (df:xmE f≠0) (hf:rho data=f^((2:ℕ)^l)) (x:L) {c ex:ℤ}
   (bonus:EdgeBonus70 ((2:ℤ)^l) (ord x (ext (planeMap (A.secondG B))))
    (ord x (ext (planeMap B.den))) (ord x f) (ord x (f+1)) (ord x (xmE f/f)) c ex) :
   let g:=ord x (ext (planeMap (A.secondG B)))
   let y:=ord x (ext (A.terminalY B))
   rate.due (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole)))<=
   rate.value (ucY D x) (udQ D x)
     (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+y) y
     g c ex
     ((2:ℤ)^l*ord x (xmE f/f))+price*(uhB D cut pole x:ℤ):=by
 obtain ⟨kind,site⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=flex_frame true data input j l (by omega) (by omega) (fun _ => by omega) J e Jn en gPow dPow f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=kZQ data input x
 have floor:=data.u7y input.p2 input.q2 input.r2 cut pole x site pr
 have val:=Kc9 (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (xmE f/f)) rate price paid hl pr (hs x m kind site pr) (Int.natCast_nonneg _) floor hj
  ft bonus node sh (a7 data x df hf pr)
 dsimp only[NativeAlphaData.TerminalData.pointNumbers] at val
 exact val
set_option maxHeartbeats 600000 in
theorem kWh (data:A.TerminalData B r) (input:NativeInputs A r)
   (cut pole T₀:K[X]) (hs:um0 data cut pole T₀)
   (j l:ℕ) (rate:EdgeRate70) (paid:rate.Good ((2:ℤ)^l)) (hl:2<=l) (hj:l+2=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
   (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
   (f:EL) (df:xmE f≠0) (hf:rho data=f^((2:ℕ)^l)) (x:L) {c ex:ℤ}
   (bonus:EdgeBonus70 ((2:ℤ)^l) (ord x (ext (planeMap (A.secondG B))))
    (ord x (ext (planeMap B.den))) (ord x f) (ord x (f+1)) (ord x (xmE f/f)) c ex) :
   let g:=ord x (ext (planeMap (A.secondG B)))
   let y:=ord x (ext (A.terminalY B))
   rate.due (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole)))<=
   rate.value (ucY D x) (udQ D x)
     (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+y) y
     g c ex
     ((2:ℤ)^l*ord x (xmE f/f)):=by
 obtain ⟨kind,site⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=flex_frame true data input j l (by omega) (by omega) (fun _ => by omega) J e Jn en gPow dPow f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=kZQ data input x
 have val:=Kc8 (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (xmE f/f)) rate paid hl pr (hs x m kind site pr) hj
  ft bonus node sh (a7 data x df hf pr)
 dsimp only[NativeAlphaData.TerminalData.pointNumbers] at val
 exact val
end
end ProximityPrize.SubmissionBinaryLower.T60
