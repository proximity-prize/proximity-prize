import ProximityPrize.SubmissionBinaryLower.Res53
import ProximityPrize.SubmissionBinaryLower.TFrame70
import ProximityPrize.SubmissionBinaryLower.TEdgePoint70
import ProximityPrize.SubmissionBinaryLower.TShiftPoint70
import ProximityPrize.SubmissionBinaryLower.TLongCaps68
set_option Elab.async false
set_option linter.all false
section _Merged_TMovePoint69
set_option maxHeartbeats 1500000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ
theorem uCYo {kind:TerminalSiteKind} {s:TerminalPointNumbers} {j:ℕ} {db dp dt b u n D:ℤ}
  (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
  (fj:9<=j) (ft:Frame j 6 kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (node:s.secondNumerator=0 -> (kind.lowAllowance=1 \/ kind.threeCredit=1) -> s.finalSource=0)
  (sharp:s.secondNumerator=0 -> 2*s.terminalDenominator+s.finalSource=1 ->
    s.secondNumerator-s.firstDirection=1 -> s.determinantRoot<=1)
  (near:0<s.secondNumerator -> s.crossPolynomial<s.secondNumerator ->
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) ->
    u=0 /\ n-n%2<=D /\ min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.logSecond<=64*n) :
  169*db+106*dp<=53*s.determinantRoot+53*(2*s.terminalDenominator+s.finalSource)-106*s.finalSource-
    10*(s.secondNumerator-s.firstDirection)-53*s.secondNumerator+63*kind.lowAllowance-
    212*kind.threeCredit+53*(64*D)+142*(if 0<s.secondNumerator then s.finalSource else 0):=by
 have gd:(2:ℤ)^9∣s.secondNumerator:=(pow_dvd_pow _ fj).trans ft.gd
 have zd:(2:ℤ)^9∣s.secondDenominator:=(pow_dvd_pow _ fj).trans ft.zd
 have ord:64*u=s.secondDenominator+s.determinantRoot-(2*s.terminalDenominator+s.finalSource)+
    (s.secondNumerator-s.firstDirection):=ft.ord
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .have p:=uAvy node sharp ft (by omega) (by decide) fj (by decide) rfl
  norm_num at p ⊢
  exact p
 .obtain ⟨k,r,w,e⟩:=raw.paid pr
  have hu:u%2=0:=by clear * - ord k r w zd;omega
  have hd:=ft.lo
  rw[raw.noG,e,raw.three,raw.low]
  clear * - hu hd k r w e raw
  have :=raw.noG
  split_ifs <;> omega
 have ss:=raw.normalize pr
 have cop:0<s.secondNumerator -> s.secondDenominator=0:=by
  intro h
  exact pr.coprime_second.resolve_left (by omega)
 have so:=raw.so pr 0 (by cases kind <;>decide) (by simp)
 have cc:0<=kind.lowAllowance:=by cases kind <;>decide
 have hp:=uCYq (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) gd zd
   pr.second_numerator_nonneg pr.second_denominator_nonneg cop pr.first_denominator_nonneg
   (by clear * - ord;omega) ft.lo
 have h:=hp (by
   intro gp cg lf
   have hn:=near gp cg (by clear * - lf;omega)
   unfold TerminalPointNumbers.logSecond at hn
   clear * - hn
   omega)
 rw[raw.three]
 have pos:=raw.pos
 clear * - h pos
 omega
theorem uCYp {kind:TerminalSiteKind} {s:TerminalPointNumbers} {j:ℕ} {db dp dt b u n D:ℤ}
  (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
  {cash:ℤ} (posCash:0<=cash) (ticket:up7 kind s db dp cash)
  (fj:9<=j) (ft:Frame j 6 kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (node:s.secondNumerator=0 -> (kind.lowAllowance=1 \/ kind.threeCredit=1) -> s.finalSource=0)
  (sharp:s.secondNumerator=0 -> 2*s.terminalDenominator+s.finalSource=1 ->
    s.secondNumerator-s.firstDirection=1 -> s.determinantRoot<=1)
  (near:0<s.secondNumerator -> s.crossPolynomial<s.secondNumerator ->
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) ->
    u=0 /\ n-n%2<=D /\ min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.logSecond<=64*n) :
  166*db+104*dp<=52*s.determinantRoot+52*(2*s.terminalDenominator+s.finalSource)-104*s.finalSource-
    10*(s.secondNumerator-s.firstDirection)-52*s.secondNumerator+92*kind.lowAllowance-
    208*kind.threeCredit+52*(64*D)+320*(if 0<s.secondNumerator then s.finalSource else 0)+cash:=by
 have gd:(2:ℤ)^9∣s.secondNumerator:=(pow_dvd_pow _ fj).trans ft.gd
 have zd:(2:ℤ)^9∣s.secondDenominator:=(pow_dvd_pow _ fj).trans ft.zd
 have ord:64*u=s.secondDenominator+s.determinantRoot-(2*s.terminalDenominator+s.finalSource)+
    (s.secondNumerator-s.firstDirection):=ft.ord
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .have p:=uAvz node sharp ft (by omega) (by decide) fj (by decide) rfl posCash (up7.free pr ticket).floor
  norm_num at p ⊢
  exact p
 .obtain ⟨k,r,w,e⟩:=raw.paid pr
  have hu:u%2=0:=by clear * - ord k r w zd;omega
  have hd:=ft.lo
  rw[raw.noG,e,raw.three,raw.low]
  clear * - hu hd k r w e raw posCash
  have :=raw.noG
  split_ifs <;> omega
 have ss:=raw.normalize pr
 have cop:0<s.secondNumerator -> s.secondDenominator=0:=by
  intro h
  exact pr.coprime_second.resolve_left (by omega)
 have so:=raw.so pr 0 (by cases kind <;>decide) (by simp)
 have cc:0<=kind.lowAllowance:=by cases kind <;>decide
 have hp:=uCYr (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) gd zd
   pr.second_numerator_nonneg pr.second_denominator_nonneg cop pr.first_denominator_nonneg
   (by clear * - ord;omega) ft.lo
 have h:=hp (by
   intro gp cg lf
   have hn:=near gp cg (by clear * - lf;omega)
   unfold TerminalPointNumbers.logSecond at hn
   clear * - hn
   omega) posCash (up7.fixed pr raw ticket).floor
 rw[raw.three]
 have pos:=raw.pos
 clear * - h pos
 omega
end ProximityPrize.SubmissionBinaryLower.T60
end _Merged_TMovePoint69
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
private theorem uA8R {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
  (x:F) {B:FractionRing F[X]} (Bn:B≠0) (dB:rationalDerivative B≠0)
  (ne:B+1≠0) (unit:ord x B=0) :
  ord x (B+1)-ord x (B+1) % 2<=ord x (rationalDerivative B/B):=by
 have d:rationalDerivative (B+1)=rationalDerivative B:=by
  rw[ufR,<- map_one (algebraMap F[X] (FractionRing F[X])),
   ufU,derivative_one,map_zero,add_zero]
 rw[ord_div x dB Bn,unit,sub_zero,<- d]
 have lo:=ugV x ne (d.symm ▸ dB)
 omega
private theorem uAlL (data:A.TerminalData B r) (x:L) {f:EL}
  (df:rationalDerivative f≠0) {l:ℕ} (hf:rho data=f^(2^l))
  {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
  (hz:(data.pointNumbers x m).secondDenominator=0)
  (hF:0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
   ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
   (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
  (hS:0<(data.pointNumbers x m).logSecond) :
  let n:=data.pointNumbers x m
  ord x f=0/\f+1≠0 /\
   min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-
     (2*n.terminalDenominator+n.finalSource)) n.logSecond <=
    ((2^l:ℕ):ℤ)*ord x (f+1):=by
 let n:=data.pointNumbers x m
 have h1:f+1≠0:=by
  intro h
  have e:f=1:=(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  apply df
  rw[e,<- map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero]
 have hp:rho data+1=(f+1)^(2^l):=by rw[hf,add_pow_char_pow _ _ 2 l,one_pow]
 have ea:ext (rhoErrorA data)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (plane_ne B.den_ne)
   (mul_ne_zero (pow_ne_zero _ (plane_ne (C_ne_zero.mpr A.gamma_ne))) (plane_ne D.ucc)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.ulL B)))
 have eb:ext (rhoErrorB A B)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (plane_ne data.secondG_ne) (plane_ne A.layer.den_ne)) data.terminalCross_ne)
 have es:ext (rhoErrorA data)+ext (rhoErrorB A B)≠0:=by
  rw[<- uwA data,hp]
  exact pow_ne_zero _ h1
 have hm:=ulG x ea eb es
 rw[<- uwA data,hp,ord_pow x h1] at hm
 have ⟨oa,ob⟩:=u2r data x
 change ord x (ext (rhoErrorA data))=n.secondDenominator+n.leading+
  2*(n.secondNumerator-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource at oa
 change ord x (ext (rhoErrorB A B))=n.logSecond at ob
 have oa':ord x (ext (rhoErrorA data))=n.leading+2*n.secondNumerator-
   (n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource):=by
  linarith only[oa,hz,pr.V_eq,pr.S_eq,pr.det_eq]
 rw[oa',ob] at hm
 have hn:0<ord x (f+1):=by
  have hmin:=lt_min hF hS
  have hpos:(0:ℤ)<((2^l:ℕ):ℤ):=by positivity
  by_contra! he
  exact (not_le_of_gt hmin) (hm.trans (mul_nonpos_of_nonneg_of_nonpos hpos.le he))
 have eq:(1:EL)+(f+1)=f:=by
  rw[add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have hunit:=uiJ x (one_ne_zero:(1:EL)≠0) h1 (by simpa only [ord_one] using hn)
 rw[eq,ord_one] at hunit
 exact ⟨hunit.2,h1,hm⟩
theorem uAk2 (data:A.TerminalData B r) (x:L)
    {f:EL} (df:rationalDerivative f≠0) (hf:rho data=f^((2:ℕ)^0))
    {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m)) :
    let s:=data.pointNumbers x m
    let i:=kind.lowAllowance
    let r:=2*s.terminalDenominator+s.finalSource
    let g:=s.secondNumerator
    let w:=g-s.firstDirection
    let n:=ord x (f+1)
    ∀ c:ℤ, 4*c<=s.leading -> 2*c<=s.middle+i ->
    0<g -> r+i<2*g+3*c -> w+r<s.leading+2*g ->
     ord x f=0 /\ 0<n /\ (s.leading+2*g-w-r<=n \/ 2*g+3*c-r-i<=2*n):=by
 intro s i r g w n c ca cb gp sr sf
 have fc:3*c<=s.firstCoefficient+i:=by
  have a:=pr.first_factor
  have b:=pr.first_source_simple
  change s.leading+s.middle=2*s.firstCoefficient+s.initialSource at a
  change s.initialSource=0\/s.initialSource=1 at b
  have ip:0 <= i:=by change 0 <= kind.lowAllowance;cases kind <;> decide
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
 obtain ⟨un,_,pm⟩:=uAlL data x df (l:=0) hf pr hz lf lg
 change min (s.leading+2*g-w-r) s.logSecond <= ((2^0:ℕ):ℤ)*n at pm
 norm_num at pm
 refine ⟨un,?_⟩
 clear * - lf lg pm ls
 omega
set_option maxHeartbeats 180000 in
private theorem uA9z (data:A.TerminalData B r) (x:L)
    {f:EL} (df:rationalDerivative f≠0) (hf:rho data=f^((2:ℕ)^6))
    {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m)) :
    let s:=data.pointNumbers x m
    0<s.secondNumerator -> s.crossPolynomial<s.secondNumerator ->
      0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
        (2*s.terminalDenominator+s.finalSource) ->
      ord x f=0 /\ ord x (f+1)-ord x (f+1)%2<=ord x (rationalDerivative f/f) /\
       min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
          (2*s.terminalDenominator+s.finalSource)) s.logSecond<=64*ord x (f+1):=by
 intro s gp cg lf
 have hz:=pr.coprime_second.resolve_left (ne_of_gt gp)
 have hS:0<s.logSecond:=by
  unfold TerminalPointNumbers.logSecond
  exact sub_pos.mpr (lt_of_lt_of_le cg (le_add_of_nonneg_right pr.first_denominator_nonneg))
 have fn:f≠0:=by intro hn; exact rho_ne data (by rw[hf,hn,zero_pow (by decide)])
 obtain ⟨un,plus,pm⟩:=uAlL data x df (l:=6) hf pr hz lf hS
 exact ⟨un,uA8R x fn df plus un,pm⟩
set_option maxHeartbeats 600000 in
theorem uCYl (data:A.TerminalData B r) (input:NativeInputs A r)
    (cut pole T₀:K[X]) (hs:um0 data cut pole T₀)
    (j:ℕ) (hj:9<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
    (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
    (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^((2:ℕ)^6)) (x:L) :
    let g:=ord x (ext (planeMap (A.secondG B)))
    let y:=ord x (ext (A.terminalY B))
    166*ord x (ext (planeMap cut))+104*ord x (ext (planeMap pole))<=
      52*ord x (ext A.terminalK)+52*(2*ord x (ext (A.terminalD B))+y)-104*y-
      10*(g-ord x (ext R))-52*g+92*ucY D x-
      208*udQ D x+52*(64*ord x (rationalDerivative f/f))+320*(if 0<g then y else 0)+(uhB D cut pole x:ℤ):=by
 obtain ⟨kind,site⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=at_frame data input j 6 (by clear * - hj;omega) (.inl hj) J e Jn en gPow dPow f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=uAB1 data input x
 have direct:=data.uso input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
  input.norm input.width input.cap input.primitive x site cut pole pr
 have ticket:=data.utH input.p2 input.q2 input.r2 cut pole x site pr input.bn input.qn direct
 have val:=uCYp (j:=j) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f/f)) pr (hs x m kind site pr) (Int.natCast_nonneg _) ticket hj
  ft node sh (uA9z data x df hf pr)
 dsimp only[NativeAlphaData.TerminalData.pointNumbers] at val
 exact val
set_option maxHeartbeats 180000 in
theorem uCYk (data:A.TerminalData B r) (input:NativeInputs A r)
    (cut pole T₀:K[X]) (hs:um0 data cut pole T₀)
    (j:ℕ) (hj:9<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
    (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
    (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^((2:ℕ)^6)) (x:L) :
    let g:=ord x (ext (planeMap (A.secondG B)))
    let y:=ord x (ext (A.terminalY B))
    169*ord x (ext (planeMap cut))+106*ord x (ext (planeMap pole))<=
      53*ord x (ext A.terminalK)+53*(2*ord x (ext (A.terminalD B))+y)-106*y-
      10*(g-ord x (ext R))-53*g+63*ucY D x-
      212*udQ D x+53*(64*ord x (rationalDerivative f/f))+142*(if 0<g then y else 0):=by
 obtain ⟨kind,site⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=at_frame data input j 6 (by clear * - hj;omega) (.inl hj) J e Jn en gPow dPow f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=uAB1 data input x
 have val:=uCYo (j:=j) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f/f)) pr (hs x m kind site pr) hj
  ft node sh (uA9z data x df hf pr)
 dsimp only[NativeAlphaData.TerminalData.pointNumbers] at val
 exact val
set_option maxHeartbeats 180000 in
private theorem uAVk (data:A.TerminalData B r) (x:L)
    {l:ℕ} {f:EL} (df:rationalDerivative f≠0) (hf:rho data=f^((2:ℕ)^l))
    {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m)) :
    let s:=data.pointNumbers x m
    0<s.secondNumerator -> s.crossPolynomial<s.secondNumerator ->
      0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
        (2*s.terminalDenominator+s.finalSource) ->
      ord x f=0 /\ ord x (f+1)-ord x (f+1)%2<=ord x (rationalDerivative f/f) /\
       min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
          (2*s.terminalDenominator+s.finalSource)) s.logSecond<=(2:ℤ)^l*ord x (f+1):=by
 intro s gp cg lf
 have hz:=pr.coprime_second.resolve_left (ne_of_gt gp)
 have hS:0<s.logSecond:=by
  unfold TerminalPointNumbers.logSecond
  exact sub_pos.mpr (lt_of_lt_of_le cg (le_add_of_nonneg_right pr.first_denominator_nonneg))
 have fn:f≠0:=by intro hn; exact rho_ne data (by rw[hf,hn,zero_pow (by positivity)])
 obtain ⟨un,plus,pm⟩:=uAlL data x df (l:=l) hf pr hz lf hS
 refine ⟨un,uA8R x fn df plus un,?_⟩
 simpa only [Nat.cast_pow,Nat.cast_ofNat] using pm
set_option maxHeartbeats 180000 in
theorem utD (data:A.TerminalData B r) (input:NativeInputs A r)
    (cut pole T₀:K[X]) (hs:um0 data cut pole T₀)
    (j l:ℕ) (rate:ueU) (paid:rate.Good j l) (hl:1<=l) (hj:l+3<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
    (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
    (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^((2:ℕ)^l)) (x:L) :
    let g:=ord x (ext (planeMap (A.secondG B)))
    let y:=ord x (ext (A.terminalY B))
    rate.due (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole))) <=
    rate.value (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+y) y
      (g-ord x (ext R)) g (ucY D x) (udQ D x)
      ((2:ℤ)^l*ord x (rationalDerivative f/f)):=by
 obtain ⟨kind,site⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=at_frame data input j l (by clear * - hj;omega) (.inl hj) J e Jn en gPow dPow f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=uAB1 data input x
 have val:=uDLo (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f/f)) rate paid hl pr (hs x m kind site pr) hj
  ft node sh (uAVk data x df hf pr)
 dsimp only[NativeAlphaData.TerminalData.pointNumbers] at val
 exact val
open ugh
private def Rare75 (kind:TerminalSiteKind) (s:TerminalPointNumbers) (cash:ℤ):Prop:=
 kind.isNode=1 -> kind.lowAllowance=0 -> kind.threeCredit=0 ->
 s.middle=0 -> s.leading=1 -> s.determinantRoot=2 ->
 s.secondNumerator-s.firstDirection=0 -> s.finalSource=0 ->
 uct.Limits s kind.isNode 3 -> 4<=cash
set_option maxHeartbeats 1500000 in
private theorem rare75 (data:A.TerminalData B r) (input:NativeInputs A r)
 (cut pole:K[X]) {x:L} {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
 {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
 (c:rootMultiplicity x (cut.map (algebraMap K L))=0)
 (t:rootMultiplicity x (pole.map (algebraMap K L))=0):
 Rare75 kind (data.pointNumbers x m) (uhB D cut pole x):=by
 let n:=data.pointNumbers x m
 intro hn hi hv hm ha hk hw he lm
 have v:=uct.valid data input.bn input.qn input.p2 input.q2 atSite pr (O:=3)
   (by rw[hn,hi,hv];decide) (by simpa using lm)
 obtain ⟨me,al,_⟩:=atSite.site_values
 have av:ord x (ext (planeMap (D.gj 2)))=1:=ha
 have bv:ord x (ext (planeMap (D.gj 1)))=1:=by
  have eq:ord x (ext (planeMap (D.gj 1)))=n.middle+kind.isNode:=by
   rw[<-me];exact (sub_add_cancel _ _).symm
  rw[eq,show n.middle=0 from hm,hn,zero_add]
 have ro:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order input.p2 input.q2 input.r2 x
 have sv:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=pr.S_eq
 have dm:n.determinant=2*n.determinantRoot:=pr.det_eq
 rw[me,hn,sv,dm,ucj] at ro
 rw[ucj] at me av bv
 change n.determinantRoot=2 at hk
 change n.leading=1 at ha
 change n.secondNumerator-n.firstDirection=0 at hw
 change n.finalSource=0 at he
 have rr:(D.ResY.map (algebraMap K L)).rootMultiplicity x=28:=by clear * - ro ha he hw hk;omega
 have br:((D.gj 1).map (algebraMap K L)).rootMultiplicity x=1:=by exact_mod_cast bv
 have ar:((D.gj 2).map (algebraMap K L)).rootMultiplicity x=1:=by exact_mod_cast av
 have nr:((Ndom.map (algebraMap K L)).rootMultiplicity x)=1:=by omega
 have bound : 4<=uct.cash D x 28 45:=by
  have ex:∃u,uct.Valid D x u:=⟨3,v⟩
  have lo:=Nat.find_min' ex v
  rw[uct.cash,uct.credit75,br,if_pos (by decide),uct.amount,uct.light,dif_pos ex,ar,br]
  split_ifs <;> omega
 apply Int.ofNat_le.mpr
 unfold uhB
 rw[c,t,al,hi,nr,rr,ite_eq_left (show (0:ℕ)=0/\(0:ℕ)=0 from ⟨rfl,rfl⟩)]
 exact le_trans bound (le_trans (le_max_right _ _) (le_max_right _ _))
set_option maxHeartbeats 1200000 in
private theorem meter75 {kind : TerminalSiteKind} {s : TerminalPointNumbers} {cash : ℤ}
    (pr : TerminalPointRows kind s) (hit : uct.Meter kind s cash)
    (rare : Rare75 kind s cash)
    (ki : 2 <= s.determinantRoot) (zr : 2*s.terminalDenominator+s.finalSource = 0)
    (zw : s.secondNumerator-s.firstDirection = 0) (zg : s.secondNumerator = 0)
    (zi : kind.lowAllowance = 0) (zv : kind.threeCredit = 0) :
    max 4 (20*s.determinantRoot-43) <= cash := by
 have st : 0 <= kind.isNode /\ kind.isNode <= 1 := by cases kind <;> decide
 have zz : 0 <= s.leading /\ 0 <= s.middle /\ s.leading + s.middle <= 1 /\ s.firstCoefficient = 0 /\
     s.crossPolynomial = 0 /\ s.finalSource = 0 /\ s.terminalDenominator = 0 := by
  have hleading_nonneg := pr.leading_nonneg
  have hmiddle_lower := pr.middle_lower
  have huiX := pr.uiX
  have hcross_polynomial_nonneg := pr.cross_polynomial_nonneg
  have hfirst_source_simple := pr.first_source_simple
  have hsecond_source_simple := pr.second_source_simple
  have hfirst_factor := pr.first_factor
  have hsecond_factor := pr.second_factor
  have hD_eq := pr.D_eq
  clear * - zr zi hleading_nonneg hmiddle_lower huiX hcross_polynomial_nonneg hfirst_source_simple hsecond_source_simple hfirst_factor hsecond_factor hD_eq
  rcases hfirst_source_simple with hu|hu <;> rcases hsecond_source_simple with hy|hy <;>
   refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
 have wq : s.wronskianOrder = 2*s.leading := by
  have h1 := pr.wronskian
  have h2 := pr.polar_eq
  have h3 := pr.polar_triangle
  have h4 := pr.w_eq
  have h5 := pr.phi_eq
  have h6 := pr.first_numerator_nonneg
  have h7 := pr.shift_triangle
  clear * - h1 h2 h3 h4 h5 h6 h7 zg zw zz ki
  omega
 have lm : uct.Limits s kind.isNode (1+2*kind.isNode) := by
  unfold uct.Limits
  dsimp only
  clear * - wq st zz zg zw
  omega
 have b := (hit _ lm (by clear * - st zi zv; omega)).1
 have strong:20*s.determinantRoot-43<=cash:=by
  clear * - b st zi zv zz zw
  split_ifs at b <;> omega
 apply max_le _ strong
 by_cases ok : kind.isNode=1 /\ s.leading=1 /\ s.determinantRoot=2
 .obtain ⟨hn,ha,hk⟩:=ok
  apply rare hn zi zv (by omega) ha hk zw (by omega)
  rwa [show 1+2*kind.isNode=3 by omega] at lm
 clear * - b st zz zi ki zw ok
 split_ifs at b <;> omega
namespace ueU
def Good75 (a:ueU) (p:ℤ) (j l:ℕ) : Prop :=
 0<=a.d /\ 0<=p /\ 4*p<=a.r+a.w /\
 ∀ {i b v k r e w g u z y n D:ℤ},
  Frame j l i b v k r e w g u z y n D ->
  (g=0 -> (i=1 \/ v=1) -> e=0) ->
  (g=0 -> r=1 -> w=1 -> k<=1) ->
  ∀ cash:ℤ, 0<=cash -> 8*k-4*w-34-31*i<=cash ->
  (2<=k -> r=0 -> w=0 -> g=0 -> i=0 -> v=0 -> max 4 (20*k-43)<=cash) ->
  0<=a.value k r e w g i v ((2:ℤ)^l*D)+p*cash
end ueU
theorem uDLp75 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {j l:ℕ} (q:ueU) (p:ℤ) (rate:q.Good75 p j l) (hl:1<=l) {db dp dt b u n D:ℤ}
  (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
  {cash:ℤ} (pos:0<=cash)
  (floor:8*(s.determinantRoot-2*db-dp)-4*(s.secondNumerator-s.firstDirection+db)-34-31*kind.lowAllowance<=cash)
  (credit:db=0 -> dp=0 -> uct.Meter kind s cash /\ Rare75 kind s cash)
  (poleCredit:db=0 -> 0<dp ->
    40*(s.determinantRoot-dp)-20*(s.secondNumerator-s.firstDirection)+
      5*s.leading+5*s.finalSource-4*dp-28-7*kind.lowAllowance<=cash)
  (fj:l+3<=j) (ft:Frame j l kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (node:s.secondNumerator=0 -> (kind.lowAllowance=1 \/ kind.threeCredit=1) -> s.finalSource=0)
  (sharp:s.secondNumerator=0 -> 2*s.terminalDenominator+s.finalSource=1 ->
    s.secondNumerator-s.firstDirection=1 -> s.determinantRoot<=1)
  (near:0<s.secondNumerator -> s.crossPolynomial<s.secondNumerator ->
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) ->
    u=0 /\ n-n%2<=D /\ min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.logSecond<=(2:ℤ)^l*n) :
  q.due db dp<=q.value s.determinantRoot (2*s.terminalDenominator+s.finalSource)
  s.finalSource (s.secondNumerator-s.firstDirection) s.secondNumerator kind.lowAllowance
  kind.threeCredit ((2:ℤ)^l*D)+p*(cash+2*dp):=by
 have ord:=ft.ord
 obtain ⟨hd,hp0,hp,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .simpa only[ueU.due,mul_zero,add_zero] using cost ft node sharp cash pos (by simpa using floor) (meter75 pr (credit rfl rfl).1 (credit rfl rfl).2)
 .obtain ⟨k,r,w,e⟩:=raw.paid pr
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
  unfold ueU.due ueU.value
  rw[raw.low,raw.three]
  have no:=raw.noG
  rw[if_neg (by omega : ¬ 0<s.secondNumerator)]
  have pos2 : 0 <= cash+2*s.leading := by have := pr.leading_nonneg; omega
  linear_combination mul_nonneg hp0 pos2+plus-q.k*k-q.r*r-q.w*w-q.e*e-q.g*no
 have ss:=raw.normalize pr
 have cop:0<s.secondNumerator -> s.secondDenominator=0:=by
  intro h
  exact pr.coprime_second.resolve_left (by omega)
 have so:=raw.so pr 0 (by cases kind <;>decide) (by simp)
 have cc:0<=kind.lowAllowance:=by cases kind <;>decide
 have fs:=uAW6 (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) ft.gd ft.zd
   pr.second_numerator_nonneg pr.second_denominator_nonneg cop pr.first_denominator_nonneg
   (by clear * - ord;omega) ft.lo
 obtain ⟨fr,ns,sh⟩:=fs (by
   intro gp cg lf
   have hn:=near gp cg (by clear * - lf;omega)
   unfold TerminalPointNumbers.logSecond at hn
   clear * - hn
   omega)
 have adj:0<=dt-dt%2:=by have :=raw.pos;omega
 have dtp:=raw.pos
 have bonus (hk:2<=s.determinantRoot-2*dt)
    (_hr:2*s.terminalDenominator+s.finalSource-3*dt+dt%2=0)
    (hw:s.secondNumerator-s.firstDirection-dt+dt%2=0)
    (_hg:s.secondNumerator=0) (hi:kind.lowAllowance=0) (_hv:(0:ℤ)=0) :
    max 4 (20*(s.determinantRoot-2*dt)-43)<=cash+2*(2*dt)+4*(dt-dt%2):=by
  have pc:=poleCredit rfl (by clear * - dtp; omega)
  have lead:=raw.a
  have source:=pr.second_source_simple
  apply max_le <;> clear * - pc lead source hk hw hi dtp <;> omega
 have h:=cost fr ns sh (cash+2*(2*dt)+4*(dt-dt%2))
   (by omega) (by clear * - floor dtp; omega) bonus
 have extra:=mul_nonneg (sub_nonneg.mpr hp) adj
 rw[raw.three]
 unfold ueU.value at h ⊢
 unfold ueU.due
 linear_combination h+extra
set_option maxHeartbeats 500000 in
private theorem poleCredit76 (data:A.TerminalData B r) (input:NativeInputs A r)
    (cut pole:K[X]) (x:L) {kind:TerminalSiteKind} {m:ℤ}
    (site:TerminalSiteAt D x kind)
    (pr:TerminalPointRows kind (data.pointNumbers x m))
    (hc:ord x (ext (planeMap cut))=0) (hp:0<ord x (ext (planeMap pole))) :
    let n:=data.pointNumbers x m
    let dp:=ord x (ext (planeMap pole))
    40*(n.determinantRoot-dp)-20*(n.secondNumerator-n.firstDirection)+
      5*n.leading+5*n.finalSource-4*dp-28-7*kind.lowAllowance<=(uhB D cut pole x:ℤ):=by
 let n:=data.pointNumbers x m
 let Rn:=(D.ResY.map (algebraMap K L)).rootMultiplicity x
 let dp:=(pole.map (algebraMap K L)).rootMultiplicity x
 rw[ucj] at hc hp
 have cutZero:(cut.map (algebraMap K L)).rootMultiplicity x=0:=by exact_mod_cast hc
 have polePos:0<dp:=by exact_mod_cast hp
 have mult:(Rn:ℤ)=11*kind.isNode+8*n.determinantRoot-
      4*(n.secondNumerator-n.firstDirection)+n.leading+n.finalSource:=by
  have ro:=data.resultant_order input.p2 input.q2 input.r2 x
  have node:=site.site_values.1
  have shift:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=pr.S_eq
  have det:n.determinant=2*n.determinantRoot:=pr.det_eq
  rw[node,ucj] at ro
  change (Rn:ℤ)=11*kind.isNode+n.leading+n.finalSource+4*n.resultantDirection at ro
  rw[shift,det] at ro
  linarith only[ro]
 have inon:0<=kind.lowAllowance:=by cases kind <;> decide
 have nodeNon:0<=kind.isNode:=by cases kind <;> decide
 have pay:(u02 Rn 0 dp kind.lowAllowance.toNat:ℤ)<=(uhB D cut pole x:ℤ):=by
  apply Int.ofNat_le.mpr
  unfold uhB
  rw[cutZero,site.site_values.2.1]
  have nonzero:(pole.map (algebraMap K L)).rootMultiplicity x≠0:=polePos.ne'
  rw[if_neg (fun h => nonzero h.2.1)]
  exact le_trans (le_max_left _ _) (le_max_right _ _)
 have cashFloor:5*(Rn:ℤ)-44*(dp:ℤ)-28-7*kind.lowAllowance<=
     (u02 Rn 0 dp kind.lowAllowance.toNat:ℤ):=by
  unfold u02
  rw[if_neg polePos.ne']
  have cap:=min_le_right (14*dp) 28
  omega
 dsimp only
 rw[ucj]
 linarith only[mult,pay,cashFloor,nodeNon]
set_option maxHeartbeats 600000 in
theorem urc75 (data:A.TerminalData B r) (input:NativeInputs A r)
    (cut pole T₀:K[X]) (hs:um0 data cut pole T₀)
    (j l:ℕ) (rate:ueU) (price:ℤ) (paid:rate.Good75 price j l) (hl:1<=l) (hj:l+3<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
    (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
    (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^((2:ℕ)^l)) (x:L) :
    let g:=ord x (ext (planeMap (A.secondG B)))
    let y:=ord x (ext (A.terminalY B))
    rate.due (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole))) <=
    rate.value (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+y) y
      (g-ord x (ext R)) g (ucY D x) (udQ D x)
      ((2:ℤ)^l*ord x (rationalDerivative f/f))+price*((uhB D cut pole x:ℤ)+2*ord x (ext (planeMap pole))):=by
 obtain ⟨kind,site⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=at_frame data input j l (by clear * - hj;omega) (.inl hj) J e Jn en gPow dPow f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=uAB1 data input x
 have floor:=data.u7y input.p2 input.q2 input.r2 cut pole x site pr
 have val:=uDLp75 (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f/f)) rate price paid hl pr (hs x m kind site pr) (Int.natCast_nonneg _) floor
  (by
   intro hc ht
   rw[ucj] at hc ht
   constructor
   .exact uct.income data input.bn input.qn input.p2 input.q2 input.r2 cut pole site pr
     (by exact_mod_cast hc) (by exact_mod_cast ht)
   .exact rare75 data input cut pole site pr (by exact_mod_cast hc) (by exact_mod_cast ht))
  (poleCredit76 data input cut pole x site pr) hj
  ft node sh (uAVk data x df hf pr)
 dsimp only[NativeAlphaData.TerminalData.pointNumbers] at val
 exact val
set_option maxHeartbeats 1800000 in
private theorem lowMeter9 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {cash:ℤ}
    (pr:TerminalPointRows kind s) (hit:uct.Meter kind s cash)
    (hk:6<=s.determinantRoot) (hr:2*s.terminalDenominator+s.finalSource=0)
    (hw:s.secondNumerator-s.firstDirection=1) (hg:s.secondNumerator=0)
    (hi:kind.lowAllowance=1) :
    20*s.determinantRoot-54<=cash:=by
 have hn:kind.isNode=1 /\ kind.threeCredit=0:=by
  cases kind <;> first | decide | contradiction
 have hu:s.firstCoefficient=0 /\ s.finalSource=0:=by
  have h1:=pr.uiX
  have h2:=pr.second_factor
  have h3:=pr.D_eq
  have h4:=pr.cross_polynomial_nonneg
  have h5:=pr.second_source_simple
  clear * - h1 h2 h3 h4 h5 hi hr
  omega
 have ha:0<=s.leading /\ -1<=s.middle /\ s.leading+s.middle<=1 /\ 0<=s.wronskianOrder:=by
  have h1:=pr.wronskian
  have h2:=pr.first_numerator_nonneg
  have h3:=pr.leading_nonneg
  have h4:=pr.middle_lower
  have h5:=pr.first_factor
  have h6:=pr.first_source_simple
  clear * - h1 h2 h3 h4 h5 h6 hu hi
  omega
 have lm:uct.Limits s kind.isNode 1:=by
  unfold uct.Limits
  dsimp only
  clear * - ha hu hn hg hw hr
  omega
 have pay:=(hit 1 lm (by clear * - hi hn;omega)).1
 clear * - pay ha hu hi hn hw
 split_ifs at pay <;> omega
namespace ueU
def GoodLow9 (a:ueU) (p:ℤ) (j l:ℕ) : Prop :=
 0<=a.d /\ 0<=p /\ 4*p<=a.r+a.w /\
 ∀ {i b v k r e w g u z y n D:ℤ},
  Frame j l i b v k r e w g u z y n D ->
  (g=0 -> (i=1 \/ v=1) -> e=0) ->
  (g=0 -> r=1 -> w=1 -> k<=1) ->
  ∀ cash:ℤ, 0<=cash -> 8*k-4*w-34-31*i<=cash ->
  (2<=k -> r=0 -> w=0 -> g=0 -> i=0 -> v=0 -> max 4 (20*k-43)<=cash) ->
  (6<=k -> r=0 -> w=1 -> g=0 -> i=1 -> 20*k-54<=cash) ->
  0<=a.value k r e w g i v ((2:ℤ)^l*D)+p*cash
end ueU
theorem lowPoint9 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {j l:ℕ} (q:ueU) (p:ℤ) (rate:q.GoodLow9 p j l) (hl:1<=l) {db dp dt b u n D:ℤ}
  (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
  {cash:ℤ} (pos:0<=cash)
  (floor:8*(s.determinantRoot-2*db-dp)-4*(s.secondNumerator-s.firstDirection+db)-34-31*kind.lowAllowance<=cash)
  (credit:db=0 -> dp=0 -> uct.Meter kind s cash /\ Rare75 kind s cash)
  (poleCredit:db=0 -> 0<dp ->
    40*(s.determinantRoot-dp)-20*(s.secondNumerator-s.firstDirection)+
      5*s.leading+5*s.finalSource-4*dp-28-7*kind.lowAllowance<=cash)
  (fj:l+3<=j) (ft:Frame j l kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (node:s.secondNumerator=0 -> (kind.lowAllowance=1 \/ kind.threeCredit=1) -> s.finalSource=0)
  (sharp:s.secondNumerator=0 -> 2*s.terminalDenominator+s.finalSource=1 ->
    s.secondNumerator-s.firstDirection=1 -> s.determinantRoot<=1)
  (near:0<s.secondNumerator -> s.crossPolynomial<s.secondNumerator ->
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) ->
    u=0 /\ n-n%2<=D /\ min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.logSecond<=(2:ℤ)^l*n) :
  q.due db dp<=q.value s.determinantRoot (2*s.terminalDenominator+s.finalSource)
  s.finalSource (s.secondNumerator-s.firstDirection) s.secondNumerator kind.lowAllowance
  kind.threeCredit ((2:ℤ)^l*D)+p*(cash+2*dp):=by
 have ord:=ft.ord
 obtain ⟨hd,hp0,hp,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .simpa only[ueU.due,mul_zero,add_zero] using cost ft node sharp cash pos (by simpa using floor) (meter75 pr (credit rfl rfl).1 (credit rfl rfl).2) (lowMeter9 pr (credit rfl rfl).1)
 .obtain ⟨k,r,w,e⟩:=raw.paid pr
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
  unfold ueU.due ueU.value
  rw[raw.low,raw.three]
  have no:=raw.noG
  rw[if_neg (by omega : ¬ 0<s.secondNumerator)]
  have pos2 : 0 <= cash+2*s.leading := by have := pr.leading_nonneg; omega
  linear_combination mul_nonneg hp0 pos2+plus-q.k*k-q.r*r-q.w*w-q.e*e-q.g*no
 have ss:=raw.normalize pr
 have cop:0<s.secondNumerator -> s.secondDenominator=0:=by
  intro h
  exact pr.coprime_second.resolve_left (by omega)
 have so:=raw.so pr 0 (by cases kind <;>decide) (by simp)
 have cc:0<=kind.lowAllowance:=by cases kind <;>decide
 have fs:=uAW6 (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) ft.gd ft.zd
   pr.second_numerator_nonneg pr.second_denominator_nonneg cop pr.first_denominator_nonneg
   (by clear * - ord;omega) ft.lo
 obtain ⟨fr,ns,sh⟩:=fs (by
   intro gp cg lf
   have hn:=near gp cg (by clear * - lf;omega)
   unfold TerminalPointNumbers.logSecond at hn
   clear * - hn
   omega)
 have adj:0<=dt-dt%2:=by have :=raw.pos;omega
 have dtp:=raw.pos
 have bonus (hk:2<=s.determinantRoot-2*dt)
    (_hr:2*s.terminalDenominator+s.finalSource-3*dt+dt%2=0)
    (hw:s.secondNumerator-s.firstDirection-dt+dt%2=0)
    (_hg:s.secondNumerator=0) (hi:kind.lowAllowance=0) (_hv:(0:ℤ)=0) :
    max 4 (20*(s.determinantRoot-2*dt)-43)<=cash+2*(2*dt)+4*(dt-dt%2):=by
  have pc:=poleCredit rfl (by clear * - dtp; omega)
  have lead:=raw.a
  have source:=pr.second_source_simple
  apply max_le <;> clear * - pc lead source hk hw hi dtp <;> omega
 have low9 (hk:6<=s.determinantRoot-2*dt)
    (_hr:2*s.terminalDenominator+s.finalSource-3*dt+dt%2=0)
    (hw:s.secondNumerator-s.firstDirection-dt+dt%2=1)
    (_hg:s.secondNumerator=0) (hi:kind.lowAllowance=1) :
    20*(s.determinantRoot-2*dt)-54<=cash+2*(2*dt)+4*(dt-dt%2):=by
  have pc:=poleCredit rfl (by clear * - dtp; omega)
  have lead:=raw.a
  have source:=pr.second_source_simple
  clear * - pc lead source hk hw hi dtp
  omega
 have h:=cost fr ns sh (cash+2*(2*dt)+4*(dt-dt%2))
   (by omega) (by clear * - floor dtp; omega) bonus low9
 have extra:=mul_nonneg (sub_nonneg.mpr hp) adj
 rw[raw.three]
 unfold ueU.value at h ⊢
 unfold ueU.due
 linear_combination h+extra
set_option maxHeartbeats 600000 in
theorem lowSum9 (data:A.TerminalData B r) (input:NativeInputs A r)
    (cut pole T₀:K[X]) (hs:um0 data cut pole T₀)
    (j l:ℕ) (rate:ueU) (price:ℤ) (paid:rate.GoodLow9 price j l) (hl:1<=l) (hj:l+3<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
    (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
    (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^((2:ℕ)^l)) (x:L) :
    let g:=ord x (ext (planeMap (A.secondG B)))
    let y:=ord x (ext (A.terminalY B))
    rate.due (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole))) <=
    rate.value (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+y) y
      (g-ord x (ext R)) g (ucY D x) (udQ D x)
      ((2:ℤ)^l*ord x (rationalDerivative f/f))+price*((uhB D cut pole x:ℤ)+2*ord x (ext (planeMap pole))):=by
 obtain ⟨kind,site⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=at_frame data input j l (by clear * - hj;omega) (.inl hj) J e Jn en gPow dPow f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=uAB1 data input x
 have floor:=data.u7y input.p2 input.q2 input.r2 cut pole x site pr
 have val:=lowPoint9 (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f/f)) rate price paid hl pr (hs x m kind site pr) (Int.natCast_nonneg _) floor
  (by
   intro hc ht
   rw[ucj] at hc ht
   constructor
   .exact uct.income data input.bn input.qn input.p2 input.q2 input.r2 cut pole site pr
     (by exact_mod_cast hc) (by exact_mod_cast ht)
   .exact rare75 data input cut pole site pr (by exact_mod_cast hc) (by exact_mod_cast ht))
  (poleCredit76 data input cut pole x site pr) hj
  ft node sh (uAVk data x df hf pr)
 dsimp only[NativeAlphaData.TerminalData.pointNumbers] at val
 exact val
set_option maxHeartbeats 600000 in
theorem urc (data:A.TerminalData B r) (input:NativeInputs A r)
    (cut pole T₀:K[X]) (hs:um0 data cut pole T₀)
    (j l:ℕ) (rate:ueU) (price:ℤ) (paid:rate.Good72 price j l) (hl:1<=l) (hj:l+3<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
    (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
    (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^((2:ℕ)^l)) (x:L) :
    let g:=ord x (ext (planeMap (A.secondG B)))
    let y:=ord x (ext (A.terminalY B))
    rate.due (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole))) <=
    rate.value (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+y) y
      (g-ord x (ext R)) g (ucY D x) (udQ D x)
      ((2:ℤ)^l*ord x (rationalDerivative f/f))+price*(uhB D cut pole x:ℤ):=by
 obtain ⟨kind,site⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=at_frame data input j l (by clear * - hj;omega) (.inl hj) J e Jn en gPow dPow f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=uAB1 data input x
 have floor:=data.u7y input.p2 input.q2 input.r2 cut pole x site pr
 have val:=uDLp (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f/f)) rate price paid hl pr (hs x m kind site pr) (Int.natCast_nonneg _) floor hj
  ft node sh (uAVk data x df hf pr)
 dsimp only[NativeAlphaData.TerminalData.pointNumbers] at val
 exact val
set_option maxHeartbeats 300000 in
theorem uCAJ (data:A.TerminalData B r) (input:NativeInputs A r)
    (cut pole T₀:K[X]) (hs:um0 data cut pole T₀)
    (j l:ℕ) (rate:EdgeRate70) (price:ℤ) (paid:rate.Good72 price ((2:ℤ)^l)) (hl:2<=l) (hj:l+2=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
    (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
    (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^((2:ℕ)^l)) (x:L) {c ex:ℤ}
    (bonus:EdgeBonus70 ((2:ℤ)^l) (ord x (ext (planeMap (A.secondG B))))
     (ord x (ext (planeMap B.den))) (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)) c ex) :
    let g:=ord x (ext (planeMap (A.secondG B)))
    let y:=ord x (ext (A.terminalY B))
    rate.due (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole))) <=
    rate.value (ucY D x) (udQ D x)
      (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+y) y
      g c ex
      ((2:ℤ)^l*ord x (rationalDerivative f/f))+price*(uhB D cut pole x:ℤ):=by
 obtain ⟨kind,site⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=flex_frame true data input j l (by omega) (by omega) (fun _ => by omega) J e Jn en gPow dPow f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=uAB1 data input x
 have floor:=data.u7y input.p2 input.q2 input.r2 cut pole x site pr
 have val:=uCAO (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f/f)) rate price paid hl pr (hs x m kind site pr) (Int.natCast_nonneg _) floor hj
  ft bonus node sh (uAVk data x df hf pr)
 dsimp only[NativeAlphaData.TerminalData.pointNumbers] at val
 exact val
set_option maxHeartbeats 2200000 in
theorem zeroMeter9 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {cash:ℤ}
 (pr:TerminalPointRows kind s) (hit:uct.Meter kind s cash)
 (zg:s.secondNumerator=0)
 (rn:0<=2*s.terminalDenominator+s.finalSource)
 (wi:s.secondNumerator-s.firstDirection<=2*s.terminalDenominator+s.finalSource+kind.lowAllowance):
 20*s.determinantRoot+10*(s.secondNumerator-s.firstDirection)-30*(2*s.terminalDenominator+s.finalSource)-60-46*kind.lowAllowance<=cash:=by
 have site:0<=kind.isNode /\ kind.isNode<=1 /\ 0<=kind.lowAllowance /\ kind.lowAllowance<=1 /\
     3*kind.isNode+kind.threeCredit-2*kind.lowAllowance<=4:=by cases kind <;> decide
 have mid:0<=s.leading /\ -kind.lowAllowance<=s.middle /\
    s.leading+s.middle<=2*(2*s.terminalDenominator+s.finalSource)+1 /\ 0<=s.finalSource /\ s.finalSource<=1:=by
  have f:=pr.first_factor
  have h:=pr.first_source_simple
  have a:=pr.leading_nonneg
  have m:=pr.middle_lower
  have e:=pr.second_source_simple
  have eq:=pr.second_factor
  have dx:=pr.D_eq
  have xx:=pr.cross_polynomial_nonneg
  clear * - f h a m e eq dx xx
  omega
 let O:=2*(2*s.terminalDenominator+s.finalSource)+4-2*(s.secondNumerator-s.firstDirection)+2*kind.lowAllowance
 have lm:uct.Limits s kind.isNode O:=by
  unfold uct.Limits
  dsimp only[O]
  have ow:=pr.wronskian
  have ux:=pr.uiX
  have nn:=pr.first_numerator_nonneg
  clear * - site mid wi rn zg ow ux nn
  refine ⟨?_,.inr ?_,?_,?_,?_⟩ <;> omega
 have c:3*kind.isNode+kind.threeCredit-2*kind.lowAllowance<=max 1 O:=by dsimp only[O];clear * - site wi;omega
 have hh:=(hit O lm c).1
 dsimp only[O] at hh
 clear * - hh site mid
 split_ifs at hh <;> omega
set_option maxHeartbeats 2000000 in
theorem edgePointG9 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {j l:ℕ} (q:EdgeRate70) (p wt:ℤ) (rate:q.GoodP9 p wt ((2:ℤ)^l)) (hl:2<=l) {db dp dt b u n D:ℤ}
  (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
  {fund:ℤ} (pos:0<=fund)
  (floor:8*(s.determinantRoot-2*db-dp)-4*(s.secondNumerator-s.firstDirection+db)-34-31*kind.lowAllowance<=fund)
  (credit:db=0 -> dp=0 -> uct.Meter kind s fund)
  (poleCredit:db=0 -> 0<dp ->
    40*(s.determinantRoot-dp)-20*(s.secondNumerator-s.firstDirection)+
      5*s.leading+5*s.finalSource-4*dp-28-7*kind.lowAllowance<=fund)
  (fj:l+2=j) (ft:Frame j l kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  {c x:ℤ} (bonus:EdgeBonus70 ((2:ℤ)^l) s.secondNumerator s.secondDenominator u n D c x)
  (node:s.secondNumerator=0  ->  (kind.lowAllowance=1 \/ kind.threeCredit=1)  ->  s.finalSource=0)
  (sharp:s.secondNumerator=0  ->  2*s.terminalDenominator+s.finalSource=1  ->
    s.secondNumerator-s.firstDirection=1  ->  s.determinantRoot<=1)
  (near:0<s.secondNumerator  ->  s.crossPolynomial<s.secondNumerator  ->
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)  ->
    u=0 /\ n-n%2<=D /\ min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.logSecond<=(2:ℤ)^l*n) :
  q.due db dp+wt*dt<=q.value kind.lowAllowance kind.threeCredit s.determinantRoot (2*s.terminalDenominator+s.finalSource)
  s.finalSource s.secondNumerator c x ((2:ℤ)^l*D)+p*fund:=by
 have local9:0<s.secondNumerator -> kind.lowAllowance<=s.finalSource:=by
  intro gp
  have low:kind.lowAllowance=0 \/ (kind.isNode=1 /\ kind.lowAllowance=1):=by cases kind <;> decide
  rcases low with h|⟨hn,hi⟩
  .have :=pr.second_source_simple;omega
  rw[pr.originY1 hn,if_pos gp,hi]
 have ord:=ft.ord
 obtain ⟨hp,hpn,hd,hx,hc,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .simpa only[EdgeRate70.due,mul_zero,add_zero] using cost (uATF fj hl ft node sharp bonus) local9 0 (.inl rfl) fund pos (by simpa using floor)
    (fun gz => zeroMeter9 pr (credit rfl rfl) gz ft.st.rn (by
     rcases ft.cases with part|part
     .exact part.2.1
     .have gp:=part.1;clear * - gp gz;omega))
 .obtain ⟨k,r,w,e⟩:=raw.paid pr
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
  unfold EdgeRate70.due EdgeRate70.value
  rw[raw.low,raw.three]
  have no:=raw.noG
  rw[if_neg (by omega : ¬ 0<s.secondNumerator)]
  have credit:=mul_nonneg hc bonus.cn
  have extra:=mul_nonneg hx (ft.zn.trans bonus.cov)
  linear_combination mul_nonneg hpn pos+plus+credit+extra-q.k*k-q.r*r-q.e*e-q.g*no
 have ss:=raw.normalize pr
 have cop:0<s.secondNumerator  ->  s.secondDenominator=0:=by
  intro h
  exact pr.coprime_second.resolve_left (by omega)
 have so:=raw.so pr 0 (by cases kind <;>decide) (by simp)
 have cc:0<=kind.lowAllowance:=by cases kind <;>decide
 have fs:=uAW6 (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) ft.gd ft.zd
   pr.second_numerator_nonneg pr.second_denominator_nonneg cop pr.first_denominator_nonneg
   (by clear * - ord;omega) ft.lo
 obtain ⟨fr,ns,sh⟩:=fs (by
   intro gp cg lf
   have hn:=near gp cg (by clear * - lf;omega)
   unfold TerminalPointNumbers.logSecond at hn
   clear * - hn
   omega)
 have adj:0<=dt-dt%2:=by have :=raw.pos;omega
 have pole9:dt%2=0 \/ (dt%2=1 /\ (0:ℤ)=0 /\ 3<=s.leading-4*dt+2*(dt%2) /\
    2-kind.lowAllowance<=2*s.terminalDenominator+s.finalSource-3*dt+dt%2 /\
    2+s.finalSource-2*kind.lowAllowance<=2*s.terminalDenominator+s.finalSource-3*dt+dt%2):=by
   have ha:=raw.a
   have hb:=raw.b
   have hf:=pr.first_factor
   have hs:=pr.first_source_simple
   have he:=pr.second_factor
   have hy:=pr.second_source_simple
   have hd:=pr.D_eq
   have hc:=pr.cross_polynomial_nonneg
   have hi:kind.lowAllowance<=1:=by cases kind <;>decide
   clear * - ha hb hf hs he hy hd hc hi cc
   omega
 have h:=cost (uATF fj hl fr ns sh bonus) local9 (dt%2) pole9 (fund+8*(dt-dt%2)) (by omega)
    (by clear * - adj floor; omega) (by
     intro gz
     have wi:=fr.cases
     have rn:=fr.st.rn
     have dp:=raw.pos
     have pc:=poleCredit rfl (by clear * - dp;omega)
     have lead:=raw.a
     have se:=pr.second_source_simple
     rcases wi with lowcase|highcase
     .have wmax:=lowcase.2.1
      clear * - wmax cc dp pos pc lead se rn
      omega
     .have gp:=highcase.1;clear * - gp gz;omega)
 have extra:=mul_nonneg (sub_nonneg.mpr hp) adj
 rw[raw.three]
 unfold EdgeRate70.value at h ⊢
 unfold EdgeRate70.due
 linear_combination h+extra
set_option maxHeartbeats 750000 in
theorem edgePayG9 (data:A.TerminalData B r) (input:NativeInputs A r)
    (cut pole T₀:K[X]) (hs:um0 data cut pole T₀)
    (j l:ℕ) (rate:EdgeRate70) (price wt:ℤ) (paid:rate.GoodP9 price wt ((2:ℤ)^l)) (hl:2<=l) (hj:l+2=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
    (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
    (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^((2:ℕ)^l)) (x:L) {c ex:ℤ}
    (bonus:EdgeBonus70 ((2:ℤ)^l) (ord x (ext (planeMap (A.secondG B))))
     (ord x (ext (planeMap B.den))) (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)) c ex) :
    let g:=ord x (ext (planeMap (A.secondG B)))
    let y:=ord x (ext (A.terminalY B))
    rate.due (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole)))+wt*ord x (ext (planeMap T₀)) <=
    rate.value (ucY D x) (udQ D x)
      (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+y) y
      g c ex
      ((2:ℤ)^l*ord x (rationalDerivative f/f))+price*(uhB D cut pole x:ℤ):=by
 obtain ⟨kind,site⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=flex_frame true data input j l (by omega) (by omega) (fun _ => by omega) J e Jn en gPow dPow f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=uAB1 data input x
 have floor:=data.u7y input.p2 input.q2 input.r2 cut pole x site pr
 have val:=edgePointG9 (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f/f)) rate price wt paid hl pr (hs x m kind site pr) (Int.natCast_nonneg _) floor
  (by
   intro hc ht
   rw[ucj] at hc ht
   exact uct.income data input.bn input.qn input.p2 input.q2 input.r2 cut pole site pr
     (by exact_mod_cast hc) (by exact_mod_cast ht))
  (poleCredit76 data input cut pole x site pr) hj
  ft bonus node sh (uAVk data x df hf pr)
 dsimp only[NativeAlphaData.TerminalData.pointNumbers] at val
 exact val
def EdgeRate70.GoodW78 (q:EdgeRate70) (p wc:ℤ) (h:ℤ) : Prop :=
 8*p<=q.r+wc /\ 0<=p /\ 0<=q.d /\ 0<=q.x /\ 0<=q.c /\
 ∀ {i v k r e w g a c x D:ℤ},
   uAQo i v k r e w g a c x D h -> (0<g -> i<=e) -> ∀ δ:ℤ, (δ=0 \/ (δ=1 /\ v=0 /\ 3<=a /\ 2-i<=r /\ 2+e-2*i<=r)) -> ∀ fund:ℤ, 0<=fund -> 8*k-4*w-34-31*i<=fund -> (g=0 -> 20*k+10*w-30*r-60-46*i<=fund) -> 0<=q.value i v k r e g c x D+p*fund+wc*w
set_option maxHeartbeats 2000000 in
theorem edgePointW78 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {j l:ℕ} (q:EdgeRate70) (p wc:ℤ) (rate:q.GoodW78 p wc ((2:ℤ)^l)) (hl:2<=l) {db dp dt b u n D:ℤ}
  (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
  {fund:ℤ} (pos:0<=fund)
  (floor:8*(s.determinantRoot-2*db-dp)-4*(s.secondNumerator-s.firstDirection+db)-34-31*kind.lowAllowance<=fund)
  (credit:db=0 -> dp=0 -> uct.Meter kind s fund)
  (poleCredit:db=0 -> 0<dp ->
    40*(s.determinantRoot-dp)-20*(s.secondNumerator-s.firstDirection)+
      5*s.leading+5*s.finalSource-4*dp-28-7*kind.lowAllowance<=fund)
  (fj:l+2=j) (ft:Frame j l kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  {c x:ℤ} (bonus:EdgeBonus70 ((2:ℤ)^l) s.secondNumerator s.secondDenominator u n D c x)
  (node:s.secondNumerator=0  ->  (kind.lowAllowance=1 \/ kind.threeCredit=1)  ->  s.finalSource=0)
  (sharp:s.secondNumerator=0  ->  2*s.terminalDenominator+s.finalSource=1  ->
    s.secondNumerator-s.firstDirection=1  ->  s.determinantRoot<=1)
  (near:0<s.secondNumerator  ->  s.crossPolynomial<s.secondNumerator  ->
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)  ->
    u=0 /\ n-n%2<=D /\ min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.logSecond<=(2:ℤ)^l*n) :
  q.due db dp<=q.value kind.lowAllowance kind.threeCredit s.determinantRoot (2*s.terminalDenominator+s.finalSource)
  s.finalSource s.secondNumerator c x ((2:ℤ)^l*D)+p*fund+wc*(s.secondNumerator-s.firstDirection+db):=by
 have local9:0<s.secondNumerator -> kind.lowAllowance<=s.finalSource:=by
  intro gp
  have low:kind.lowAllowance=0 \/ (kind.isNode=1 /\ kind.lowAllowance=1):=by cases kind <;> decide
  rcases low with h|⟨hn,hi⟩
  .have :=pr.second_source_simple;omega
  rw[pr.originY1 hn,if_pos gp,hi]
 have ord:=ft.ord
 obtain ⟨hp,hpn,hd,hx,hc,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .simpa only[EdgeRate70.due,mul_zero,add_zero] using cost (uATF fj hl ft node sharp bonus) local9 0 (.inl rfl) fund pos (by simpa using floor)
    (fun gz => zeroMeter9 pr (credit rfl rfl) gz ft.st.rn (by
     rcases ft.cases with part|part
     .exact part.2.1
     .have gp:=part.1;clear * - gp gz;omega))
 .obtain ⟨k,r,w,e⟩:=raw.paid pr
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
  unfold EdgeRate70.due EdgeRate70.value
  rw[raw.low,raw.three]
  have no:=raw.noG
  rw[if_neg (by omega : ¬ 0<s.secondNumerator)]
  have credit:=mul_nonneg hc bonus.cn
  have extra:=mul_nonneg hx (ft.zn.trans bonus.cov)
  linear_combination mul_nonneg hpn pos+plus+credit+extra-q.k*k-q.r*r-q.e*e-q.g*no-wc*w
 have ss:=raw.normalize pr
 have cop:0<s.secondNumerator  ->  s.secondDenominator=0:=by
  intro h
  exact pr.coprime_second.resolve_left (by omega)
 have so:=raw.so pr 0 (by cases kind <;>decide) (by simp)
 have cc:0<=kind.lowAllowance:=by cases kind <;>decide
 have fs:=uAW6 (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) ft.gd ft.zd
   pr.second_numerator_nonneg pr.second_denominator_nonneg cop pr.first_denominator_nonneg
   (by clear * - ord;omega) ft.lo
 obtain ⟨fr,ns,sh⟩:=fs (by
   intro gp cg lf
   have hn:=near gp cg (by clear * - lf;omega)
   unfold TerminalPointNumbers.logSecond at hn
   clear * - hn
   omega)
 have adj:0<=dt-dt%2:=by have :=raw.pos;omega
 have pole9:dt%2=0 \/ (dt%2=1 /\ (0:ℤ)=0 /\ 3<=s.leading-4*dt+2*(dt%2) /\
    2-kind.lowAllowance<=2*s.terminalDenominator+s.finalSource-3*dt+dt%2 /\
    2+s.finalSource-2*kind.lowAllowance<=2*s.terminalDenominator+s.finalSource-3*dt+dt%2):=by
   have ha:=raw.a
   have hb:=raw.b
   have hf:=pr.first_factor
   have hs:=pr.first_source_simple
   have he:=pr.second_factor
   have hy:=pr.second_source_simple
   have hd:=pr.D_eq
   have hc:=pr.cross_polynomial_nonneg
   have hi:kind.lowAllowance<=1:=by cases kind <;>decide
   clear * - ha hb hf hs he hy hd hc hi cc
   omega
 have h:=cost (uATF fj hl fr ns sh bonus) local9 (dt%2) pole9 (fund+8*(dt-dt%2)) (by omega)
    (by clear * - adj floor; omega) (by
     intro gz
     have wi:=fr.cases
     have rn:=fr.st.rn
     have dp:=raw.pos
     have pc:=poleCredit rfl (by clear * - dp;omega)
     have lead:=raw.a
     have se:=pr.second_source_simple
     rcases wi with lowcase|highcase
     .have wmax:=lowcase.2.1
      clear * - wmax cc dp pos pc lead se rn
      omega
     .have gp:=highcase.1;clear * - gp gz;omega)
 have extra:=mul_nonneg (sub_nonneg.mpr hp) adj
 rw[raw.three]
 unfold EdgeRate70.value at h ⊢
 unfold EdgeRate70.due
 linear_combination h+extra
set_option maxHeartbeats 750000 in
theorem edgePayW78 (data:A.TerminalData B r) (input:NativeInputs A r)
    (cut pole T₀:K[X]) (hs:um0 data cut pole T₀)
    (j l:ℕ) (rate:EdgeRate70) (price wc:ℤ) (paid:rate.GoodW78 price wc ((2:ℤ)^l)) (hl:2<=l) (hj:l+2=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
    (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
    (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^((2:ℕ)^l)) (x:L) {c ex:ℤ}
    (bonus:EdgeBonus70 ((2:ℤ)^l) (ord x (ext (planeMap (A.secondG B))))
     (ord x (ext (planeMap B.den))) (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)) c ex) :
    let g:=ord x (ext (planeMap (A.secondG B)))
    let y:=ord x (ext (A.terminalY B))
    rate.due (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole))) <=
    rate.value (ucY D x) (udQ D x)
      (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+y) y
      g c ex
      ((2:ℤ)^l*ord x (rationalDerivative f/f))+price*(uhB D cut pole x:ℤ)+wc*(g-ord x (ext R)+ord x (ext (planeMap cut))):=by
 obtain ⟨kind,site⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=flex_frame true data input j l (by omega) (by omega) (fun _ => by omega) J e Jn en gPow dPow f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=uAB1 data input x
 have floor:=data.u7y input.p2 input.q2 input.r2 cut pole x site pr
 have val:=edgePointW78 (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f/f)) rate price wc paid hl pr (hs x m kind site pr) (Int.natCast_nonneg _) floor
  (by
   intro hc ht
   rw[ucj] at hc ht
   exact uct.income data input.bn input.qn input.p2 input.q2 input.r2 cut pole site pr
     (by exact_mod_cast hc) (by exact_mod_cast ht))
  (poleCredit76 data input cut pole x site pr) hj
  ft bonus node sh (uAVk data x df hf pr)
 dsimp only[NativeAlphaData.TerminalData.pointNumbers] at val
 exact val
set_option maxHeartbeats 600000 in
theorem uCAI (data:A.TerminalData B r) (input:NativeInputs A r)
    (cut pole T₀:K[X]) (hs:um0 data cut pole T₀)
    (j l:ℕ) (rate:EdgeRate70) (paid:rate.Good ((2:ℤ)^l)) (hl:2<=l) (hj:l+2=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
    (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
    (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^((2:ℕ)^l)) (x:L) {c ex:ℤ}
    (bonus:EdgeBonus70 ((2:ℤ)^l) (ord x (ext (planeMap (A.secondG B))))
     (ord x (ext (planeMap B.den))) (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)) c ex) :
    let g:=ord x (ext (planeMap (A.secondG B)))
    let y:=ord x (ext (A.terminalY B))
    rate.due (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole))) <=
    rate.value (ucY D x) (udQ D x)
      (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+y) y
      g c ex
      ((2:ℤ)^l*ord x (rationalDerivative f/f)):=by
 obtain ⟨kind,site⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=flex_frame true data input j l (by omega) (by omega) (fun _ => by omega) J e Jn en gPow dPow f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=uAB1 data input x
 have val:=uCAN (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f/f)) rate paid hl pr (hs x m kind site pr) hj
  ft bonus node sh (uAVk data x df hf pr)
 dsimp only[NativeAlphaData.TerminalData.pointNumbers] at val
 exact val
namespace ueU
def GoodLow9B (a:ueU) (cb p:ℤ) (j l:ℕ) : Prop :=
 0<=a.d /\ 0<=p /\ 4*p<=a.r+a.w /\
 ∀ {i b v k r e w g u z y n D:ℤ},
  Frame j l i b v k r e w g u z y n D ->
  (g=0 -> (i=1 \/ v=1) -> e=0) ->
  (g=0 -> r=1 -> w=1 -> k<=1) ->
  ∀ cash:ℤ, 0<=cash -> 8*k-4*w-34-31*i<=cash ->
  (2<=k -> r=0 -> w=0 -> g=0 -> i=0 -> v=0 -> max 4 (20*k-43)<=cash) ->
  (6<=k -> r=0 -> w=1 -> g=0 -> i=1 -> 20*k-54<=cash) ->
  0<=a.value k r e w g i v ((2:ℤ)^l*D)+cb*b+p*cash
end ueU
theorem lowPoint9B {kind:TerminalSiteKind} {s:TerminalPointNumbers} {j l:ℕ} (q:ueU) (cb p:ℤ) (rate:q.GoodLow9B cb p j l) (hl:1<=l) {db dp dt b u n D:ℤ}
  (pr:TerminalPointRows kind s) (bz:kind=.zero -> b=0) (mv:ukf db dp dt kind s)
  {cash:ℤ} (pos:0<=cash)
  (floor:8*(s.determinantRoot-2*db-dp)-4*(s.secondNumerator-s.firstDirection+db)-34-31*kind.lowAllowance<=cash)
  (credit:db=0 -> dp=0 -> uct.Meter kind s cash /\ Rare75 kind s cash)
  (poleCredit:db=0 -> 0<dp ->
    40*(s.determinantRoot-dp)-20*(s.secondNumerator-s.firstDirection)+
      5*s.leading+5*s.finalSource-4*dp-28-7*kind.lowAllowance<=cash)
  (fj:l+3<=j) (ft:Frame j l kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (node:s.secondNumerator=0 -> (kind.lowAllowance=1 \/ kind.threeCredit=1) -> s.finalSource=0)
  (sharp:s.secondNumerator=0 -> 2*s.terminalDenominator+s.finalSource=1 ->
    s.secondNumerator-s.firstDirection=1 -> s.determinantRoot<=1)
  (near:0<s.secondNumerator -> s.crossPolynomial<s.secondNumerator ->
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) ->
    u=0 /\ n-n%2<=D /\ min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.logSecond<=(2:ℤ)^l*n) :
  q.due db dp<=q.value s.determinantRoot (2*s.terminalDenominator+s.finalSource)
  s.finalSource (s.secondNumerator-s.firstDirection) s.secondNumerator kind.lowAllowance
  kind.threeCredit ((2:ℤ)^l*D)+cb*b+p*(cash+2*dp):=by
 have ord:=ft.ord
 obtain ⟨hd,hp0,hp,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .simpa only[ueU.due,mul_zero,add_zero] using cost ft node sharp cash pos (by simpa using floor) (meter75 pr (credit rfl rfl).1 (credit rfl rfl).2) (lowMeter9 pr (credit rfl rfl).1)
 .obtain ⟨k,r,w,e⟩:=raw.paid pr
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
  have hb0:b=0:=by
   have h1:=ft.st.bn
   have h2:=ft.st.bi
   rw[raw.low] at h2
   omega
  unfold ueU.due ueU.value
  rw[raw.low,raw.three,hb0]
  have no:=raw.noG
  rw[if_neg (by omega : ¬ 0<s.secondNumerator)]
  have pos2 : 0 <= cash+2*s.leading := by have := pr.leading_nonneg; omega
  linear_combination mul_nonneg hp0 pos2+plus-q.k*k-q.r*r-q.w*w-q.e*e-q.g*no
 have ss:=raw.normalize pr
 have cop:0<s.secondNumerator -> s.secondDenominator=0:=by
  intro h
  exact pr.coprime_second.resolve_left (by omega)
 have so:=raw.so pr b ft.st.bi bz
 have fs:=uAW6 (j:=j) (l:=l) (by omega) (by omega) (b:=b) (u:=u) (n:=n) ss ⟨ft.st.bn,ft.st.bi⟩
   (by clear * - so raw; have :=raw.three; omega) ft.gd ft.zd
   pr.second_numerator_nonneg pr.second_denominator_nonneg cop pr.first_denominator_nonneg
   (by clear * - ord;omega) ft.lo
 obtain ⟨fr,ns,sh⟩:=fs (by
   intro gp cg lf
   have hn:=near gp cg (by clear * - lf;omega)
   unfold TerminalPointNumbers.logSecond at hn
   clear * - hn
   omega)
 have adj:0<=dt-dt%2:=by have :=raw.pos;omega
 have dtp:=raw.pos
 have bonus (hk:2<=s.determinantRoot-2*dt)
    (_hr:2*s.terminalDenominator+s.finalSource-3*dt+dt%2=0)
    (hw:s.secondNumerator-s.firstDirection-dt+dt%2=0)
    (_hg:s.secondNumerator=0) (hi:kind.lowAllowance=0) (_hv:(0:ℤ)=0) :
    max 4 (20*(s.determinantRoot-2*dt)-43)<=cash+2*(2*dt)+4*(dt-dt%2):=by
  have pc:=poleCredit rfl (by clear * - dtp; omega)
  have lead:=raw.a
  have source:=pr.second_source_simple
  apply max_le <;> clear * - pc lead source hk hw hi dtp <;> omega
 have low9 (hk:6<=s.determinantRoot-2*dt)
    (_hr:2*s.terminalDenominator+s.finalSource-3*dt+dt%2=0)
    (hw:s.secondNumerator-s.firstDirection-dt+dt%2=1)
    (_hg:s.secondNumerator=0) (hi:kind.lowAllowance=1) :
    20*(s.determinantRoot-2*dt)-54<=cash+2*(2*dt)+4*(dt-dt%2):=by
  have pc:=poleCredit rfl (by clear * - dtp; omega)
  have lead:=raw.a
  have source:=pr.second_source_simple
  clear * - pc lead source hk hw hi dtp
  omega
 have h:=cost fr ns sh (cash+2*(2*dt)+4*(dt-dt%2))
   (by omega) (by clear * - floor dtp; omega) bonus low9
 have extra:=mul_nonneg (sub_nonneg.mpr hp) adj
 rw[raw.three]
 unfold ueU.value at h ⊢
 unfold ueU.due
 linear_combination h+extra
set_option maxHeartbeats 600000 in
theorem lowSum9B (data:A.TerminalData B r) (input:NativeInputs A r)
    (cut pole T₀:K[X]) (hs:um0 data cut pole T₀)
    (j l:ℕ) (rate:ueU) (cb price:ℤ) (paid:rate.GoodLow9B cb price j l) (hl:1<=l) (hj:l+3<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
    (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
    (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^((2:ℕ)^l)) (x:L) :
    let g:=ord x (ext (planeMap (A.secondG B)))
    let y:=ord x (ext (A.terminalY B))
    rate.due (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole))) <=
    rate.value (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+y) y
      (g-ord x (ext R)) g (ucY D x) (udQ D x)
      ((2:ℤ)^l*ord x (rationalDerivative f/f))+cb*uem D x+price*((uhB D cut pole x:ℤ)+2*ord x (ext (planeMap pole))):=by
 obtain ⟨kind,site⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=at_frame data input j l (by clear * - hj;omega) (.inl hj) J e Jn en gPow dPow f df hf x
 have node:=u26 data input x
 rw[ai,av] at ft node
 dsimp only
 rw[ai,av]
 have sh:=uAB1 data input x
 have floor:=data.u7y input.p2 input.q2 input.r2 cut pole x site pr
 have bz:kind=.zero -> uem D x=0:=by
  intro eq
  have st:TerminalSiteAt D x .zero:=eq ▸ site
  exact up1 st
 have val:=lowPoint9B (j:=j) (l:=l) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f/f)) rate cb price paid hl pr bz (hs x m kind site pr) (Int.natCast_nonneg _) floor
  (by
   intro hc ht
   rw[ucj] at hc ht
   constructor
   .exact uct.income data input.bn input.qn input.p2 input.q2 input.r2 cut pole site pr
     (by exact_mod_cast hc) (by exact_mod_cast ht)
   .exact rare75 data input cut pole site pr (by exact_mod_cast hc) (by exact_mod_cast ht))
  (poleCredit76 data input cut pole x site pr) hj
  ft node sh (uAVk data x df hf pr)
 dsimp only[NativeAlphaData.TerminalData.pointNumbers] at val
 exact val
end
end ProximityPrize.SubmissionBinaryLower.T60
