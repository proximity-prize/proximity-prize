import ProximityPrize.SubmissionBinaryLower.AuxTangent64
import ProximityPrize.SubmissionBinaryLower.AuxTrial63
import ProximityPrize.SubmissionBinaryLower.FlexLowZero60
import ProximityPrize.SubmissionBinaryLower.FlexSingle60
set_option linter.all false

set_option Elab.async false
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {I:Type} [Fintype I] {h H f B:L[X][X]} {e d₀ g w c:ℕ} {P Q:I→ L[X]}
  {a p:I→ℕ} {x:L} {z:ℝ}
include N in
theorem Bench.lowQuote60 [Nonempty I] [Infinite L] (v:Bench h B e P Q a p x g)
  (he:e≤15)
  (fac:h=C (X^d₀)*H) (pr:H.map (evalRingHom 0)≠0)
  {A₄ A₂ A₀ r:L[X]}
  (src:h=C A₄*X^4+C A₂*X^2+C A₀)
  (ex:¬B6407Prefix.OrdinaryOrder (f.comp (C (C x)+X)) 3∨¬B6407Prefix.OrdinaryOrder (h.comp (C (C x)+X)) 3)
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fd:f.natDegree≤5) (fp:0<d₀→f.map (evalRingHom 0)≠0)
  (cl:0<d₀→∀i,(Q i).eval 0≠0) (rk:X^(2*g)∣r)
  (y:I→ FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i)))
  (reward:ℝ) (paid:reward=0∨reward=1∧A₄.eval 0=0∧(B.coeff e).eval 0=0∧∀i,(Q i).eval 0≠0):
  lowScope60 h B e P Q a p g+reward≤lowBase60 e+lowMarker60 d₀ A₂ h x+
   (if e=13 then (1401/50:ℝ) else 1401/50)*d₀:=by
 obtain ⟨v',eq,_⟩:=v.toWall.reduce fac
 have unique:=forced53 N src ex fe v.pq ye slo v.hit
 have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
  rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
 have fa(hd:0<d₀)(i:I):X^(a i)∣form f 5 (P i) (Q i):=by
  have qe:=cl hd i
  have yf:high 0 (y i):=divreg qe (by rw[ye i];exact high.basic _)
  apply formPay (v.qn i) (ye i) fd
  rw[slo i]
  have paid:=valForm (h:=h) (k:=a i) qe (v.qn i) (ye i) v.hd.le (kh i)
  have pp:=paid.mul (regular12 N yf).1
  exact pp
 have nn:=lowMarkerNN60 d₀ A₂ h x
 have lift (fee:lowScope60 h B e P Q a p g≤lowCorePrice62 e+lowMarker60 d₀ A₂ h x+
      (if e=13 then (1401/50:ℝ) else 1401/50)*d₀):
    lowScope60 h B e P Q a p g+reward≤lowBase60 e+lowMarker60 d₀ A₂ h x+
      (if e=13 then (1401/50:ℝ) else 1401/50)*d₀:=by
   have r1:reward≤1:=by rcases paid with u|⟨u,_⟩<;>rw[u]<;>norm_num
   unfold lowBase60 lowCorePrice62 at *
   split_ifs at * <;>linarith only[fee,r1]
 by_cases lo:0<d₀
 ·apply lift
  by_cases cc:X^3∣h.eval (C x)
  ·have bb:X∣A₂:=by
    have h2:h.coeff 2=A₂:=by rw[src];simp[coeff_C_mul,coeff_X_pow]
    rw[←h2,fac,coeff_C_mul]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ lo.ne') _
   have ho:=base53 x src bb cc
   have fc:X^2∣(f.comp (C (C x)+X)).coeff 1:=by
    rw[fe,X_pow_dvd_iff]
    intro i hi
    rw[coeff_derivative,ho (i+1) 0 (by omega),zero_mul]
   have via:=trialTwo63 (P:=P) (Q:=Q) (x:=x) (f:=f) fd v.hit (ex.resolve_right (fun no=>no ho)) fc
   exact v.lowCore60 he fac pr (makeTrial (w:=4) v'.hd v.hit (slope4 (split51 src fac) pr x))
    (.inl lo) nn (ρ:=1/2) (.inr (.inr (.inr ⟨rfl,rfl,.inr lo,unique bb cc⟩))) fd fp fa (fun _ _=>via)
  have no:¬X^2∣H.eval (C x):=by
   intro k
   apply cc
   rw[fac,eval_mul,eval_C,show (3:ℕ)=1+2 by decide,pow_add]
   exact mul_dvd_mul (pow_dvd_pow _ lo) k
  exact v.lowCore60 he fac pr (makeTrial (w:=1) v'.hd v.hit ⟨C x,eval_C,no⟩)
   (.inl lo) nn (ρ:=1) (.inl ⟨rfl,rfl⟩) fd fp fa (by intro _ h;omega)
 have dz:d₀=0:=by omega
 subst d₀
 have same:h=H:=by simpa using fac
 subst H
 have base:lowCorePrice62 e≤lowCorePrice62 e+lowMarker60 0 A₂ h x+ (if e=13 then (1401/50:ℝ) else 1401/50)*(0:ℕ):=by
  rw[Nat.cast_zero,mul_zero,add_zero]
  exact le_add_of_le_of_nonneg le_rfl nn
 by_cases two:X^2∣h.eval (C x)
 case neg=>
  apply lift
  have tr:=makeTrial (w:=1) v.hd v.hit ⟨C x,eval_C,two⟩
  rcases Nat.eq_zero_or_pos g with rfl|gg
  ·exact (lowOne60 (v.repair (fun _=>pr) tr (fun _=>rfl) (by omega))).trans base
  exact v.lowCore60 he fac pr tr (.inr gg) nn (ρ:=1) (.inl ⟨rfl,rfl⟩) fd fp fa (by intro;omega)
 by_cases thick:X∣A₂∧X^3∣h.eval (C x)
 case neg=>
  have s:∃T:L[X],T.eval 0=x∧¬X^3∣h.eval T:=by
   by_cases e:X^3∣h.eval (C x)
   ·exact slopeTwo60 src (fun w=>thick ⟨w.1,e⟩)
   exact ⟨C x,eval_C,e⟩
  have fan:=slopeFanLow60 N src two thick fe fd v.hd.le v.pq ye slo v.hit
  have tr:=makeTrial (w:=2) v.hd v.hit s
  rcases Nat.eq_zero_or_pos g with rfl|gg
  ·have rr:Repair h B e P Q a p 2 0 0 0:=v.repair (fun _=>pr) tr (fun _=>rfl) (by omega)
   by_cases lb:∀i,p i=1→a i≤2
   ·apply lift
    refine le_trans ?_ base
    obtain ⟨S,c,k⟩:=fan
    exact lowSimple66 rr ⟨S,by omega,k⟩ lb
   push Not at lb
   obtain ⟨i,ip,hi⟩:=lb
   have qn:(Q i).eval 0≠0:=by
    have hit:(P i).eval 0=x*(Q i).eval 0:=by by_contra ne;simp[v.hit,ne] at ip
    rcases v.pq i with t|t
    ·exact right_ne_zero_of_mul (hit ▸ t)
    exact t
   have high3:high 3 (V(y i) h):=(valForm (h:=h) (k:=a i) qn (v.qn i) (ye i) v.hd.le (kh i)).down hi
   have twoFan:=slopeFanLow66 N src two thick fe fd v.hd.le v.pq ye slo v.hit ⟨i,ip,high3⟩
   have light:lowScope60 h B e P Q a p 0+reward≤lowBase60 e:=by
    have bill:2*(etaFlex60 e)^2+12*etaFlex60 e≤lowBase60 e:=by
     unfold etaFlex60 lowBase60;split_ifs<;>norm_num
    rcases paid with paid|⟨rfl,low,top,qu⟩
    ·rw[paid,add_zero]
     exact lowZero60 (F:=lowBase60 e) (W:=2) rr (by decide) twoFan
      (.inr (.inr (.inr rfl))) (.inl (by norm_num))
      (by linarith only[bill])
    let M:=capW a p 0 0
    have cap (j:I):3*a j+2*0+0*p j≤M j:=by unfold M capW capV;omega
    have pm (j:I):2*p j≤M j:=by unfold M capW capV;omega
    have data:Inputs h B 4 e P Q a a M:=by
     have same:demand a p 0 0=a:=by funext j;simp[demand]
     simpa only [same,pow_zero,map_one,one_mul] using rr.inputs cap
    have low':(h.coeff 4).eval 0=0:=by rw[src];simp[coeff_C_mul,coeff_X_pow,low]
    have fee:=data.tangentPair67 pm twoFan tr (c:=0) (V:=0) (fun j=>by simp)
     (by omega) v.hd pr low' top qu (etaFlex60 e) (zFlex60 e/Fintype.card I)
     (by unfold etaFlex60;split<;>norm_num)
    norm_num [lowScope60,M] at fee ⊢
    linarith only[fee,bill]
   exact light.trans (by rw[Nat.cast_zero,mul_zero,add_zero];linarith only[nn])
  apply lift
  have fan5:fan54 P Q p 5:=by
   obtain ⟨S,h,k⟩:=fan
   exact ⟨S,by omega,k⟩
  exact v.lowCore60 he fac pr tr (.inr gg) nn (ρ:=5/6) (.inr (.inl ⟨rfl,rfl,rfl,fan5⟩)) fd fp fa (by intro;omega)
 have ne:A₄.eval 0≠0:=by
  intro a4
  apply pr
  have a2:A₂.eval 0=0:=by simpa only[X_dvd_iff,coeff_zero_eq_eval_zero] using thick.1
  have a0:=thick.2
  have h0:X∣h.eval (C x):=(dvd_pow_self _ (by decide:3≠0)).trans a0
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,src] at h0
  simp [a4,a2] at h0
  simp [src,a4,a2,h0]
 have lift':lowCorePrice62 e≤lowBase60 e:=by unfold lowCorePrice62 lowBase60;split_ifs<;>norm_num
 have r0:reward=0:=paid.resolve_right (fun h=>ne h.2.1)
 rw[r0,add_zero]
 have sh:=unique thick.1 thick.2
 rcases Nat.eq_zero_or_pos g with rfl|gg
 ·have tr:=makeTrial (w:=4) v.hd v.hit (slope4 src pr x)
  have ho:=base53 x src thick.1 thick.2
  have fc:X^2∣(f.comp (C (C x)+X)).coeff 1:=by
   rw[fe,X_pow_dvd_iff]
   intro i hi
   rw[coeff_derivative,ho (i+1) 0 (by omega),zero_mul]
  have tf:=trialTwo63 (P:=P) (Q:=Q) (x:=x) (f:=f) fd v.hit (ex.resolve_right (fun no=>no ho)) fc
  have fa' (i:I):X^(a i)∣form f 5 (P i) (Q i):=by
   by_cases qi:(Q i).eval 0=0
   ·have pn:=(v.pq i).resolve_right (not_not.mpr qi)
    have nn:(form h 4 (P i) (Q i)).eval 0≠0:=by
     rw[at_pole h 4 _ _ _ qi,show h.coeff 4=A₄ by rw[src];simp[coeff_C_mul,coeff_X_pow]]
     exact mul_ne_zero ne (pow_ne_zero _ pn)
    have zero:a i=0:=(v.eq i).trans (rootMultiplicity_eq_zero (p:=form h 4 (P i) (Q i)) (x:=(0:L)) nn)
    rw[zero,pow_zero]
    exact one_dvd _
   apply formPay (v.qn i) (ye i) fd
   rw[slo i]
   have yf:high 0 (y i):=divreg qi (by rw[ye i];exact high.basic _)
   have paid:=valForm (h:=h) (k:=a i) qi (v.qn i) (ye i) v.hd.le (kh i)
   have pp:=paid.mul (regular12 N yf).1
   exact pp
  have rr:Repair h B e P Q a p 4 (2*0) 0 0:=v.repair (u:=0) (c:=0) (fun _=>pr) tr (fun _=>rfl) (by omega)
  refine (lowProjected63 rr sh fd fa' tf).trans ?_
  simp only[Nat.cast_zero,mul_zero,add_zero]
  exact le_add_of_le_of_nonneg le_rfl nn
 by_cases m:X^2∣A₂∧X^4∣h.eval (C x)
 case neg=>
  have tr:=makeTrial (w:=3) v.hd v.hit (slope3 (x:=x) src (fun a b=>m ⟨a,b⟩))
  refine le_trans (v.lowCore60 he fac pr tr (.inr gg) nn (ρ:=1/2) (.inr (.inr (.inl ⟨rfl,rfl,rfl,sh⟩))) fd fp fa (by intro;omega)) (by linarith only[lift'])
 have tr:=makeTrial (w:=4) v.hd v.hit (slope4 src pr x)
 have extra:467/50≤lowMarker60 0 A₂ h x:=by
  simp[lowMarker60,m]
  split<;>norm_num
 refine le_trans (v.lowCore60 he fac pr tr (.inr gg) nn (ρ:=1/2)
   (.inr (.inr (.inr ⟨rfl,rfl,.inl extra,sh⟩))) fd fp fa (by intro;omega)) (by linarith only[lift'])
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
set_option maxHeartbeats 2000000
include NL in
theorem lowSingle60 (j:I) (hj:D.k j=1)
  (cl:T.eval (BinaryIRSProfile.domain j)≠0)
  (reward:ℝ) (paid:reward=0∨reward=1∧(μ (D.gj 2)).eval (point j)=0∧t.tier.e=13∧μ (D.gj 2)∣A.coeff 13):
  ∃d:ℕ,(C (X^d):BiPoly L)∣Push.chart W₀ H₀ h₀ (some (point j))∧
   t.excess60 (some (point j))+reward≤lowBase60 t.tier.e+
    (if d=0∧markFour51 D j then (if (X-C (BinaryIRSProfile.domain j))^3∣D.gj 1 then (23:ℝ) else 467/50) else 0)+
    (if t.tier.e=13 then (1401/50:ℝ) else 1401/50)*d:=by
  letI:Nonempty (↥t.labels):=Finset.card_pos.mp
   (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
  let x:=some (point j)
  have b:Bench (Push.chart W₀ H₀ h₀ x) (Push.chart W₀ t.tier.J A x) t.tier.e
    (up W₀ t.P t.Q x) (dn t.Q x)
    (valueG W₀ H₀ 4 h₀ t.P t.Q x)
    (wage t.P t.Q (target D) (marksLow D T) x) (ι (D.y j)) (varG W₀ t.tier.G a x):=by
   apply t.frame.bench51 _ _ _ t.tier.low
   ·intro i
    rw[wage,target_eq,marksLow_eq,badgeLow,if_pos (Or.inr ⟨hj,cl⟩)]
   intro i
   have r:=t.raw NL x i
   have tp:tord (μ T) x=0:=by
    apply rootMultiplicity_eq_zero
    change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0
    rw[eval_map_apply]
    exact (_root_.map_ne_zero_iff ι (ι).injective).mpr cl
   rw[tp,mul_zero,pow_zero,one_mul] at r
   exact r
  obtain ⟨d,u,fac,pr⟩:=primitiveFactor b.hn
  obtain ⟨rk,y,ye,sl,recov⟩:=t.frame.graph51 (point j) (f:=D.f0.map μ) NL t.eq
  obtain ⟨m,mk,_,_,one⟩:=t.ct.low j (by omega)
  have ex:¬OrdinaryOrder (N47.sf D j) 3∨¬OrdinaryOrder (N47.sh D j) 3:=by
   have smaller (g:BiPoly L) (o:OrdinaryOrder g 3):OrdinaryOrder g (m+1):=by
    intro i k h
    exact o i k (by omega)
   exact one.imp (fun u e=>u (smaller _ e)) (fun u e=>u (smaller _ e))
  have fe:=t.ct.fe j 0
  unfold N47.sf N47.sh at ex fe
  rw[shiftBi,shiftBi,peelShift] at ex fe
  have fp:0<d→((D.f0.map μ).map (shifted (point j))).map (evalRingHom 0)≠0:=by
   intro hd
   have hp:(h₀).map (shifted (point j))=C (X^d)*u:=fac
   have flat (p:BiPoly L):residue (shiftBi (point j) 0 p)=(p.map (shifted (point j))).map (evalRingHom 0):=by
    rw[shiftBi,peelShift,C_0,C_0,zero_add,comp_X]
   have pr':=t.ct.prim (point j)
   rw[flat,flat,hp,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,
     zero_pow hd.ne',C_0,zero_mul] at pr'
   exact pr'.resolve_right (not_not.mpr rfl)
  have clQ:0<d→∀i,(dn t.Q x i).eval 0≠0:=by
   intro hd i
   let x₀:=point j
   have hp:(h₀).map (shifted (point j))=C (X^d)*u:=fac
   have hy:(h₀).map (evalRingHom x₀)=0:=by
    unfold x₀
    rw[←slope_residue,hp,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,
     zero_pow hd.ne',C_0,zero_mul]
   have nh:((h₀).coeff 4).eval x₀=0:=by
    have k:=congrArg (fun q:L[X]=>q.coeff 4) hy
    simpa only [coeff_map,coe_evalRingHom,coeff_zero] using k
   have tc:(μ T).eval x₀≠0:=by
    change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0
    rw[eval_map_apply]
    exact (_root_.map_ne_zero_iff ι ι.injective).mpr cl
   obtain ⟨R,br,_,_,cp⟩:=t.clean i
   have rn:R.eval x₀≠0:=(pair_good cp x₀).resolve_right (by rw[eval_mul,nh,zero_mul];simp)
   have bz:(R*μ T).eval x₀≠0:=by rw[eval_mul];exact mul_ne_zero rn tc
   obtain ⟨m,hm⟩:=br
   rw[hm,eval_mul] at bz
   change eval 0 (taylor x₀ (t.Q i))≠0
   rw[taylor_eval,zero_add]
   exact left_ne_zero_of_mul bz
  have ev:(tr51 j (D.gj 2)).eval 0=(μ (D.gj 2)).eval (point j):=by
   change eval 0 (taylor (point j) (μ (D.gj 2)))=_
   rw[taylor_eval,zero_add]
  have rebate:reward=0∨reward=1∧(tr51 j (D.gj 2)).eval 0=0∧
     ((Push.chart W₀ t.tier.J A x).coeff t.tier.e).eval 0=0∧∀i,(dn t.Q x i).eval 0≠0:=by
   rcases paid with u|⟨u,vx,he,div⟩
   ·exact .inl u
   refine .inr ⟨u,ev.trans vx,?_,?_⟩
   ·unfold x
    rw[Push.chart,coeff_map,he]
    change (taylor (point j) _).eval 0=0
    rw[taylor_eval,zero_add];exact eval_eq_zero_of_dvd_of_eval_eq_zero div vx
   intro i
   have tx:(μ T).eval (point j)≠0:=by
    change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0
    rw[eval_map_apply]
    exact (_root_.map_ne_zero_iff ι ι.injective).mpr cl
   have hh:(h₀).coeff 4=μ (D.gj 2):=by rw[coeff_map,show D.f1.coeff 4=D.gj 2 from D.f1_coeff_even 2]
   obtain ⟨R,dv,_,_,cop⟩:=t.clean i
   have rn:R.eval (point j)≠0:=by
    refine (pair_good cop (point j)).resolve_right ?_
    rw[hh,eval_mul,vx,zero_mul];simp
   change eval 0 (taylor (point j) (t.Q i))≠0
   rw[taylor_eval,zero_add]
   intro e
   have w:=eval_eq_zero_of_dvd_of_eval_eq_zero dv e
   rw[eval_mul] at w
   exact mul_ne_zero rn tx w
  have q:=b.lowQuote60 NL t.tier.high fac pr (tr_src51 j) ex fe (natDegree_map_le.trans t.ct.fc) fp clQ rk y ye sl recov reward rebate
  dsimp only[x] at q fac
  simp only[lowMarker60,tr_type51] at q
  simp only[tr_eval51,tr_dvd51] at q
  refine ⟨d,⟨u,fac⟩,?_⟩
  have H:¬2≤D.k j:=by omega
  simpa only [excess60,lowScope60,metricW,varRes,token,marks_eq,badge,if_neg H,Nat.cast_zero,
   mul_zero,add_zero,sub_zero] using q
