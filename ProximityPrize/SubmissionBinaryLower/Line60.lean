import ProximityPrize.SubmissionBinaryLower.PoleBonus72
import ProximityPrize.SubmissionBinaryLower.UnitRate72
import ProximityPrize.SubmissionBinaryLower.GapSignal63

import ProximityPrize.SubmissionBinaryLower.Price72


import ProximityPrize.SubmissionBinaryLower.FlexMount60
import ProximityPrize.SubmissionBinaryLower.BlendRecover60


import ProximityPrize.SubmissionBinaryLower.FieldGate60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false

set_option linter.all false
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
variable {I:Type} {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w c u b g:ℕ} {z:ℝ} {x:L}

variable {H f:L[X][X]} [Fintype I] [Infinite L] [Nonempty I]
theorem peakCharge71 (v:Wall h B e P Q a)
  (fac:h=C (X^1)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:quotaV h B e P Q a) (unit:∀i,(Q i).eval 0≠0) (lo:13≤e) (he:e≤15)
  (trial:Trial H 4 P Q p 4) (bn:B.map (evalRingHom 0)≠0) (e14:e=14):
  scope60 h B e P Q a p 0≤33:=by
 subst e
 obtain ⟨v',eq,rc⟩:=v.reduce fac
 have pos (i:I):0<capW a p 0 1 i:=by unfold capW;omega
 have pm (i:I):p i≤capW a p 0 1 i:=by unfold capW capV;omega
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((shade a 1 i:ℝ)+1):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold scope60
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,mul_one,one_mul]
 have d:=div_mul_cancel₀ (zFlex60 14) n
 have bound0:Seal H B 4 14 P Q (shade a 1) (fun i=>shade a 1 i+4):=by
   intro i
   let y:=(P i).eval 0/(Q i).eval 0
   obtain ⟨A,deg,pay⟩:=fixed y
   refine ⟨_,deg,by rw[add_sub_cancel_left,fac];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
    ?_,fun lt=>False.elim ((not_lt.mpr v'.hd.ge) lt),?_⟩
   ·simp[fac]
   intro j meet
   have act:(P j).eval 0=y*(Q j).eval 0:=by
    unfold y
    rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at meet
    rw[div_mul_eq_mul_div,meet,mul_div_cancel_left₀ _ (unit i)]
   apply dvd_trans _ (pay j act)
   apply pow_dvd_pow
   have:=eq j
   dsimp only
   omega

 obtain ⟨R,T,Ht,U,_,tn,_,un,ar,hu,ut,hz,vol,paid⟩:=
   (hueWall (p:=p) (c:=4) v fac pr fixed unit (by decide) le_rfl).flexPos60
    (V:=4) (c:=0) pos pm trial (fun _=>by simp) ⟨bn,bound0⟩
    (etaFlex60 14) (by norm_num[etaFlex60])
 have zf:=paid (zFlex60 14/Fintype.card I) 2
 rw[mul_add,show 6*(zFlex60 14/(Fintype.card I:ℝ))*(Fintype.card I:ℝ)=6*zFlex60 14 by rw[mul_assoc,d]]
 norm_num[zFlex60,etaFlex60] at zf hu vol ⊢
 linarith only[zf,hu,ar,hz,ut,vol,tn]

end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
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
include N in
theorem Bench.peak71 [Infinite L] {I:Type} [Fintype I] [Nonempty I]
  {h H f B:L[X][X]} {e d₀ g:ℕ} {P Q:I→ L[X]}
  {a p:I→ℕ} {x:L} (v:Bench h B e P Q a p x g)
  (he:e≤15)
  (fac:h=C (X^d₀)*H) (pr:H.map (evalRingHom 0)≠0)
  (paint:0< d₀→ Nonempty (Paint P Q p H x d₀))
  {A₄ A₂ A₀ r:L[X]}
  (src:h=C A₄*X^4+C A₂*X^2+C A₀)
  (bn:B.map (evalRingHom 0)≠0) (eq:d₀=1) (e14:e=14)
  (fd:f.natDegree≤5) (rk:X^(2*g)∣r)
  (y:I→ FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i))):
  scope60 h B e P Q a p g≤33:=by
 subst d₀
 have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
  rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)

 have dv:C X∣h:=by rw[fac,pow_one];exact dvd_mul_right _ _
 have hs:=slope4 (split51 src fac) pr x
 rcases Nat.eq_zero_or_pos g with rfl|hg
 ·obtain ⟨red,_,_⟩:=v.toWall.reduce fac
  refine peakCharge71 v.toWall fac pr ?_ (fun i=>((paint (by decide)).some.pt i).2.1)
   v.room he (makeTrial red.hd v.hit hs) bn e14
  intro α
  obtain ⟨A,_,deg,pay⟩:=verticalFix N α P Q a v.hd.le fd v.bd v.room v.qn v.pq
   y ye slo recov dv rk kh
  exact ⟨A,deg,by simpa only [mul_zero,add_zero] using pay⟩
 obtain ⟨T,te,no⟩:=hs
 have tr:Trial h 4 P Q p (4+1):=by
  apply makeTrial v.hd v.hit
  refine ⟨T,te,?_⟩
  rwa [fac,eval_mul,eval_C,show 4+1+1=1+5 by omega,pow_add,
     mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
 refine thick60 (v.repair (by omega) tr (fun _=>rfl) ?_) hg v.room he (by norm_num) (.inr (.inr (by norm_num)))
 intro _
 simp only[PatchFee,pow_zero,map_one,one_mul]
 exact verticalFix N x P Q a v.hd.le fd v.bd v.room v.qn v.pq y ye slo recov dv rk kh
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
open Twin (unit60)
variable {s:KerD45Syzygy D}
set_option maxHeartbeats 1700000
include NL in
theorem peakNet71 (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  {s:KerD45Syzygy D} (f:Twin s) (j:I) (hj:2≤ D.k j):
  t.net68 (some (point j))≤
   tag60 t.tier.e*(if j∈tags47 D then (1:ℝ) else 0)+
   unit60 t.tier.e*(((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):ℝ)-
    11*(if 3≤ D.k j then 1 else 0))+
    (if t.tier.e=14 then 33 else 37)*(if 3≤ D.k j then 1 else 0):=by

  have one:=t.singleNet60 NL clear f j hj
  by_cases eq:t.tier.e=14
  case neg=>simp only[if_neg eq] at one ⊢;exact (t.leNet68 _).trans one
  by_cases big:3≤D.k j
  case neg=>simp only[if_neg big,mul_zero] at one ⊢;exact (t.leNet68 _).trans one
  simp only[if_pos eq,if_pos big,mul_one] at one ⊢
  let F:=Push.chart W₀ t.tier.J A (some (point j))
  by_cases bn:F.map (evalRingHom 0)≠0
  case neg=>
   have n:F.coeff 14≠0:=by
    unfold F
    rw[coeChart]
    exact uni_ne (t.top68 eq) _ _
   have k:0<(F.coeff 14).rootMultiplicity 0:=by
    rw[rootMultiplicity_pos n]
    have h:=congrArg (·.coeff 14) (not_ne_iff.mp bn)
    rw[coeff_map,coe_evalRingHom,coeff_zero] at h
    exact h
   have m:(1:ℝ)≤(F.coeff 14).rootMultiplicity 0:=by exact_mod_cast k
   rw[net68,leadCost68,if_pos eq]
   unfold F at m
   linarith only[one,m]
  have hq:11≤(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):=f.paid51 j 11
    ((pow_dvd_pow_of_dvd (loc_factor j (AbForce48.peaks D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ j,big⟩)) _).trans (AbForce48.peaks_both f))
  have lo:(11:ℝ)≤(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):=by exact_mod_cast hq
  have pos:=mul_nonneg (tag60nn t.tier.high) (show 0≤(if j∈tags47 D then (1:ℝ) else 0) by split<;>norm_num)
  have nu:0≤unit60 t.tier.e:=by unfold unit60;split_ifs<;>norm_num
  refine (t.leNet68 _).trans (le_trans (b:=33) ?_ (le_add_of_nonneg_left (add_nonneg pos (mul_nonneg nu (sub_nonneg.mpr lo)))))
  rw[t.scope_eq60 j hj]
  letI:Nonempty (↥t.labels):=Finset.card_pos.mp (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
  let x:=some (point j)
  have b:=t.bench44 NL clear j hj
  obtain ⟨d,u,fac,pr⟩:=primitiveFactor b.hn
  have p:=t.paint44 NL clear j hj fac
  obtain ⟨rk,y,ye,sl,recov⟩:=t.frame.graph51 (point j) (f:=D.f0.map μ) NL t.eq
  obtain ⟨b0,h0⟩:=tr_ready51 (D:=D) (ix:=ix) j hj

  have ed:d≤1:=by
   rw[←peakOrd51 t.ct j (by have:=t.cap j;omega)]
   exact (le_rootMultiplicity_iff D.g2_ne_zero).mpr (tr_deg51 j fac 2)
  rcases show d=0∨d=1 by omega with rfl|d1
  ·have z:=b.quote60 NL t.tier.high fac pr p (tr_src51 j) b0 h0
    (natDegree_map_le.trans t.ct.fc) (by omega) rk y ye True (by simp) (by omega) sl recov
   refine z.trans ?_
   norm_num[eq,debt60]
   split<;>norm_num
  exact b.peak71 NL t.tier.high fac pr p (tr_src51 j) bn d1 eq
    (natDegree_map_le.trans t.ct.fc) rk y ye sl recov
theorem markGrid71:
  (∑x∈(places t.W).filter (fun x=>token D x=1),t.net68 x)=
  ∑i∈nativeHighSites D,t.net68 (some (point i)):=by
  rw[Finset.sum_filter,Field44.on_grid t.inc _ (by simp[token])
   (fun x n=>by simp[token,off_marks D n]),←Finset.sum_filter]
  have e:Finset.univ.filter (fun i:I=>token D (some (point i))=1)=nativeHighSites D:=by
   ext i
   simp only[token,marks_eq,badge,nativeHighSites,Finset.mem_filter]
   split_ifs<;>simp[*]
  rw[e]
include NL in
theorem markedSum71 (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0) (f:Twin s):
  (∑x∈(places t.W).filter (fun x=>token D x=1),t.net68 x)≤
  tag60 t.tier.e*((tags47 D).card:ℝ)+Twin.unit60 t.tier.e*(((∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   -11*D.n3)+(if t.tier.e=14 then 33 else 37)*D.n3:=by
  rw[t.markGrid71]
  have b:=Finset.sum_le_sum (s:=nativeHighSites D) fun i hi=>t.peakNet71 NL clear f i (Finset.mem_filter.mp hi).2
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,high_mass,←Nat.cast_sum] at b
  have p:=hit_mass (nativeHighSites D) (tags47 D)
  exact b.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left p (tag60nn t.tier.high)) le_rfl) le_rfl)
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section UnitFlexFarSite60
section EarlierProof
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
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
set_option maxHeartbeats 2000000
variable {ℓ:ℕ} (sd:Joined60 D T r U ℓ t.P t.Q)
open Projective47
/-- Away from the anchor divisor the auxiliary factor does not vanish. -/
theorem clearAux64 (ur:U∣r^98000) {x:L} (rx:(μ r).eval x≠0):ordK(x,U)=0:=by
  apply rootMultiplicity_eq_zero
  intro u
  have k:=eval_eq_zero_of_dvd_of_eval_eq_zero (map_dvd μ ur) u
  rw[map_pow,eval_pow] at k
  exact pow_ne_zero _ rx k

/- The common pole yields simultaneous contact for all surviving labels.
Its extra numerator valuation comes from a single divisor of T. -/
include NL sd in
theorem pole64
  {f:Twin s} (m:Clip f T r U) (tp:TInput47 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1) (tx:(μ T).eval x=0) (ux:ordK(x,U)=0):
  t.net68 (some x)≤((if t.tier.e=14 then ((-4813/50):ℝ) else if t.tier.e=13 then 99/16 else 3)*ordK(x,T)+(if t.tier.e=14 then (6647/500:ℝ) else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))+unit60 t.tier.e*ordK(x,m.q):=by
  have z:token D (some x)=0:=by have := token_le D (some x);omega
  have ml:marksLow D T x=0:=by
   by_cases ongrid:∃j:I,point j=x
   case neg=>exact off_marksLow D T ongrid
   obtain ⟨j,rfl⟩:=ongrid
   rw[marksLow_eq,badgeLow,if_neg]
   rintro (k|ll)
   ·apply hx
    rw[token,marks_eq,badge,if_pos k]
   change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)=0 at tx
   rw[eval_map_apply] at tx
   exact ll.2 ((_root_.map_eq_zero_iff ι (ι).injective).mp tx)
  let p:=wage t.P t.Q (target D) (marksLow D T)
  have px:p (some x)=fun _=>0:=by
   funext i
   simp only[p,wage,ml,ite_self]
  have n:0< Fintype.card (↥t.labels):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  obtain ⟨c,div,fee⟩:=t.frame.shared60 n rfl t.tier.low t.tier.high (some x) (μ T)
    (t.raw NL (some x)) p px
  have ch:=m.finite t.ct tp aux x hx div
  obtain ⟨G,dG,dgc,formT⟩:=sd.valT
  have gn:μ T≠0:=(Polynomial.map_ne_zero_iff (ι).injective).mpr t.tn
  have gd:rootMultiplicity x G≤ordK(x,T):=(le_rootMultiplicity_iff gn).mpr
    ((pow_rootMultiplicity_dvd G x).trans dG)
  have va (i:↥t.labels):valueG W₀ H₀ 4 h₀ t.P t.Q (some x) i=
    4*ordK(x,T)+rootMultiplicity x G:=by
   rw[valueG,up,dn,form_place _ t.frame.hc (t.frame.sheet.pd i),orderSome (t.frame.fn i)]
   obtain ⟨C₀,M,cp,cm,eq⟩:=formT i
   exact valord60 x tx cp cm (t.frame.fn i) eq
  let N:ℝ:=Fintype.card (↥t.labels)
  let a':=valueG W₀ H₀ 4 h₀ t.P t.Q (some x)
  let k:=metric W₀ t.tier.G H₀ a h₀ t.P t.Q p (some x)
  have te:(∑i,(a' i:ℝ))=N*(4*ordK(x,T)+rootMultiplicity x G):=by
   simp only[a',va,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
     Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
  have kl (i j:↥t.labels):(ordK(x,T):ℝ)≤k i j:=by
   apply kernel60 t.P t.Q _ W₀ x _ sd.detT
   intro l
   rw[capV,va l]
   omega
  have ke:N*N*ordK(x,T)≤∑i,∑j,k i j:=by
   have k':=Finset.sum_le_sum (s:=Finset.univ) fun i _=>
     Finset.sum_le_sum (s:=Finset.univ) fun j _=>kl i j
   simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N,mul_assoc] using k'
  by_cases he:t.tier.e=14
  ·obtain ⟨c',dv,rate⟩:=t.frame.poleT67 n he (some x) (ordK(x,T)) (rootMultiplicity x G)
     (t.raw NL (some x)) p px va ke
   have ch':=m.finite t.ct tp aux x hx dv
   rw[ux,mul_zero,zero_add] at ch'
   let lead:=leadCost68 t.tier.e (chart W₀ t.tier.J A (some x))
   have alt:441/100*min (10*(ordK(x,T):ℝ)+3*rootMultiplicity x G+2*varG W₀ t.tier.G a (some x)) (14*ordK(x,T))≤lead+115*((1/N)^2*(∑i,∑j,k i j)-ordK(x,T)):=by
    let μ₀:=ordK(x,T)
    let M:=capV (valueG W₀ H₀ 4 h₀ t.P t.Q (some x)) (p (some x)) (varG W₀ t.tier.G a (some x))
    let L₀:=min (10*μ₀+3*rootMultiplicity x G+2*varG W₀ t.tier.G a (some x)) (14*μ₀)
    have cap (i:↥t.labels):μ₀+L₀≤M i:=by unfold M capV L₀ μ₀ <;>rw[va] <;>omega
    have dv (i:↥t.labels):X^μ₀∣dn t.Q (some x) i:=by
     rw[dn,uni,taylor_power_dvd]
     exact (pow_rootMultiplicity_dvd (μ T) x).trans (sd.den71 i)
    have nu (i:↥t.labels):(up W₀ t.P t.Q (some x) i).eval 0≠0:=by
     refine (t.frame.sheet.local_pair (some x) i).resolve_right (not_not.mpr ?_)
     rw[dn,uni,taylor_eval,zero_add]
     exact eval_eq_zero_of_dvd_of_eval_eq_zero (sd.den71 i) tx
    have val (i:↥t.labels):X^L₀∣Push.form (chart W₀ t.tier.J A (some x)) 14
      (up W₀ t.P t.Q (some x) i) (dn t.Q (some x) i):=by
     have hw:=t.raw NL (some x) i
     rw[he,show tord (μ T) (some x)=μ₀ from rfl] at hw
     apply (mul_dvd_mul_iff_left (pow_ne_zero (2*μ₀) X_ne_zero)).mp
     rw[←pow_add]
     refine dvd_trans (pow_dvd_pow _ ?_) hw
     rw[va]
     unfold L₀ μ₀
     omega
    have nz:(chart W₀ t.tier.J A (some x)).coeff 14≠0:=by
     rw[Push.chart,coeff_map]
     exact uni_ne (t.top68 he) 0 (some x)
    have h:=Fourteen73.fourteen _ _ _ M μ₀ 14 L₀ (min_le_right _ _) n cap nu dv val kl nz
    have w:(ordK(x,T):ℝ)≤(1/N)^2*(∑i,∑j,k i j):=by
     have pn:0<N:=by unfold N;exact_mod_cast n
     field_simp
     linarith only[ke]
    unfold lead leadCost68
    rw[if_pos he]
    change (L₀:ℝ)≤rootMultiplicity 0 ((chart W₀ t.tier.J A (some x)).coeff 14)+
      26*((1/N)^2*(∑i,∑j,k i j)-ordK(x,T)) at h
    unfold L₀ μ₀ at h
    push_cast at h
    linarith only[h,w,Nat.cast_nonneg (α:=ℝ) (rootMultiplicity 0 ((chart W₀ t.tier.J A (some x)).coeff 14))]
   have bound:=rate (ordK(x,m.q)) (Nat.cast_nonneg _) (by exact_mod_cast ch') gd lead (leadCost68_nonneg _ _) alt
   unfold lead at bound
   unfold net68 excess60
   simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,z,
    Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
   simp only[metric,px] at bound
   have drop (a b : ↥t.labels → ℕ) (u : ℕ) : capW a b u 0 = capV a b u := by
    funext i
    simp [capW]
   simp [he,unit60,drop] at bound ⊢
   have cn:μ (EuclideanDomain.gcd T (D.gj 0))≠0:=
    Polynomial.map_ne_zero (ne_zero_of_dvd_ne_zero t.tn (EuclideanDomain.gcd_dvd_left T (D.gj 0)))
   have hg:rootMultiplicity x G≤ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=
    (le_rootMultiplicity_iff cn).mpr ((pow_rootMultiplicity_dvd G x).trans dgc)
   have hg':(rootMultiplicity x G:ℝ)≤ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=by exact_mod_cast hg
   simp only[coe_mapRingHom] at hg'
   linarith! only [bound,hg']
  refine (t.leNet68 _).trans ?_
  simp only[if_neg he,zero_mul,add_zero]
  have pay:=earn60 t.tier.e t.tier.low t.tier.high N _ _ _ _ _ _ _ _ (by unfold N;exact_mod_cast n)
   (Nat.cast_nonneg _) (Nat.cast_nonneg _) te ke fee
  have e:(if t.tier.e=13 then 1/2 else 31/2)*(c:ℝ)+(if t.tier.e=13 then 16 else 19)*tord (μ T) (some x)+
    (if t.tier.e=13 then 33/2 else if t.tier.e=14 then 13 else 12)*rootMultiplicity x G-
    (if t.tier.e=13 then 429/16 else 44)*ordK(x,T)≤(if t.tier.e=13 then 99/16 else 3)*(ordK(x,T):ℝ)+unit60 t.tier.e*ordK(x,m.q):=by
   rw[show tord (μ T) (some x)=ordK(x,T) from rfl]
   rw[ux,mul_zero,zero_add] at ch
   have hc:3*(c:ℝ)≤3*ordK(x,T)+ordK(x,m.q):=by exact_mod_cast ch
   have hg:(rootMultiplicity x G:ℝ)≤ordK(x,T):=by exact_mod_cast gd
   unfold unit60
   split_ifs <;> linarith only[hc,hg,Nat.cast_nonneg (α:=ℝ) (ordK(x,T)),Nat.cast_nonneg (α:=ℝ) (ordK(x,m.q))]
  unfold excess60
  simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,z,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[k,metric,px] at pay
  exact pay.trans e

include NL sd in
theorem finiteShare60
  {f:Twin s} (m:Clip f T r U) (tp:TInput47 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.net68 (some x)≤(if x∈lowSet D then lowBase60 t.tier.e else 0)+
   ((if t.tier.e=13 then 17 else if t.tier.e=14 then 7131/250 else 55/2)*(ordK(x,U):ℝ)+((if t.tier.e=14 then ((-4813/50):ℝ) else if t.tier.e=13 then 99/16 else 3)*ordK(x,T)+(if t.tier.e=14 then (6647/500:ℝ) else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 336957/5000 else 40)*ordK(x,r)+unit60 t.tier.e*ordK(x,m.q)):=by
  by_cases h:(μ r).eval x=0
  ·have z:=t.rebate60 NL sd rn rt aux x h
   have nn:0≤(if x∈lowSet D then lowBase60 t.tier.e else 0):=by
    unfold lowBase60;split_ifs <;>norm_num
   have nn':0≤unit60 t.tier.e*ordK(x,m.q):=by unfold unit60;split_ifs<;>positivity
   have nn68:0≤(if t.tier.e=14 then (6647/500:ℝ) else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=by split<;>positivity
   linarith only[z,nn,nn',nn68]
  have h':ordK(x,r)=0:=rootMultiplicity_eq_zero h
  have uz:=clearAux64 ur h
  by_cases tx:(μ T).eval x=0
  ·have z:=t.pole64 NL sd m tp aux x hx tx uz
   have nn:0≤(if x∈lowSet D then lowBase60 t.tier.e else 0):=by
    unfold lowBase60;split_ifs <;>norm_num
   rw[h',uz,Nat.cast_zero,mul_zero,mul_zero,zero_add,sub_zero]
   exact z.trans (le_add_of_nonneg_left nn)
  have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
  have p:=t.finiteOne60 NL m tp rn aux x hx 0 (.inl rfl)
  simp only[h',uz,tz,Nat.cast_zero,mul_zero,zero_add,sub_zero,add_zero] at p ⊢
  have nn68:0≤(if t.tier.e=14 then (6647/500:ℝ) else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=by split<;>positivity
  linarith only [p,nn68]
theorem homeSum70:
 (∑x∈places t.W,t.home70 x)=∑x∈t.W.filter (fun x=>¬token D (some x)=1),t.home70 (some x):=by
 rw[places,Finset.sum_insert (by simp),Finset.sum_image
   (show Function.Injective (some:L→ Option L) from fun _ _ h=>Option.some.inj h).injOn,
   show t.home70 none=0 by simp[home70,zero70],zero_add,Finset.sum_filter]
 refine Finset.sum_congr rfl fun x _=>?_
 split
 ·rfl
 rename_i eq
 have z:token D (some x)=1:=not_not.mp eq
 have n:zero70 D (some x)≠1:=by
  by_cases h:∃i,point i=x
  ·obtain ⟨i,rfl⟩:=h
   rw[token,marks_eq,badge] at z
   rw[zero70,idle70_eq]
   split_ifs at z ⊢<;>omega
  rw[zero70,idle70_off D h];omega
 simp[home70,n]
def home71 (x:Option L):ℝ:=if t.tier.e=14 then t.home70 x else 0
theorem homeSum71:
 (∑x∈places t.W,t.home71 x)=∑x∈t.W.filter (fun x=>¬token D (some x)=1),t.home71 (some x):=by
 by_cases e:t.tier.e=14
 ·simpa only [home71,if_pos e] using t.homeSum70
 simp[home71,e]
include NL sd in
theorem finiteShare71
  {f:Twin s} (m:Clip f T r U) (tp:TInput47 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.net68 (some x)+t.home71 (some x)≤(if x∈lowSet D then lowBase60 t.tier.e else 0)+
   ((if t.tier.e=13 then 17 else if t.tier.e=14 then 7131/250 else 55/2)*(ordK(x,U):ℝ)+((if t.tier.e=14 then ((-4813/50):ℝ) else if t.tier.e=13 then 99/16 else 3)*ordK(x,T)+(if t.tier.e=14 then (6647/500:ℝ) else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 336957/5000 else 40)*ordK(x,r)+unit60 t.tier.e*ordK(x,m.q)):=by
  have fee:=t.finiteShare60 NL sd m tp rn ur rt aux x hx
  by_cases he:t.tier.e=14
  case neg=>simpa only[home71,if_neg he,add_zero] using fee
  by_cases h:T=1∧zero70 D (some x)=1
  case neg=>simpa only[home71,home70,if_pos he,if_neg h,add_zero] using fee
  by_cases gp:0<varG W₀ t.tier.G a (some x)
  case neg=>simpa only[home71,home70,if_pos he,if_pos h,if_neg gp,add_zero] using fee
  rw[home71,if_pos he,home70,if_pos h,if_pos he,if_pos gp]
  have on:∃i,point i=x:=by
    by_contra off
    have e:=h.2
    simp [zero70,idle70_off D off] at e
  have rx:(μ r).eval x≠0:=fun eq=>t.miss60 sd x eq on
  have tx:(μ T).eval x≠0:=by rw[h.1,map_one,eval_one];exact one_ne_zero
  have zero:marksLow D T x=0:=by
    obtain ⟨j,rfl⟩:=on
    have e:=h.2
    rw[zero70,idle70_eq] at e
    rw[marksLow_eq,badgeLow]
    split_ifs at e ⊢<;>omega
  have tx0:tord (μ T) (some x)=0:=rootMultiplicity_eq_zero tx
  obtain ⟨d,dv,p⟩:=t.unsiteIdle73 NL (some x) hx (by rintro y eq;obtain rfl:=Option.some.inj eq;exact zero)
    he tx0 gp x rfl h.2
  have bd:=m.finite t.ct tp aux x hx dv
  have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
  rw[clearAux64 ur rx,tz] at bd
  have bound:3*(d:ℝ)≤ordK(x,m.q):=by exact_mod_cast (by omega:3*d≤ordK(x,m.q))
  rw[show tord (μ T) (some x)=ordK(x,T) from rfl,tz] at p
  have nn:0≤(if x∈lowSet D then lowBase60 t.tier.e else 0):=by unfold lowBase60;split_ifs<;>norm_num
  rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx),tz,clearAux64 ur rx]
  have ng:=Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0))))
  rw[he] at nn
  norm_num[he,unit60,bonus71] at p ⊢
  simp only[coe_mapRingHom] at ng bound
  linarith only [p,nn,bound,ng]

/-- Every root of T is retained.  This equality allows the coefficient
of its degree to be negative in the global estimate. -/
theorem massT67 (tp:TInput47 D T):
 (∑x∈t.W.filter (fun x=>¬token D (some x)=1),ordK(x,T))=T.natDegree:=by
  have inc:(μ T).roots.toFinset⊆t.W.filter (fun x=>¬token D (some x)=1):=by
   intro x h
   have tx:(μ T).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp h)
   refine Finset.mem_filter.mpr ⟨by simp only[W,Finset.mem_union];tauto,?_⟩
   by_cases ongrid:∃j:I,point j=x
   case neg=>rw[token,off_marks D ongrid];omega
   obtain ⟨j,rfl⟩:=ongrid
   change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)=0 at tx
   rw[eval_map_apply] at tx
   have miss:¬2≤D.k j:=fun h=>tp.clear j h ((_root_.map_eq_zero_iff ι (ι).injective).mp tx)
   rw[token,marks_eq,badge,if_neg miss];omega
  have z:=sumRoot _ (μ T) inc
  rw[coe_mapRingHom,natDegree_map] at z
  exact z
/-- Sites where T vanishes have already been charged by pole64. In counting
the low-site allowance we keep only the complement of this set of sites. -/
private theorem unspent72 (D:KerD45Data) (T:K[X]) (S:Finset L):
    (S.filter (fun x=>x∈lowSet D ∧ (μ T).eval x≠0)).card+Tloss47 D T≤D.n1:=by
  let U:=Finset.univ.filter (fun j:I=>D.k j=1)
  let V:=U.filter (fun j=>T.eval (BinaryIRSProfile.domain j)=0)
  have e:V.card=Tloss47 D T:=by simp only[V,U,Finset.filter_filter,Tloss47]
  have h:S.filter (fun x=>x∈lowSet D ∧ (μ T).eval x≠0)⊆(U\V).image point:=by
    intro x hx
    obtain ⟨_,mem,ne⟩:=Finset.mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp mem
    refine Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,?_⟩,rfl⟩
    intro bad
    have y:=(Finset.mem_filter.mp bad).2
    apply ne
    change eval (ι (BinaryIRSProfile.domain i)) (T.map ι)=0
    rw[eval_map_apply,y,map_zero]
  have c:=(Finset.card_le_card h).trans Finset.card_image_le
  rw[← e]
  have hz:=Finset.card_sdiff_add_card_eq_card (show V⊆U from Finset.filter_subset _ _)
  unfold n1
  have ue:U.card=(Finset.univ.filter fun j:I=>D.k j=1).card:=rfl
  rw[←ue]
  omega
include NL sd in
theorem charged72
  {f:Twin s} (m:Clip f T r U) (tp:TInput47 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.net68 (some x)+t.home71 (some x)≤(if x∈lowSet D ∧ (μ T).eval x≠0 then lowBase60 t.tier.e else 0)+
   ((if t.tier.e=13 then 17 else if t.tier.e=14 then 7131/250 else 55/2)*(ordK(x,U):ℝ)+((if t.tier.e=14 then ((-4813/50):ℝ) else if t.tier.e=13 then 99/16 else 3)*ordK(x,T)+(if t.tier.e=14 then (6647/500:ℝ) else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 336957/5000 else 40)*ordK(x,r)+unit60 t.tier.e*ordK(x,m.q)):=by
  by_cases tx:(μ T).eval x=0
  ·have notr:(μ r).eval x≠0:=by
     intro rx
     have co:=rt.map μ
     obtain ⟨a,b,h⟩:=co
     apply_fun Polynomial.eval x at h
     rw[eval_add,eval_mul,eval_mul,tx,rx,mul_zero,mul_zero,add_zero,eval_one] at h
     exact zero_ne_one h
   have tr:T≠1:=by intro e;rw[e,map_one,eval_one] at tx;exact one_ne_zero tx
   have uz:=clearAux64 ur notr
   have p:=t.pole64 NL sd m tp aux x hx tx uz
   simp only[tx,ne_eq,not_true_eq_false,and_false,if_false,home71,home70,tr,
    false_and,ite_self,rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from notr),
    uz,Nat.cast_zero,mul_zero,sub_zero,add_zero,zero_add]
   exact p
  simpa only[tx,ne_eq,not_false_eq_true,and_true] using
    t.finiteShare71 NL sd m tp rn ur rt aux x hx
include NL sd in
theorem finiteJoined60
  {f:Twin s} (m:Clip f T r U) (tp:TInput47 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
  let S:=t.W.filter (fun x=>¬token D (some x)=1)
  ∃C₁:ℕ,(∑x∈S,t.net68 (some x))+(∑x∈S,t.home71 (some x))≤lowBase60 t.tier.e*D.n1-(if t.tier.e=14 then 62*(Tloss47 D T:ℝ) else 0)+
   (if t.tier.e=13 then 17 else if t.tier.e=14 then 7131/250 else 55/2)*U.natDegree+((if t.tier.e=14 then ((-4813/50):ℝ) else if t.tier.e=13 then 99/16 else 3)*T.natDegree+(if t.tier.e=14 then (6647/500:ℝ) else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 336957/5000 else 40)*r.natDegree+unit60 t.tier.e*(C₁:ℝ) ∧
   earmark D T r U+C₁+
   (∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))
   ≤f.E.natDegree+2*f.C0.natDegree:=by
  intro S₁
  have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
  refine ⟨∑x∈S₁,ordK(x,m.q),?_,?_⟩
  ·have a:=Finset.sum_le_sum (s:=S₁) (fun x hx=>t.charged72 NL sd m tp rn ur rt aux x (no x hx))
   have b:(∑x∈S₁,if x∈lowSet D ∧ (μ T).eval x≠0 then lowBase60 t.tier.e else 0)≤lowBase60 t.tier.e*D.n1-(if t.tier.e=14 then 62*(Tloss47 D T:ℝ) else 0):=by
    rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    have e:=unspent72 D T S₁
    have ee:(((S₁.filter (fun x=>x∈lowSet D ∧ (μ T).eval x≠0)).card:ℝ)+(Tloss47 D T:ℝ))≤D.n1:=by exact_mod_cast e
    by_cases he:t.tier.e=14
    ·rw[he,if_pos rfl,show lowBase60 14=641/10 by norm_num[lowBase60]]
     linarith only [ee,Nat.cast_nonneg (α:=ℝ) (Tloss47 D T)]
    simp only[if_neg he,sub_zero]
    exact mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) ee)
      (by unfold lowBase60;split_ifs<;>norm_num)
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Nat.cast_sum] at a
   have bound(p:K[X]):((∑x∈S₁,ordK(x,p):ℕ):ℝ)≤p.natDegree:=by exact_mod_cast Clip.ord_bound S₁ p
   have r':((∑x∈S₁,ordK(x,r):ℕ):ℝ)=r.natDegree:=by exact_mod_cast t.mass60 sd
   have tm:((∑x∈S₁,ordK(x,T):ℕ):ℝ)=T.natDegree:=by exact_mod_cast t.massT67 tp
   split_ifs at a b ⊢<;>linarith only[a,b,bound U,bound (EuclideanDomain.gcd T (D.gj 0)),tm,r']
  rw[add_assoc]
  exact (Nat.add_le_add_left (m.pool S₁ no) _).trans m.deg.le
theorem mergeJoined60 (u b t i a h j f n e c g v q l:ℕ)
  (x y:ℝ) (k:ℕ)
  (fee:x≤lowBase60 k*n-(if k=14 then 62*(j:ℝ) else 0)+(if k=13 then 17 else if k=14 then 7131/250 else 55/2)*u+((if k=14 then ((-4813/50):ℝ) else if k=13 then 99/16 else 3)*t+(if k=14 then (6647/500:ℝ) else 0)*g)-(if k=13 then 429/16 else if k=14 then 336957/5000 else 40)*b+unit60 k*(q:ℝ))
  (fin:12*b+7*u+18*t+5*g+5*j+q+l≤e+2*c)
  (sky:y≤(if k=13 then 20 else if k=14 then 14 else 27)*(v:ℝ))
  (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ)≤7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
  y+x+unit60 k*(l:ℝ)≤(if k=13 then 17 else if k=14 then 7131/250 else 55/2)*(u:ℝ)+(if k=14 then 10 else 15)*unit60 k*i+((if k=14 then ((-4813/50):ℝ) else if k=13 then 99/16 else 3)*t+(if k=14 then (6647/500:ℝ) else 0)*g)-(if k=13 then 429/16 else if k=14 then 336957/5000 else 40)*b+
  unit60 k*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j)+lowBase60 k*n-(if k=14 then 62*(j:ℝ) else 0):=by
  have r:3*(v:ℤ)+q+l≤15*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have r':3*(v:ℝ)+q+l≤15*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast r
  have rSky:2*(v:ℤ)+q+l≤10*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have rSky':2*(v:ℝ)+q+l≤10*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast rSky
  unfold unit60 at fee ⊢
  split_ifs at fee sky ⊢<;> (try omega) <;>linarith only[fee,sky,r',rSky',Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) v]
include NL sd in
theorem unmarkedJoined60
  (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (nativeHighSites D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:JetRoof48 D ix) (M:Mirror49 D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
  ((∑x∈(places t.W).filter (fun x=>¬token D x=1),t.net68 x)+(∑x∈places t.W,t.home71 x))+
   unit60 t.tier.e*((∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   ≤(if t.tier.e=13 then 17 else if t.tier.e=14 then 7131/250 else 55/2)*(U.natDegree:ℝ)+(if t.tier.e=14 then 10 else 15)*unit60 t.tier.e*ix+((if t.tier.e=14 then ((-4813/50):ℝ) else if t.tier.e=13 then 99/16 else 3)*T.natDegree+(if t.tier.e=14 then (6647/500:ℝ) else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 336957/5000 else 40)*r.natDegree+
   unit60 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*HeightSlack47 D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Tloss47 D T)+lowBase60 t.tier.e*D.n1-(if t.tier.e=14 then 62*(Tloss47 D T:ℝ) else 0):=by
  obtain ⟨m⟩:=clip_of f fc tp jet t.ct nodes rn un ur rt cp d
  obtain ⟨q,fee,fin⟩:=t.finiteJoined60 NL sd m tp rn ur rt aux
  obtain ⟨v,dv,sky⟩:=t.unsite60 NL none (by rw[token];omega) (by simp)
  rw[show tord (μ T) none=0 from rfl,Nat.cast_zero,mul_zero,add_zero] at sky
  have u:=roof_raised51 f H M t.ct dv
  rw[t.unmarkedSplit68,t.homeSum71,add_assoc (t.net68 none)]
  exact mergeJoined60 U.natDegree r.natDegree T.natDegree ix (cost D) (HeightSlack47 D ix)
   (Tloss47 D T) D.n0 D.n1 f.E.natDegree f.C0.natDegree (EuclideanDomain.gcd T (D.gj 0)).natDegree
   v q _ _ _ t.tier.e fee fin sky u
include NL sd in
theorem pricedJoined60
  (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (nativeHighSites D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:JetRoof48 D ix) (M:Mirror49 D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0):
  (∑x∈places t.W,t.net68 x)+(∑x∈places t.W,t.home71 x)
   ≤(if t.tier.e=13 then 17 else if t.tier.e=14 then 7131/250 else 55/2)*(U.natDegree:ℝ)+(if t.tier.e=14 then 10 else 15)*unit60 t.tier.e*ix+((if t.tier.e=14 then ((-4813/50):ℝ) else if t.tier.e=13 then 99/16 else 3)*T.natDegree+(if t.tier.e=14 then (6647/500:ℝ) else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 336957/5000 else 40)*r.natDegree+
   unit60 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*HeightSlack47 D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Tloss47 D T)+
   tag60 t.tier.e*(tags47 D).card+(if t.tier.e=14 then 33 else 37)*D.n3+lowBase60 t.tier.e*D.n1-(if t.tier.e=14 then 62*(Tloss47 D T:ℝ) else 0):=by
  have a:=t.unmarkedJoined60 NL sd f fc tp jet nodes rn un ur rt cp d H M aux
  have b:=t.markedSum71 NL clear f
  have c:=Finset.sum_filter_add_sum_filter_not (s:=places t.W)
    (fun x=>token D x=1) (t.net68)
  linarith only[a,b,c]
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end EarlierProof

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
variable {m:Measure L} {g B:L[X][X]} {d e:ℕ}
section
open B6401ContactKerD B6407Prefix Sections51.Grove
variable {I:Type} [Fintype I] [Infinite L] {P Q:I→ L[X]}
namespace Outside
theorem billedFar60 {v:ℕ} (pos:0< Fintype.card I)
  (lo:13≤ e) (hi:e≤15) (hd:g.natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant g B 4 e ≠0) (hn:g.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (qu:∀i,(Q i).eval 0≠0)
  (fn:∀i,form g 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form g 4 (P i) (Q i))+2*v) ∣form B e (P i) (Q i))
  (low:(g.coeff 4).eval 0=0) (top:(B.coeff e).eval 0=0):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form g 4 (P i) (Q i))
  let M:=capV a (fun _=>0) v
  6*(zFlex60 e/n)*(∑i,(a i:ℝ))+recovery60 e*v-
   rootMultiplicity 0 (resultant g B 4 e)-3*(zFlex60 e/n)^2*(∑i,∑j,kernel P Q M i j)≤ -1:=by
  intro n a M
  have re:Repair g B e P Q a (fun _=>0) 0 (2*v) 0 0:=
   ⟨.inl (fun _=>rfl),hd,bd,rn,.inl hn,fun p=>⟨rfl,vp (by omega)⟩,qn,
    fun i=>.inr (qu i),fn,fun i=>rfl,raw,fun h=>by omega⟩
  have cap (i:I):3*a i+2*v+0*0≤ M i:=by simp[M,capV]
  have data:Inputs g B 4 e P Q a (demand a (fun _=>0) (2*v) 0) M:=by
   simpa only [pow_zero,C_1,one_mul] using re.inputs cap
  have fr (hv:0<2*v):B.map (evalRingHom 0)≠0∧Seal g B 4 e P Q a (demand a (fun _=>0) (2*v) 0):=by
   refine ⟨vp (by omega),?_⟩
   intro i
   refine ⟨B,bd,by simp,rfl,fun _=>rfl,fun j _=>?_⟩
   rw[show 2*a j+demand a (fun _=>0) (2*v) 0 j=3*a j+2*v by unfold demand;omega]
   exact raw j
  have sh:fan54 P Q (fun _=>0) 3:=
   ⟨∅,by simp,fun _=>0,fun _ h=>False.elim (Nat.zero_ne_one h),fun _ _ h=>False.elim (Nat.zero_ne_one h)⟩
  have q:=data.tangentFar60 (fun _=>by simp) sh re.trial (V:=2*v) (c:=0) (fun i=>rfl) fr
    hd hn low top qu 0 (zFlex60 e/n) (by norm_num)
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero,
   mul_zero,zero_mul,zero_pow (by decide:(2:ℕ)≠0),sub_zero,add_zero] at q
  have w:=fee68 (n:=n) (credit:=0) (z:=zFlex60 e) (a:=∑i,(a i:ℝ)) (b:=∑i,(a i:ℝ)) (c:=0) (t:=0) (v:=v)
    (K:=∑i,∑j,kernel P Q M i j) (by unfold n;exact_mod_cast pos) 0 (le_refl _) (.inl ⟨rfl,rfl⟩) lo hi (2*v) 0
    (by simp) (.inr rfl) (by omega) (R:=(rootMultiplicity 0 (resultant g B 4 e):ℝ)-1)
    (S:=(rootMultiplicity 0 (resultant g B 4 e):ℝ)-1) (by simp) (by simpa only [Nat.sub_zero,n] using q)
  simp only[Nat.cast_zero,mul_zero,add_zero] at w
  have wp:0≤(if e=13 ∧ (if e=13 then (24:ℝ) else 28) =19 then 8 else if e=14 ∧ (if e=13 then (24:ℝ) else 28)=14 ∧ True then 8 else 0)*(v:ℝ):=by split_ifs<;>positivity
  linarith only[w,wp]
end Outside
namespace Frame
variable {w G H J:ℕ} {h:L[X][X]} (f:Frame w G H J e g h B P Q)
include f in
theorem far60 (pos:0< Fintype.card I) (lo:13≤ e) (hi:e≤15) (x:Option L)
  (raw:∀i,X^(3*valueG w H 4 h P Q x i+2*varG w G g x) ∣
   form (chart w J B x) e (up w P Q x i) (dn Q x i))
  (qu:∀i,(dn Q x i).eval 0≠0)
  (low:((chart w H h x).coeff 4).eval 0=0) (top:((chart w J B x).coeff e).eval 0=0)
  (prim:(chart w H h x).map (evalRingHom 0)≠0)
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0):
  let n:ℝ:=Fintype.card I
  6*(zFlex60 e/n)*(∑i,(valueG w H 4 h P Q x i:ℝ))+recovery60 e*varG w G g x-
   varRes w H J e h B x-3*(zFlex60 e/n)^2*(∑i,∑j,metric w G H g h P Q p x i j)≤ -1:=by
  have n:=chart_ne f.hSheet.gn w H x
  have bd:(chart w J B x).natDegree≤ e:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (infinity_ordinate _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact (chart_ne bn w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have rn:=f.chart_rn x
  have fn (i:I):form (chart w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,form_place 4 f.hc (f.sheet.pd i)]
   exact uni_ne (f.fn i) _ _
  unfold metric
  rw[pe]
  exact Outside.billedFar60 pos lo hi hd bd rn prim (f.posPrim x)
    (fun i=>uni_ne (f.sheet.qn i) _ _) qu fn raw low top
end Frame
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial B6401ContactKerD
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
theorem topDiv60 {h f B g:BiPoly L} (j:Jet51 h f B g)
  (hd:h.natDegree=4) (fd:f.natDegree≤5) (bd:B.natDegree≤13)
  (ad:g.natDegree=0) (mid:∃b:L[X],b≠0∧hasseDeriv 2 h=C b):
  h.coeff 4∣B.coeff 13:=by
  obtain ⟨b,_,hy⟩:=mid
  have dv:h∣B.derivative+g^2*(f^2*hasseDeriv 2 h):=by
    obtain ⟨a,e⟩:=j.aligned
    unfold J51 at e
    refine ⟨g^2*a-(D51 h f g)^2-g^2*(h*Hxx51 h+f*dXBi h.derivative),?_⟩
    linear_combination e
  rw[hy] at dv
  let p:=g^2*(f^2*C b)
  have dp:p.natDegree≤10:=by
    calc
     _≤(g^2).natDegree+(f^2*C b).natDegree:=natDegree_mul_le
     _≤2*g.natDegree+(2*f.natDegree+(C b).natDegree):=by
       rw[natDegree_pow]
       exact Nat.add_le_add_left (natDegree_mul_le.trans (by rw[natDegree_pow])) _
     _≤10:=by rw[ad,natDegree_C];omega
  let z:=B.derivative+p
  have zd:z.natDegree≤12:=by
    exact natDegree_add_le _ _ |>.trans (max_le ((natDegree_derivative_le B).trans (by omega)) (by omega))
  have d:h.coeff 4∣z.coeff 12:=by
   rcases lt_or_eq_of_le zd with less|eq
   ·rw[coeff_eq_zero_of_natDegree_lt less];exact dvd_zero _
   change h∣z at dv
   rw[←hd,←eq]
   change h.leadingCoeff∣z.leadingCoeff
   obtain ⟨q,hq⟩:=dv
   rw[hq,leadingCoeff_mul];exact dvd_mul_right _ _
  have one:(↑(13:ℕ):L[X])=1:=by rw[CharTwo.natCast_eq_mod];norm_num
  unfold z at d
  rw[coeff_add,coeff_eq_zero_of_natDegree_lt (dp.trans_lt (by decide:10<12)),add_zero,
    coeff_derivative,←Nat.cast_succ,show Nat.succ 12=13 from rfl,one,mul_one] at d
  exact d
end ProximityPrize.SubmissionBinaryLower.Darboux51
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
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
open Projective47
theorem leadingDiv60 {A a:BiPoly K} {V:Finset RatK}
  (t:Survey D T ix b dL (a.map μ) (A.map μ)) (f:Twin s)
  (recov:Recovered d D.f1 D.f0 A a 1300 V) (he:t.tier.e=13):
  μ (D.gj 2)∣(A.map μ).coeff 13:=by
  have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
  have ad:a.natDegree=0:=(natDegree_map_eq_of_injective mi a).symm.trans t.tier.gd
  have bd:A.natDegree≤13:=(natDegree_map_eq_of_injective mi A).symm.trans_le (t.tier.bd.trans he.le)
  have fd:D.f0.natDegree≤5:=(natDegree_map_eq_of_injective mi D.f0).symm.trans_le t.ct.fc
  have h:=topDiv60 recov.jet D.f1_natDegree_eq fd bd ad (hmid44 f)
  rw[show D.f1.coeff 4=D.gj 2 from D.f1_coeff_even 2] at h
  rw[coeff_map]
  exact map_dvd μ h
include NL in
theorem farPoint60 (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13)
  (x:L) (off:¬∃i,point i=x) (tx:(μ T).eval x≠0)
  (vx:(μ (D.gj 2)).eval x=0)
  (pr:(chart W₀ H₀ h₀ (some x)).map (evalRingHom 0)≠0):
  t.excess60 (some x)≤ -1:=by
  have tok:token D (some x)=0:=by rw[token,off_marks D off]
  let p:=wage t.P t.Q (target D) (marksLow D T)
  have px:p (some x)=fun _=>0:=by
   funext i
   simp only[p,wage,off_marksLow D T off,ite_self]
  have n:0< Fintype.card (↥t.labels):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  have hh:(h₀).coeff 4=μ (D.gj 2):=by rw[coeff_map,show D.f1.coeff 4=D.gj 2 from D.f1_coeff_even 2]
  have qu (i:↥t.labels):(dn t.Q (some x) i).eval 0≠0:=by
   obtain ⟨R,dv,_,_,cop⟩:=t.clean i
   have rn: R.eval x≠0:=by
    refine (pair_good cop x).resolve_right ?_
    rw[hh,eval_mul,vx,zero_mul];simp
   rw[dn,uni,taylor_eval,zero_add]
   intro e
   have w:=eval_eq_zero_of_dvd_of_eval_eq_zero dv e
   rw[eval_mul] at w
   exact mul_ne_zero rn tx w
  have low:((chart W₀ H₀ h₀ (some x)).coeff 4).eval 0=0:=by
    rw[Push.chart,coeff_map,hh]
    change (taylor x _).eval 0=0
    rw[taylor_eval,zero_add];exact vx
  have top:((chart W₀ t.tier.J A (some x)).coeff t.tier.e).eval 0=0:=by
    rw[Push.chart,coeff_map,he]
    change (taylor x _).eval 0=0
    rw[taylor_eval,zero_add];exact eval_eq_zero_of_dvd_of_eval_eq_zero div vx
  have pay:=t.frame.far60 n t.tier.low t.tier.high (some x)
   (by
    intro i
    have w:=t.raw NL (some x) i
    rw[show tord (μ T) (some x)=0 from rootMultiplicity_eq_zero tx,mul_zero,pow_zero,one_mul] at w
    exact w) qu low top pr p px
  unfold excess60
  simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,tok,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[metric,px] at pay
  exact pay
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitFlexFarSite60

section UnitFlexFarSum60
section EarlierProof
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
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
def remote60 (D:KerD45Data) (r T:K[X]):Finset L:=
 (μ (D.gj 2)).roots.toFinset.filter fun x=>((¬∃i,point i=x)∨(∃i,point i=x∧D.k i=1))∧(μ r).eval x≠0∧(μ T).eval x≠0
theorem remoteCard60 (un:U≠0) (tn:T≠0) (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V):
  (denominator (D.gj 2)).natDegree≤(remote60 D r T).card+
    ((tags47 D).card+D.n0)+U.natDegree+T.natDegree:=by
  let O:=(μ (D.gj 2)).roots.toFinset
  let L₀:=Finset.univ.filter fun i:I=>D.k i=0
  let G:=((tags47 D) ∪ L₀).image point
  have upper:G.card≤(tags47 D).card+D.n0:=by
   unfold G n0
   exact Finset.card_image_le.trans (Finset.card_union_le (tags47 D) L₀)
  have mass:(denominator (D.gj 2)).natDegree≤O.card:=by
   rw[reduced_leading_degree_eq_odd_sum ι (D.gj 2) D.g2_ne_zero O (Finset.Subset.refl _)]
   exact (Finset.sum_le_sum (fun x (_:x∈O)=>show ((D.gj 2).map ι).rootMultiplicity x%2≤1 by omega)).trans (by simp)
  have sub:O⊆remote60 D r T∪G∪(μ U).roots.toFinset∪(μ T).roots.toFinset:=by
   intro x hx
   by_cases tx:(μ T).eval x=0
   ·exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
     ((mem_roots ((Polynomial.map_ne_zero_iff (ι).injective).mpr tn)).mpr tx))
   apply Finset.mem_union_left
   by_cases rx:(μ r).eval x=0
   ·obtain ⟨V,eq,cp⟩:=aux
    have vg:(μ (D.gj 2)).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
    have nv:(μ V).eval x≠0:=by
     intro hv
     obtain ⟨m,n,e⟩:=cp.map μ
     have g:=congrArg (eval x) e
     simp only [eval_add,eval_mul,rx,hv,mul_zero,add_zero,eval_one] at g
     exact zero_ne_one g
    rw[eq,map_mul,eval_mul] at vg
    exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
     ((mem_roots ((Polynomial.map_ne_zero_iff (ι).injective).mpr un)).mpr ((mul_eq_zero.mp vg).resolve_right nv)))
   apply Finset.mem_union_left
   by_cases st:∃i,point i=x
   case neg=>exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,.inl st,rx,tx⟩)
   obtain ⟨i,rfl⟩:=st
   by_cases low:D.k i=1
   ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,.inr ⟨i,rfl,low⟩,rx,tx⟩)
   apply Finset.mem_union_right
   refine Finset.mem_image.mpr ⟨i,?_,rfl⟩
   have q:((D.gj 2).map ι).eval (point i)=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
   rw[point,eval_map_apply] at q
   have h:(D.gj 2).eval (BinaryIRSProfile.domain i)=0:=((_root_.map_eq_zero_iff ι (ι).injective).mp q)
   simp only[L₀,tags47,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,h,and_true,true_and]
   omega
  have roots (p:K[X]):(μ p).roots.toFinset.card≤p.natDegree:=
   (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw[coe_mapRingHom,natDegree_map]))
  refine mass.trans ((Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (roots T))))
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add_left upper _)) (roots U))
theorem remoteSet60 (r:K[X]):
  remote60 D r T⊆t.W.filter (fun x=>¬token D (some x)=1):=by
  intro x hx
  obtain ⟨m,off,_⟩:=Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨t.leading60 m,?_⟩
  rcases off with off|⟨i,rfl,lo⟩
  ·rw[token,off_marks D off];omega
  rw[token,marks_eq,badge,if_neg (by omega:¬2≤D.k i)]
  omega
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end EarlierProof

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
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
set_option maxHeartbeats 2000000
variable {ℓ:ℕ} (sd:Joined60 D T r U ℓ t.P t.Q)
include NL in
theorem regularUnmarked70
  (he:t.tier.e=13) (ur:U∣r^98000) {f:Twin s} (m:Clip f T r U) (tp:TInput47 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1)
  (rx:(μ r).eval x≠0) (tx:(μ T).eval x≠0) (zero:marksLow D T x=0):
  t.excess60 (some x)+29/2*(varG W₀ t.tier.G a (some x):ℝ)+(ordK(x,m.q):ℝ)/3≤
   unit60 t.tier.e*ordK(x,m.q):=by
  obtain ⟨d,dv,p⟩:=t.unsite70 NL (some x) hx (by rintro y eq;obtain rfl:=Option.some.inj eq;exact zero)
  have b:=m.finite t.ct tp aux x hx dv
  have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
  rw[clearAux64 ur rx,tz] at b
  have bd:3*(d:ℝ)≤ordK(x,m.q):=by exact_mod_cast (by omega:3*d≤ordK(x,m.q))
  rw[t.net13 he,show tord (μ T) (some x)=ordK(x,T) from rfl,tz] at p
  norm_num[he,unit60] at bd p ⊢
  linarith only [bd,p,Nat.cast_nonneg (α:=ℝ) d]

include NL sd in
theorem finiteFarOne60
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13) (ur:U∣r^98000) (rt:IsCoprime r T)
  {f:Twin s} (m:Clip f T r U) (tp:TInput47 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.excess60 (some x)+t.home70 (some x)+(if x∈remote60 D r T then (1:ℝ) else 0)≤(if x∈lowSet D then lowBase60 t.tier.e else 0)+
   ((if t.tier.e=13 then 17 else 55/2)*(ordK(x,U):ℝ)+(if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then 99/16 else 3)*ordK(x,T)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 121851/2000 else 40)*ordK(x,r)+unit60 t.tier.e*ordK(x,m.q)) :=by
  have fee:=t.finiteShare60 NL sd m tp rn ur rt aux x hx
  rw[t.net13 he] at fee
  simp only [if_pos he,if_neg (show t.tier.e≠14 by omega),zero_mul,add_zero] at fee ⊢
  split
  case isFalse=>
   rw[add_zero,home70]
   split
   case isFalse=>simpa using fee
   rename_i h
   have on:∃i,point i=x:=by
    by_contra off
    have e:=h.2
    simp [zero70,idle70_off D off] at e
   have rx:(μ r).eval x≠0:=fun eq=>t.miss60 sd x eq on
   have tx:(μ T).eval x≠0:=by rw[h.1,map_one,eval_one];exact one_ne_zero
   have zero:marksLow D T x=0:=by
    obtain ⟨j,rfl⟩:=on
    have e:=h.2
    rw[zero70,idle70_eq] at e
    rw[marksLow_eq,badgeLow]
    split_ifs at e ⊢<;>omega
   have p:=t.regularUnmarked70 NL he ur m tp aux x hx rx tx zero
   rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx),
     rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),clearAux64 ur rx]
   have nn:0≤(if x∈lowSet D then lowBase60 t.tier.e else 0):=by unfold lowBase60;split_ifs<;>norm_num
   simp only[Nat.cast_zero,mul_zero,zero_add,sub_zero]
   rw[if_neg (show t.tier.e≠14 by omega),show bonus71 t.tier.e=29/2 by simp[bonus71,he]]
   linarith only[p,nn,Nat.cast_nonneg (α:=ℝ) (ordK(x,m.q))]
  case isTrue h=>
   obtain ⟨hi,off,rx,tx⟩:=Finset.mem_filter.mp h
   have vx:(μ (D.gj 2)).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp hi)
   have free:t.home70 (some x)=0:=by
    rcases off with o|⟨j,rfl,kj⟩
    ·simp[home70,zero70,idle70_off D o]
    simp[home70,zero70,idle70_eq,kj]
   rw[free,add_zero]
   rcases off with off|⟨j,rfl,kj⟩
   case inr=>
    have cl:T.eval (BinaryIRSProfile.domain j)≠0:=by
     change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0 at tx
     rw[eval_map_apply] at tx
     exact (_root_.map_ne_zero_iff ι ι.injective).mp tx
    have p:=t.finiteOne60 NL m tp rn aux _ hx 1 (.inr ⟨rfl,vx,he,div,j,rfl,kj,cl⟩)
    rw[t.net13 he] at p
    have ze:ordK(point j,r)=0:=rootMultiplicity_eq_zero rx
    have zt:ordK(point j,T)=0:=rootMultiplicity_eq_zero tx
    have zu:=clearAux64 ur rx
    simp only[ze,zt,zu,Nat.cast_zero,mul_zero,zero_add,sub_zero,add_zero] at p ⊢
    linarith only[p,Nat.cast_nonneg (α:=ℝ) (ordK(point j,m.q))]
   have ux:(μ U).eval x≠0:=by
     intro u
     have k:=eval_eq_zero_of_dvd_of_eval_eq_zero (map_dvd μ ur) u
     rw[map_pow,eval_pow] at k
     exact pow_ne_zero _ rx k
   by_cases p:(Push.chart W₀ H₀ h₀ (some x)).map (evalRingHom 0)≠0
   ·have z:=t.farPoint60 NL he div x off tx vx p
    rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx)]
    refine le_trans (b:=0) (by linarith only[z]) ?_
    rw[Nat.cast_zero,mul_zero,sub_zero]
    rw[he];unfold unit60 lowBase60;norm_num;split_ifs <;>positivity
   have cv:(C (X^1):BiPoly L)∣Push.chart W₀ H₀ h₀ (some x):=by
    rw[pow_one]
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have b:=congrArg (·.coeff i) (not_not.mp p)
    rw[coeff_map,coe_evalRingHom,coeff_zero] at b
    rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact b
   have k:=m.finite t.ct tp aux x hx cv
   rw[rootMultiplicity_eq_zero (show ¬(μ U).IsRoot x from ux),
    rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx)] at k
   have q:(3:ℝ)≤ordK(x,m.q):=by exact_mod_cast (by omega:3≤ordK(x,m.q))
   have pay:=t.regularUnmarked70 NL he ur m tp aux x hx rx tx (off_marksLow D T off)
   have nn:0≤(if x∈lowSet D then lowBase60 t.tier.e else 0):=by unfold lowBase60;split_ifs<;>norm_num
   rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx),
     rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),clearAux64 ur rx]
   simp only[Nat.cast_zero,mul_zero,zero_add,sub_zero]
   linarith only[nn,pay,q,Nat.cast_nonneg (α:=ℝ) (varG W₀ t.tier.G a (some x))]
include NL sd in
theorem finiteFar60
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13) (ur:U∣r^98000) (rt:IsCoprime r T)
  {f:Twin s} (m:Clip f T r U) (tp:TInput47 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
  let S:=t.W.filter (fun x=>¬token D (some x)=1)
  ∃C₁:ℕ,(∑x∈S,(t.excess60 (some x)+t.home70 (some x)))+(remote60 D r T).card≤lowBase60 t.tier.e*D.n1+
   (if t.tier.e=13 then 17 else 55/2)*U.natDegree+(if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then 99/16 else 3)*T.natDegree-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+unit60 t.tier.e*(C₁:ℝ) ∧
   earmark D T r U+C₁+
   (∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))
   ≤f.E.natDegree+2*f.C0.natDegree:=by
  intro S₁
  have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
  refine ⟨∑x∈S₁,ordK(x,m.q),?_,?_⟩
  ·have a:=Finset.sum_le_sum (s:=S₁) (fun x hx=>t.finiteFarOne60 NL sd he div ur rt m tp rn aux x (no x hx))
   rw[Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (t.remoteSet60 r),Finset.sum_const,nsmul_eq_mul,mul_one] at a
   have b:(∑x∈S₁,if x∈lowSet D then lowBase60 t.tier.e else 0)≤lowBase60 t.tier.e*D.n1:=by
    rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by unfold lowBase60;split_ifs<;>norm_num)
    have c:S₁.filter (fun x=>x∈lowSet D)⊆lowSet D:=fun _ h=>(Finset.mem_filter.mp h).2
    apply Nat.cast_le.mpr
    refine (Finset.card_le_card c).trans ?_
    unfold lowSet n1
    exact Finset.card_image_le
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum,←Nat.cast_sum] at a
   have bound(p:K[X]):((∑x∈S₁,ordK(x,p):ℕ):ℝ)≤p.natDegree:=by exact_mod_cast Clip.ord_bound S₁ p
   have r':((∑x∈S₁,ordK(x,r):ℕ):ℝ)=r.natDegree:=by exact_mod_cast t.mass60 sd
   have tm:((∑x∈S₁,ordK(x,T):ℕ):ℝ)=T.natDegree:=by exact_mod_cast t.massT67 tp
   simp only [Finset.sum_add_distrib]
   split_ifs at a ⊢<;>linarith only[a,b,bound U,tm,r']
  rw[add_assoc]
  exact (Nat.add_le_add_left (m.pool S₁ no) _).trans m.deg.le
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitFlexFarSum60

section UnitFlexSolve60
section EarlierProof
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
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
set_option maxHeartbeats 2000000
variable {ℓ:ℕ} (sd:Joined60 D T r U ℓ t.P t.Q)
theorem mergeRemote60 (u b t i a h j f n e c g v q l:ℕ)
  (x y:ℝ) (remote:ℕ) (k:ℕ)
  (fee:x+remote≤lowBase60 k*n+(if k=13 then 17 else 55/2)*u+(if k=14 then (-15:ℝ) else if k=13 then 99/16 else 3)*t-(if k=13 then 429/16 else if k=14 then 121851/2000 else 40)*b+unit60 k*(q:ℝ) )
  (fin:12*b+7*u+18*t+5*g+5*j+q+l≤e+2*c)
  (sky:y≤(if k=13 then 20 else if k=14 then 14 else 27)*(v:ℝ))
  (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ)≤7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
  y+x+remote+unit60 k*(l:ℝ)≤(if k=13 then 17 else 55/2)*(u:ℝ)+(if k=14 then 10 else 15)*unit60 k*i+(if k=14 then (-15:ℝ) else if k=13 then 99/16 else 3)*t-(if k=13 then 429/16 else if k=14 then 121851/2000 else 40)*b+
  unit60 k*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j)+lowBase60 k*n:=by
  have r:3*(v:ℤ)+q+l≤15*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have r':3*(v:ℝ)+q+l≤15*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast r
  have rSky:2*(v:ℤ)+q+l≤10*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have rSky':2*(v:ℝ)+q+l≤10*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast rSky
  unfold unit60 at fee ⊢
  split_ifs at fee sky ⊢<;> (try omega) <;>linarith only[fee,sky,r',rSky',Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) v]
include NL sd in
theorem unmarkedFar60
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (nativeHighSites D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:JetRoof48 D ix) (M:Mirror49 D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
  (∑x∈(places t.W).filter (fun x=>¬token D x=1),t.excess60 x)+(∑x∈places t.W,t.home70 x)+
   unit60 t.tier.e*((∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   ≤(if t.tier.e=13 then 17 else 55/2)*(U.natDegree:ℝ)+(if t.tier.e=14 then 10 else 15)*unit60 t.tier.e*ix+(if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then 99/16 else 3)*T.natDegree-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+
   unit60 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*HeightSlack47 D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Tloss47 D T)+lowBase60 t.tier.e*D.n1+
   ((tags47 D).card+
       D.n0+U.natDegree+T.natDegree-(denominator (D.gj 2)).natDegree):=by
  obtain ⟨m⟩:=clip_of f fc tp jet t.ct nodes rn un ur rt cp d
  obtain ⟨q,fee,fin⟩:=t.finiteFar60 NL sd he div ur rt m tp rn aux
  obtain ⟨v,dv,sky⟩:=t.unsite60 NL none (by rw[token];omega) (by simp)
  rw[t.net13 he,show tord (μ T) none=0 from rfl,Nat.cast_zero,mul_zero,add_zero] at sky
  have u:=roof_raised51 f H M t.ct dv
  rw[t.unmarkedSplit60,t.homeSum70]
  have z:=mergeRemote60 U.natDegree r.natDegree T.natDegree ix (cost D) (HeightSlack47 D ix)
   (Tloss47 D T) D.n0 D.n1 f.E.natDegree f.C0.natDegree (EuclideanDomain.gcd T (D.gj 0)).natDegree
   v q _ _ _ (remote60 D r T).card t.tier.e fee fin sky u
  have rem:((denominator (D.gj 2)).natDegree:ℝ)≤(remote60 D r T).card+
    (((tags47 D).card:ℝ)+D.n0)+U.natDegree+T.natDegree:=by
   exact_mod_cast remoteCard60 un t.tn aux (D:=D)
  rw[Finset.sum_add_distrib] at z
  linarith only[z,rem,Nat.cast_nonneg (α:=ℝ) (∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))]
include NL sd in
theorem pricedFar60
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (nativeHighSites D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:JetRoof48 D ix) (M:Mirror49 D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0):
  (∑x∈places t.W,t.excess60 x)+(∑x∈places t.W,t.home70 x)
   ≤(if t.tier.e=13 then 17 else 55/2)*(U.natDegree:ℝ)+(if t.tier.e=14 then 10 else 15)*unit60 t.tier.e*ix+(if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then 99/16 else 3)*T.natDegree-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+
   unit60 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*HeightSlack47 D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Tloss47 D T)+
   tag60 t.tier.e*(tags47 D).card+(if t.tier.e=14 then 37 else 37)*D.n3+lowBase60 t.tier.e*D.n1+
   ((tags47 D).card+
       D.n0+U.natDegree+T.natDegree-(denominator (D.gj 2)).natDegree):=by
  have a:=t.unmarkedFar60 NL sd he div f fc tp jet nodes rn un ur rt cp d H M aux
  have b:=t.markedSum60 NL clear f
  have c:=Finset.sum_filter_add_sum_filter_not (s:=places t.W)
    (fun x=>token D x=1) (t.excess60)
  linarith only[a,b,c]
include NL sd in
theorem global60 (gift:ℝ) (valid:t.Gift70 ℓ gift)
  (top:t.tier.e=13→μ (D.gj 2)∣A.coeff 13)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (nativeHighSites D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:JetRoof48 D ix) (M:Mirror49 D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (width:b+T.natDegree≤9030) (hht:H₀≤4572420) (hs:ℓ+Tloss47 D T≤1477060):
  let w:ℝ:=W₀
  let ht:ℝ:=H₀
  let z:ℝ:=zFlex60 t.tier.e
  let η:ℝ:=etaFlex60 t.tier.e
  let width':ℝ:=(b:ℝ)+T.natDegree
  let budget:ℝ:=(if t.tier.e=13 then 17 else if t.tier.e=14 then 7131/250 else 55/2)*(U.natDegree:ℝ)+(if t.tier.e=14 then 10 else 15)*unit60 t.tier.e*ix+((if t.tier.e=14 then ((-4813/50):ℝ) else if t.tier.e=13 then 99/16 else 3)*T.natDegree+(if t.tier.e=14 then (6647/500:ℝ) else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 336957/5000 else 40)*r.natDegree+
   unit60 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
      (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*HeightSlack47 D ix+
       5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Tloss47 D T)+
   tag60 t.tier.e*(tags47 D).card+(if t.tier.e=14 then 33 else 37)*D.n3+lowBase60 t.tier.e*D.n1-(if t.tier.e=14 then 62*(Tloss47 D T:ℝ) else 0)+
   (if t.tier.e=13 then (((tags47 D).card:ℝ)+
       D.n0+U.natDegree+T.natDegree-(denominator (D.gj 2)).natDegree) else 0)
  6*z*(ht+4*width'+η*(1477060-(ℓ:ℝ)-Tloss47 D T))-3*z^2*(w+2*width')≤
   budget+(if t.tier.e=14 then ((t.tier.J:ℝ)-14*(W₀:ℕ))/(100000/441009) else 0)-(if t.tier.e=13∨t.tier.e=14 then bonus71 t.tier.e/8*gift else 0)-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
   recovery60 t.tier.e*t.tier.G+
   ((t.tier.e:ℝ)*ht+4*t.tier.J-4*t.tier.e*w)+70+(t.tier.G:ℝ)/100000:=by
  have hn:(ℓ:ℝ)+Tloss47 D T≤1477060:=by exact_mod_cast hs
  intro w ht z η wh budget
  by_cases he:t.tier.e=13
  ·rw[if_pos (Or.inl he: t.tier.e=13∨t.tier.e=14),if_neg (show t.tier.e≠14 by omega),add_zero]
   apply t.line70 sd (Or.inl he) gift budget valid (by unfold need60;linarith only[hn]) (by unfold need60;linarith) width hht
   unfold budget
   simpa only [if_pos he,if_neg (show t.tier.e≠14 by omega),zero_mul,add_zero,sub_zero] using t.pricedFar60 NL sd he (top he) f fc tp jet nodes rn un ur rt cp d H M aux tp.clear
  have pay:(∑x∈places t.W,t.net68 x)+(∑x∈places t.W,t.home71 x)≤budget:=by
   unfold budget
   simpa only [if_neg he,add_zero] using t.pricedJoined60 NL sd f fc tp jet nodes rn un ur rt cp d H M aux tp.clear
  by_cases q:t.tier.e=14
  ·rw[if_pos (Or.inr q:t.tier.e=13∨t.tier.e=14)]
   apply t.line70 sd (Or.inr q) gift _ valid (by unfold need60;linarith only[hn]) (by unfold need60;linarith) width hht
   simp only [home71,if_pos q] at pay
   have p:=t.restore68 (budget-∑x∈places t.W,t.home70 x) (le_sub_iff_add_le.mpr pay)
   linarith only [p]
  rw[if_neg (show ¬(t.tier.e=13∨t.tier.e=14) by omega),sub_zero]
  apply t.line60 (need60 D T ℓ) (budget+(if t.tier.e=14 then ((t.tier.J:ℝ)-14*(W₀:ℕ))/(100000/441009) else 0)) (by unfold need60;linarith only[hn])
    (by unfold need60;linarith) (t.signal60 sd) width hht
  apply t.restore68 budget
  simpa [home71,q] using pay
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end EarlierProof

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Darboux51.Push
theorem flexPrice60 (t n m v b u z i a J τ tags ℓ hG limit G j gift:ℝ) (e:ℕ)
  (blo:b≤9030) (zm:z≤4280) (ub:u≤b) (pu:0≤u) (hh:0≤hG) (tl:191000≤ t) (pn:0≤ n) (pm:0≤ m) (il:0≤ i) (iu:i≤ 5000) (al:0≤ a) (pJ:0≤ J) (pl:0≤ ℓ) (gl:0≤ G)
  (lo:13≤ e) (hi:e≤ 15) (ge:13< e→ (e:ℝ)*(1048575+i)≤ j)
  (jhi:j+1≤ 2*G+3*(4*(1048575+i)+t)+(1048575+i))
  (p13:89000000*t+27512944*n+113012944*m+57562500*b+39562500*z+33000000*i+148472000*J+3000000*tags+248472000*ℓ <
    109000000*v+86000000*u+3000000*τ+100000000*hG+378000000*limit+27296748855488+1087500*gift)
  (p14:35706270*t+36332517*m+98307696*b+27439096*z+11391458*i+67452644*J+164452644*ℓ <
    27767483*n+44000000*v+20476000*u+21706000*hG+249699096*limit+11248380175964+500000*gift)
  (p15:8393997*t+10986960*m+22401280*b+100000*u+20201280*z+8988642*i+25312320*J+34312320*ℓ <
    3013040*n+12400000*v+9000000*hG+52001280*limit+2850879381969)
  (pay:let w:ℝ:=1048575+i
  let ht:ℝ:=4*w+t
  let q:ℝ:=zFlex60 e
  let η:ℝ:=etaFlex60 e
  let width':ℝ:=(b-limit)+z
  let budget:ℝ:=(if e=13 then 17 else if e=14 then 7131/250 else 55/2)*(u:ℝ)+(if e=14 then 10 else 15)*Twin.unit60 e*i+((if e=14 then ((-4813/50):ℝ) else if e=13 then 99/16 else 3)*z+(if e=14 then (6647/500:ℝ) else 0)*hG)-(if e=13 then 429/16 else if e=14 then 336957/5000 else 40)*b+
   Twin.unit60 e*(7*(t:ℝ)-2097166+8*((n:ℝ)+m)-11*v-
      (12*(b:ℝ)+7*u+18*z+18*i+2*a+
       5*hG)-5*J)+
   tag60 e*tags+(if e=14 then 33 else 37)*v+lowBase60 e*m-(if e=14 then 62*J else 0)+
   (if e=13 then (tags+
       n+u+z-τ) else 0)
  6*q*(ht+4*width'+η*(1477060-(ℓ:ℝ)-J))-3*q^2*(w+2*width')≤
   budget+(if e=14 then (j-14*w)/(100000/441009) else 0)-(if e=13∨e=14 then bonus71 e/8*(gift/5) else 0)-(29-3*(η+3)^2)*(2097152-(n:ℝ)-m)-
   recovery60 e*G+
   ((e:ℝ)*ht+4*j-4*e*w)+70+(G:ℝ)/100000):False:=by
  interval_cases e
  ·norm_num[bonus71,zFlex60,etaFlex60,Twin.unit60,tag60,lowBase60,recovery60,max_def] at pay
   linarith only[pu,al,p13,gl,jhi,pay,pn,pm,pJ,pl]
  ·have k:=ge (by decide)
   norm_num[bonus71,zFlex60,etaFlex60,Twin.unit60,tag60,lowBase60,recovery60,max_def] at pay k
   linarith only[pu,al,p14,k,jhi,pay,il,tl,pn,pm,pJ,pl]
  ·have k:=ge (by decide)
   norm_num[bonus71,zFlex60,etaFlex60,Twin.unit60,tag60,lowBase60,recovery60,max_def] at pay k
   linarith only[pu,al,p15,k,jhi,pay,il,tl,pn,pm,pJ,pl]
theorem flexPriceLast71 (t n m v b u z i a J τ tags ℓ hG limit G j gift:ℝ) (e:ℕ) (ne:e=15)
  (blo:b≤9030) (zm:z≤4280) (ub:u≤b) (pu:0≤u) (hh:0≤hG) (tl:191000≤ t) (pn:0≤ n) (pm:0≤ m) (il:0≤ i) (iu:i≤ 5000) (al:0≤ a) (pJ:0≤ J) (pl:0≤ ℓ) (gl:0≤ G)
  (lo:13≤ e) (hi:e≤ 15) (ge:13< e→ (e:ℝ)*(1048575+i)≤ j)
  (jhi:j+1≤ 2*G+3*(4*(1048575+i)+t)+(1048575+i))
  (p15:8393997*t+10986960*m+22401280*b+100000*u+20201280*z+8988642*i+25312320*J+34312320*ℓ <
    3013040*n+12400000*v+9000000*hG+52001280*limit+2850879381969)
  (pay:let w:ℝ:=1048575+i
  let ht:ℝ:=4*w+t
  let q:ℝ:=zFlex60 e
  let η:ℝ:=etaFlex60 e
  let width':ℝ:=(b-limit)+z
  let budget:ℝ:=(if e=13 then 17 else if e=14 then 7131/250 else 55/2)*(u:ℝ)+(if e=14 then 10 else 15)*Twin.unit60 e*i+((if e=14 then ((-4813/50):ℝ) else if e=13 then 99/16 else 3)*z+(if e=14 then (6647/500:ℝ) else 0)*hG)-(if e=13 then 429/16 else if e=14 then 336957/5000 else 40)*b+
   Twin.unit60 e*(7*(t:ℝ)-2097166+8*((n:ℝ)+m)-11*v-
      (12*(b:ℝ)+7*u+18*z+18*i+2*a+
       5*hG)-5*J)+
   tag60 e*tags+(if e=14 then 33 else 37)*v+lowBase60 e*m-(if e=14 then 62*J else 0)+
   (if e=13 then (tags+
       n+u+z-τ) else 0)
  6*q*(ht+4*width'+η*(1477060-(ℓ:ℝ)-J))-3*q^2*(w+2*width')≤
   budget+(if e=14 then (j-14*w)/(100000/441009) else 0)-(if e=13∨e=14 then bonus71 e/8*(gift/5) else 0)-(29-3*(η+3)^2)*(2097152-(n:ℝ)-m)-
   recovery60 e*G+
   ((e:ℝ)*ht+4*j-4*e*w)+70+(G:ℝ)/100000):False:=by
  subst e
  have k:=ge (by decide)
  norm_num[bonus71,zFlex60,etaFlex60,Twin.unit60,tag60,lowBase60,recovery60,max_def] at pay k
  linarith only[pu,al,p15,k,jhi,pay,il,tl,pn,pm,pJ,pl]
theorem flexPriceOther71 (t n m v b u z i a J τ tags ℓ hG limit G j gift:ℝ) (e:ℕ) (ne:e≠14)
  (blo:b≤9030) (zm:z≤4280) (ub:u≤b) (pu:0≤u) (hh:0≤hG) (tl:191000≤ t) (pn:0≤ n) (pm:0≤ m) (il:0≤ i) (iu:i≤ 5000) (al:0≤ a) (pJ:0≤ J) (pl:0≤ ℓ) (gl:0≤ G)
  (lo:13≤ e) (hi:e≤ 15) (ge:13< e→ (e:ℝ)*(1048575+i)≤ j)
  (jhi:j+1≤ 2*G+3*(4*(1048575+i)+t)+(1048575+i))
  (p13:89000000*t+27512944*n+113012944*m+57562500*b+39562500*z+33000000*i+148472000*J+3000000*tags+248472000*ℓ <
    109000000*v+86000000*u+3000000*τ+100000000*hG+378000000*limit+27296748855488+1087500*gift)
  (p15:8393997*t+10986960*m+22401280*b+100000*u+20201280*z+8988642*i+25312320*J+34312320*ℓ <
    3013040*n+12400000*v+9000000*hG+52001280*limit+2850879381969)
  (pay:let w:ℝ:=1048575+i
  let ht:ℝ:=4*w+t
  let q:ℝ:=zFlex60 e
  let η:ℝ:=etaFlex60 e
  let width':ℝ:=(b-limit)+z
  let budget:ℝ:=(if e=13 then 17 else if e=14 then 7131/250 else 55/2)*(u:ℝ)+(if e=14 then 10 else 15)*Twin.unit60 e*i+((if e=14 then ((-4813/50):ℝ) else if e=13 then 99/16 else 3)*z+(if e=14 then (6647/500:ℝ) else 0)*hG)-(if e=13 then 429/16 else if e=14 then 336957/5000 else 40)*b+
   Twin.unit60 e*(7*(t:ℝ)-2097166+8*((n:ℝ)+m)-11*v-
      (12*(b:ℝ)+7*u+18*z+18*i+2*a+
       5*hG)-5*J)+
   tag60 e*tags+(if e=14 then 33 else 37)*v+lowBase60 e*m-(if e=14 then 62*J else 0)+
   (if e=13 then (tags+
       n+u+z-τ) else 0)
  6*q*(ht+4*width'+η*(1477060-(ℓ:ℝ)-J))-3*q^2*(w+2*width')≤
   budget+(if e=14 then (j-14*w)/(100000/441009) else 0)-(if e=13∨e=14 then bonus71 e/8*(gift/5) else 0)-(29-3*(η+3)^2)*(2097152-(n:ℝ)-m)-
   recovery60 e*G+
   ((e:ℝ)*ht+4*j-4*e*w)+70+(G:ℝ)/100000):False:=by
  interval_cases e
  ·norm_num[bonus71,zFlex60,etaFlex60,Twin.unit60,tag60,lowBase60,recovery60,max_def] at pay
   linarith only[pu,al,p13,gl,jhi,pay,pn,pm,pJ,pl]
  ·exact (ne rfl).elim
  ·have k:=ge (by decide)
   norm_num[bonus71,zFlex60,etaFlex60,Twin.unit60,tag60,lowBase60,recovery60,max_def] at pay k
   linarith only[pu,al,p15,k,jhi,pay,il,tl,pn,pm,pJ,pl]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
def GateLast71 (t n m v b u z i J τ tags ℓ hG limit:ℕ) (gift:ℕ:=0):Prop:=
  (8393997*t+10986960*m+22401280*b+100000*u+20201280*z+8988642*i+25312320*J+34312320*ℓ <
    3013040*n+12400000*v+9000000*hG+52001280*limit+2850879381969)
def Gate60 (t n m v b u z i J τ tags ℓ hG limit:ℕ) (gift:ℕ:=0):Prop:=
  (89000000*t+27512944*n+113012944*m+57562500*b+39562500*z+33000000*i+148472000*J+3000000*tags+248472000*ℓ <
    109000000*v+86000000*u+3000000*τ+100000000*hG+378000000*limit+27296748855488+1087500*gift) ∧
  (35706270*t+36332517*m+98307696*b+27439096*z+11391458*i+67452644*J+164452644*ℓ <
    27767483*n+44000000*v+20476000*u+21706000*hG+249699096*limit+11248380175964+500000*gift) ∧
  (8393997*t+10986960*m+22401280*b+100000*u+20201280*z+8988642*i+25312320*J+34312320*ℓ <
    3013040*n+12400000*v+9000000*hG+52001280*limit+2850879381969)
def GateShort71 (t n m v b u z i J τ tags ℓ hG limit:ℕ) (gift:ℕ:=0):Prop:=
  (89000000*t+27512944*n+113012944*m+57562500*b+39562500*z+33000000*i+148472000*J+3000000*tags+248472000*ℓ <
    109000000*v+86000000*u+3000000*τ+100000000*hG+378000000*limit+27296748855488+1087500*gift) ∧
  (35706270*t+36332517*m+29307696*b+27439096*z+11391458*i+67452644*J+164452644*ℓ <
    27767483*n+44000000*v+20476000*u+21706000*hG+111699096*limit+11248380175964+500000*gift) ∧
  (8393997*t+10986960*m+22401280*b+100000*u+20201280*z+8988642*i+25312320*J+34312320*ℓ <
    3013040*n+12400000*v+9000000*hG+52001280*limit+2850879381969)
end
section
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
variable {ix limit ℓ:ℕ} {a A:BiPoly L}
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
set_option maxHeartbeats 2000000
variable (t:Survey D T ix (r.natDegree-limit) dL a A)
include NL in
theorem solveLast71 {gift:ℕ} (eq:t.tier.e=15) (paid:t.Gift70 ℓ ((gift:ℝ)/5)) (sd:Joined60 D T r U ℓ t.P t.Q)
  (top:t.tier.e=13→μ (D.gj 2)∣A.coeff 13)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (nativeHighSites D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:JetRoof48 D ix) (M:Mirror49 D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (fund:Funds44 (cost D) r.natDegree T.natDegree ix)
  (j:ℓ+Tloss47 D T≤1477060)
  (db:limit≤r.natDegree)
  (gate:GateLast71 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (Tloss47 D T)
    (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit gift):False:=by
  have w:r.natDegree-limit+T.natDegree≤9030:=by have:=fund.mix;omega
  have h:H₀≤4572420:=by have:=fund.thi;have:=fund.ilo;omega
  have pay:=t.global60 NL sd _ paid top f fc tp jet nodes rn un ur rt cp d H M aux w h j
  rw[Nat.cast_sub db] at pay
  push_cast at pay
  have p15:=gate
  apply flexPriceLast71 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (HeightSlack47 D ix)
    (Tloss47 D T) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ
    (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.tier.G t.tier.J gift t.tier.e eq
    _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) t.tier.low t.tier.high _ _ _ pay
  ·have bd:=fund.blo
   exact_mod_cast (show r.natDegree≤9030 by omega)
  ·have zd:=fund.zlo
   exact_mod_cast (show T.natDegree≤4280 by omega)
  ·exact_mod_cast natDegree_le_of_dvd sd.uv68 rn
  ·exact_mod_cast fund.tlo
  ·exact_mod_cast fund.ilo.trans (by decide:4180≤5000)
  ·intro he;exact_mod_cast t.tier.lower he
  ·exact_mod_cast t.tier.le
  exact_mod_cast p15
include NL in
theorem solve60 {gift:ℕ} (paid:t.Gift70 ℓ ((gift:ℝ)/5)) (sd:Joined60 D T r U ℓ t.P t.Q)
  (top:t.tier.e=13→μ (D.gj 2)∣A.coeff 13)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (nativeHighSites D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:JetRoof48 D ix) (M:Mirror49 D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (fund:Funds44 (cost D) r.natDegree T.natDegree ix)
  (j:ℓ+Tloss47 D T≤1477060)
  (db:limit≤r.natDegree)
  (gate:Gate60 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (Tloss47 D T)
    (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit gift):False:=by
  have w:r.natDegree-limit+T.natDegree≤9030:=by have:=fund.mix;omega
  have h:H₀≤4572420:=by have:=fund.thi;have:=fund.ilo;omega
  have pay:=t.global60 NL sd _ paid top f fc tp jet nodes rn un ur rt cp d H M aux w h j
  rw[Nat.cast_sub db] at pay
  push_cast at pay
  obtain ⟨p13,p14,p15⟩:=gate
  apply flexPrice60 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (HeightSlack47 D ix)
    (Tloss47 D T) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ
    (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.tier.G t.tier.J gift t.tier.e
    _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) t.tier.low t.tier.high _ _ _ _ _ pay
  ·have bd:=fund.blo
   exact_mod_cast (show r.natDegree≤9030 by omega)
  ·have zd:=fund.zlo
   exact_mod_cast (show T.natDegree≤4280 by omega)
  ·exact_mod_cast natDegree_le_of_dvd sd.uv68 rn
  ·exact_mod_cast fund.tlo
  ·exact_mod_cast fund.ilo.trans (by decide:4180≤5000)
  ·intro he;exact_mod_cast t.tier.lower he
  ·exact_mod_cast t.tier.le
  ·exact_mod_cast p13
  ·exact_mod_cast p14
  exact_mod_cast p15
include NL in
theorem solveShort71 {gift:ℕ} (paid:t.Gift70 ℓ ((gift:ℝ)/5)) (sd:Joined60 D T r U ℓ t.P t.Q)
  (top:t.tier.e=13→μ (D.gj 2)∣A.coeff 13)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (nativeHighSites D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:JetRoof48 D ix) (M:Mirror49 D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (fund:Funds44 (cost D) r.natDegree T.natDegree ix)
  (j:ℓ+Tloss47 D T≤1477060)
  (db:limit≤r.natDegree)
  (half:t.tier.e=14→∀i,2*(t.Q i).natDegree≤r.natDegree+2*T.natDegree)
  (gate:GateShort71 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (Tloss47 D T)
    (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit gift):False:=by
  let k:=if t.tier.e=14 then max limit (r.natDegree-r.natDegree/2) else limit
  have lk:limit≤k:=by dsimp only[k];split_ifs<;>omega
  have kr:k≤r.natDegree:=by dsimp only[k];split_ifs<;>omega
  have qd (i:↥t.labels):(t.Q i).natDegree≤r.natDegree-k+T.natDegree:=by
    have old:=t.qd i
    dsimp only[k]
    split_ifs with h
    ·have short:=half h i;omega
    exact old
  let t' : Survey D T ix (r.natDegree-k) dL a A:={t with qd:=qd}
  obtain ⟨a13,a14,a15⟩:=gate
  by_cases h:t.tier.e=14
  ·apply t'.solve60 NL paid sd top f fc tp jet nodes rn un ur rt cp d H M aux fund j kr
   have w:r.natDegree≤2*k:=by dsimp only[k];rw[if_pos h];omega
   exact ⟨by omega,by omega,by omega⟩
  have w:r.natDegree-limit+T.natDegree≤9030:=by have:=fund.mix;omega
  have height:H₀≤4572420:=by have:=fund.thi;have:=fund.ilo;omega
  have pay:=t.global60 NL sd _ paid top f fc tp jet nodes rn un ur rt cp d H M aux w height j
  rw[Nat.cast_sub db] at pay
  push_cast at pay
  have okay:¬t.tier.e=14:=h
  apply flexPriceOther71 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (HeightSlack47 D ix)
    (Tloss47 D T) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ
    (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.tier.G t.tier.J gift t.tier.e okay
    _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) t.tier.low t.tier.high _ _ _ _ pay
  ·have bd:=fund.blo
   exact_mod_cast (show r.natDegree≤9030 by omega)
  ·have zd:=fund.zlo
   exact_mod_cast (show T.natDegree≤4280 by omega)
  ·exact_mod_cast natDegree_le_of_dvd sd.uv68 rn
  ·exact_mod_cast fund.tlo
  ·exact_mod_cast fund.ilo.trans (by decide:4180≤5000)
  ·intro he;exact_mod_cast t.tier.lower he
  ·exact_mod_cast t.tier.le
  ·exact_mod_cast a13
  exact_mod_cast a15
end Survey
end Field44
end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitFlexSolve60

section UnitPlainBase60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 350000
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
open Push Field44 LinearJet.Pencil.Reduced.Equiv
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Plain60
theorem roofNumbers60 {a b c p q w:ℕ} (lo:5242875≤w+1)
 (ea:a≤c) (eb:b≤c+2*1048575) (ec:c=w+1-5242875)
 (ep:p≤w-2*1048575) (eq:q≤w-4*1048575):
 (a+4*0+5242874≤w)∧(b+2*0+2+5242874≤2097152+w)∧
 (p+2*1048575+0≤w)∧(q+4*1048575+3*0≤w)∧
 (p+2*(1048575+0)+a+4*(1048575+0)+1048575≤2*w+1)∧
 q+4*(1048575+0)+a+4*(1048575+0)+1048575+0≤2*w+1:=by omega
theorem unitRoof60 (D:KerD45Data):JetRoof48 D 0∧Mirror49 D 0:=by
 have h (j:Fin 3):(Mi D j).natDegree=2*(D.Pj j).natDegree:=by
  rw[Mi,natDegree_comp,natDegree_pow,natDegree_X,mul_one,mul_comm]
 have p:(Mi D 1).natDegree≤D.W_F-2*1048575:=by
  rw[h]
  exact D.two_mul_natDegree_Pj_le 1
 have q:(Mi D 2).natDegree≤D.W_F-4*1048575:=by
  rw[h]
  exact D.two_mul_natDegree_Pj_le 2
 obtain ⟨a,b,c,d,e,f⟩:=roofNumbers60 (a:=(D.gj 2).natDegree) (c:=cost D)
  (b:=(D.gj 1).natDegree) D.hWF_lo (degABC D).1 (degABC D).2.1 rfl p q
 have sl:HeightSlack47 D 0=0:=Nat.min_eq_left (Nat.zero_le _)
 exact ⟨⟨a,b,c,d,Or.inl rfl⟩,e,by rw[sl];exact f⟩
theorem unitInput60 (D:KerD45Data):TInput47 D 1∧Jet50 D 1:=by
 refine ⟨⟨one_ne_zero,?_,by simp⟩,?_⟩
 ·refine ⟨by simp,by simp,D.gj 2,D.gj 1,?_⟩
  simp
 exact ⟨D.gj 2,D.gj 1,Mi D 1,Mi D 2,1,1,by simp[isCoprime_one_left]⟩
theorem unitLoss60 (D:KerD45Data):Tloss47 D 1=0:=by
 have:=Tloss47_t D (t:=1) one_ne_zero
 simpa using this
variable {P:K→ K[X]} {U:Finset K}
include N in
theorem slope60 {p:K[X]}
 (graph:D.f0.eval p=D.f1.eval p*p.derivative∧D.f1.eval p≠0):
 E(φ p) D.f0=E(φ p) D.f1*d.d1 (φ p)∧E(φ p) D.f1≠0:=by
 have e (A:BiPoly K):E(φ p) A=φ (A.eval p):=eval₂_hom φ p
 rw[e,e,graph.1,map_mul,N.map1,hasseDeriv_one]
 exact ⟨rfl,(_root_.map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr graph.2⟩
theorem bound60 (D:KerD45Data) (p:K[X]) (pd:p.natDegree≤1048575):
 (liftH D p 1).natDegree≤4*1048575+cost D:=by
 obtain ⟨a,b,c⟩:=degABC D
 rw[show wY=1048575 from rfl] at b c
 have m1:=natDegree_mul_le (p:=D.gj 2) (q:=p^4)
 have m2:=natDegree_mul_le (p:=D.gj 1) (q:=p^2)
 rw[natDegree_pow] at m1 m2
 simp only[liftH,one_pow,mul_one]
 exact (natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) (by omega))
end Plain60
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitPlainBase60

section UnitPlainRecover60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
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
open Push Field44 LinearJet.Pencil.Reduced.Equiv
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Plain60
variable {I₀ I₁ J₀ J₁:Type}
include N NL in
theorem plan60 (D:KerD45Data) (tag:K→ RatK)
  (U:Finset K) (dy:∀y∈U,E(tag y) D.f0=E(tag y) D.f1*d.d1 (tag y)∧E(tag y) D.f1≠0) (many:12000<(U.image tag).card)
  (A:K→ K[X]) (ad:∀y∈U,(A y).natDegree≤1048575) (ae:∀y∈U,φ (A y)=tag y)
  (δ:ℕ) (h' f':BiPoly L)
  (view:
     let a:=mapRingHom (algebraMap K L)
     View (1048575+0) (4*1048575+cost D+δ)
       (D.f1.map a) (D.f0.map a) h' f')
  (bw:(1:K[X]).natDegree≤1048575+0)
  (F:Planting L I₀ J₀) (R:_root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L) (S₀ T:ℕ) (st:4*T≤ S₀)
  (offer:Offer44 (cost D) (1:K[X]).natDegree
   (1:K[X]).natDegree 0 δ S₀ T (F.cost+R.cost) 0)
  (ok:
     ∀y∈U,earns44 F R D.f1 D.f0 h' f' (1:K[X]) (1:K[X]) (1:K[X]) dL (tag y)
       (1048575+0) ((1:K[X]).natDegree+(1:K[X]).natDegree) (1:K[X]).natDegree S₀ T):
  ∃ V:Finset RatK,V⊆U.image tag∧(U.image tag).card≤V.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
  obtain ⟨Q,k,ws,dd,rr,ww,mm,ce,mc,pc,kp,p₀,p₁,rk⟩:=offer
  let m:K[X]:=1
  have md:m.natDegree≤(1:K[X]).natDegree:=le_rfl
  have tt (y:K) (hy:y∈U):Nonempty (Travel51 d D.f1 D.f0 1 m 1 (tag y)
    ((1:K[X]).natDegree+(1:K[X]).natDegree)
    (1048575+(1:K[X]).natDegree+2*(1:K[X]).natDegree+0)
    (1048575+(1:K[X]).natDegree+2*(1:K[X]).natDegree+0+(4*1048575+cost D+4*(1:K[X]).natDegree))
    (1048575+(1:K[X]).natDegree+2*(1:K[X]).natDegree+0+3*(4*1048575+cost D+4*(1:K[X]).natDegree)-2)):=by
   have eq:φ (A y)=φ 1*tag y:=by rw[map_one,one_mul,ae y hy]
   simp only[natDegree_one,add_zero,mul_zero]
   exact travel N (nativePlane51 D) (A y) 1 1 m (liftH D (A y) 1) _ (dy y hy).1 eq
    (by simpa only [map_one,one_pow,one_mul] using (hom51 D _ _ _ eq).1) one_ne_zero (one_dvd _) 0 1048575
    (4*1048575+cost D) natDegree_one.le (ad _ hy) (by simpa using ad y hy)
    (by simp[m]) (bound60 D _ (ad _ hy))
  let ι:=algebraMap K L
  let a:=mapRingHom ι
  have span:Span Q (1048575+0) (4*1048575+cost D)
     (1:K[X]).natDegree (1:K[X]).natDegree δ:=
   ⟨by omega,mm,dd,by omega,rr,ww,bw,view.even⟩
  have tn:a (1:K[X])≠0:=Polynomial.map_ne_zero (one_ne_zero: (1:K[X])≠0)
  obtain ⟨W,wd,valid⟩:=(reserve44' NL span view F R (1:K[X]) m).add (Layout.pad68 Q tn mm ce mc pc)
  have td:(a (1:K[X])).natDegree=(1:K[X]).natDegree:=natDegree_map ι
  rw[td] at wd
  let V:Submodule K (Q.space K):=Q.projSub W
  have le:finrank L W≤ finrank K V:=Q.projSub_bound W
  rw[Layout.dim] at wd
  have rank:13*k< finrank K V:=by omega
  refine layout60 N D tag Q m V U dy many kp ?_ rank ce mc pc
  intro _ y hy
  obtain ⟨tr⟩:=tt y hy
  have trav:Travel51 d D.f1 D.f0 (1:K[X]) m (1:K[X]) (tag y) Q.D Q.ws Q.R Q.W:=
   ⟨tr.a,tr.e,tr.g,by rw[dd];exact tr.bd,by rw[dd,ws];exact tr.ad,
    by rw[dd,rr,ws];exact tr.ed.trans (by omega),
    by rw[dd,ww,ws];exact tr.gd.trans (by omega),tr.ae,tr.er,tr.gw⟩
  have dy:equiv44 D.f1 D.f0 (tag y) dL:=by
   unfold equiv44
   rw[←liftRat_eval,←liftRat_eval,←(liftRat_d12 N NL _).1,←map_mul]
   exact congrArg (liftRat K L) ((dy y hy).1)
  have plan:=ok y hy
  rw[←dd] at plan
  exact pay44 N NL span view F R kp (one_ne_zero: (1:K[X])≠0) rfl trav (md.trans bw) (one_ne_zero: (1:K[X])≠0) (one_ne_zero: (1:K[X])≠0) rfl dy st
   (cut:=0) (by rw[dd];simp) p₀ p₁ plan W (fun a ha=>(valid a ha).2) (fun a ha=>(valid a ha).1)
include N NL in
theorem plans60 (D:KerD45Data) (tag:K→ RatK)
  (U:Finset K) (dy:∀y∈U,E(tag y) D.f0=E(tag y) D.f1*d.d1 (tag y)∧E(tag y) D.f1≠0) (many:12000<(U.image tag).card)
  (A:K→ K[X]) (ad:∀y∈U,(A y).natDegree≤1048575) (ae:∀y∈U,φ (A y)=tag y)
  (δ:ℕ) (de:δ≤4*0+2) (h' f':BiPoly L)
  (view:
     let a:=mapRingHom (algebraMap K L)
     View (1048575+0) (4*1048575+cost D+δ)
       (D.f1.map a) (D.f0.map a) h' f')
  (bw:(1:K[X]).natDegree≤1048575+0)
  (P₀:Planting L I₀ J₀) (P₁:Planting L I₁ J₁) (R₀ R₁:_root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L) (E₀ S₀ T Debt:ℕ)
  (funds:Funds44 (cost D) (1:K[X]).natDegree (1:K[X]).natDegree 0)
  (e:E₀+3*1477060=4*1048575+cost D+45880)
  (s:64623600+8*E₀≤ S₀+Debt) (sd:Debt≤113100)
  (tr:7293540+2*E₀+Debt≤ T+213000) (tmax:T≤12000000)
  (tight:13631475+4*(1:K[X]).natDegree+17*(1:K[X]).natDegree+0+3*cost D+3*δ≤2*T)
  (tax:Funds44.scheme52 (cost D) (1:K[X]).natDegree (1:K[X]).natDegree
   0 δ S₀ T E₀ 0 (P₀.cost+R₀.cost) (P₁.cost+R₁.cost))
  (pay₀:
     ∀y∈U,earns44 P₀ R₀ D.f1 D.f0 h' f' (1:K[X]) (1:K[X]) (1:K[X]) dL (tag y)
       (1048575+0) ((1:K[X]).natDegree+(1:K[X]).natDegree) (1:K[X]).natDegree S₀ T)
  (pay₁:
     ∀y∈U,earns44 P₁ R₁ D.f1 D.f0 h' f' (1:K[X]) (1:K[X]) (1:K[X]) dL (tag y)
       (1048575+0) ((1:K[X]).natDegree+(1:K[X]).natDegree) (1:K[X]).natDegree (S₀+T-(7293540+2*E₀)) T):
  ∃ V:Finset RatK,V⊆U.image tag∧(U.image tag).card≤V.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
  rcases funds.offers de e s sd tr tight tax with a|b
  ·exact plan60 N NL D tag U dy many A ad ae δ h' f' view bw P₀ R₀ _ _ (by omega) a pay₀
  ·exact plan60 N NL D tag U dy many A ad ae δ h' f' view bw P₁ R₁ _ _ (by omega) b pay₁
end Plain60
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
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
open Push Field44 LinearJet.Pencil.Reduced.Equiv
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Plain60
variable {U:Finset K} {P:K→ K[X]} {ℓ:ℕ} {s:KerD45Syzygy D}
local notation "τ" => (fun y:K=>φ (P y))
theorem tagInj60 (inj:Set.InjOn P U):Set.InjOn τ U:=
 fun _ hu _ hv e=>inj hu hv (IsFractionRing.injective K[X] RatK e)
theorem oneGraph60 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (fits:∀y∈U,1479061≤(fitsProjective47 D (P y) 1 1).card+(ℓ+2001)):
 Graph47 D U P (fun _=>1) 1 1 1 1 0 (loss44 D ℓ 1):=by
 rw[loss44,unitLoss60,add_zero,add_comm 2001]
 exact Graph47.scalar inj deg graph fits
include N NL in
theorem recover60
 (ct:ChartNative47 D) (cap:∀i,D.k i≤3)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (fits:∀y∈U,1479061≤(fitsProjective47 D (P y) 1 1).card+(ℓ+2001))
 (many:59000000000≤U.card)
 (ok:Ready44 s 1 1 1 0 0 ℓ):
 ∃ V:Finset RatK,V⊆U.image τ∧73000000≤ V.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
 have dy (y:K) (hy:y∈U):=slope60 N (graph y hy)
 have eq (y:K) (_:y∈U):φ (P y)=φ ((1:K[X])*1)*τ y:=by simp
 have a:=oneGraph60 inj deg graph fits
 have ne:U.Nonempty:=Finset.card_pos.mp (lt_of_lt_of_le (by decide) many)
 obtain ⟨F,T,c₀,f⟩:=finite44 NL N a ct s cap (fun _ _=>isCoprime_one_left) τ eq (fun i hi=>(dy i hi).1)
 obtain ⟨δ,h',f',R,J,de,c₁,view,top⟩:=sky44 NL N a (.inl rfl) ct ne τ eq (fun i hi=>(dy i hi).1)
 obtain ⟨W,Z₀,width,sw,nw,tr,zmax,hw,band,pay⟩:=window44 a ok f top de many
 have m:(W.image τ).card=W.card:=Finset.card_image_of_injOn
    ((tagInj60 inj).mono (show (↑W:Set K)⊆↑U from sw))
 obtain ⟨e₀,e₁,dl,_⟩:=debt_ok44 a ok hw
 have tax:=tax44 a ok tr hw band de c₀ c₁
 have time:7293540+2*chosenE D+(debt44 D ℓ 1 1 1+width)≤Z₀+213000:=by
  have tm:=And.intro ok.capMass ok.time
  clear * - tm tr e₀ hw band
  unfold debt44
  unfold drag52 at tr band
  omega
 have d₀:=fun (y:K) (hy:y∈W)=>credit44 a ok f top de (sw hy) (by omega) hw (pay y hy)
 obtain ⟨V,sv,nv,result⟩:=plans60 N NL D τ W (fun y hy=>dy y (sw hy))
   (lt_of_lt_of_le (by decide) (nw.trans_eq m.symm)) P (fun j hj=>deg _ (sw hj)) (fun _ _=>rfl)
   δ de h' f' view (by simp) (F false) (F true) (R false) (R true)
   (chosenE D) (amount44 D ℓ 1 1 1 0 width) Z₀ (debt44 D ℓ 1 1 1+width)
   ok.funds e₀ ((Nat.le_add_right _ (6*0)).trans_eq e₁.symm) dl time zmax (by
    have tm:=And.intro ok.capMass ok.time
    clear * - tm tr e₀ de
    unfold drag52 at tr
    rw[natDegree_one] at tr tm ⊢
    omega) tax
   (fun y hy=>by simpa only [one_mul,Bool.false_eq_true,ite_false] using d₀ y hy false)
   (fun y hy=>by simpa only [one_mul,ite_true,Nat.mul_zero,Nat.add_zero] using d₀ y hy true)
 have sz:73000000≤ V.card:=(nw.trans_eq m.symm).trans nv
 exact ⟨V,sv.trans (Finset.image_mono _ sw),sz,result⟩
end Plain60
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitPlainRecover60

section UnitPlainPrice60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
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
open Push Field44 LinearJet.Pencil.Reduced.Equiv
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Plain60
variable {U:Finset K} {P:K→ K[X]} {ℓ:ℕ} {s:KerD45Syzygy D}
local notation "τ" => (fun y:K=>φ (P y))
theorem strongOne60 {C₀:Finset I} (low:∀i∈C₀,D.k i=0) (le:ℓ≤C₀.card)
 (fits:∀y∈U,1479061≤((fitsProjective47 D (P y) 1 1)\C₀).card+(ℓ+2001)):
 ∀y∈U,1477060≤(fitsProjective47 D (P y) (1*1) 1 \
  (Finset.univ.filter fun i=>D.k i=0)).card+D.n0+Tloss47 D 1:=by
 let Z₀:Finset I:=Finset.univ.filter fun i=>D.k i=0
 have ce:C₀⊆Z₀:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,low i hi⟩
 intro y hy
 let F:=fitsProjective47 D (P y) 1 1
 have ss:(F\C₀)⊆((F\Z₀)∪(Z₀\C₀)):=by
  intro i hi
  obtain ⟨hf,hc⟩:=Finset.mem_sdiff.mp hi
  by_cases e:i∈Z₀
  ·exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨e,hc⟩)
  exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hf,e⟩)
 have n:=(Finset.card_le_card ss).trans (Finset.card_union_le _ _)
 rw[Finset.card_sdiff_of_subset ce] at n
 have h:1479061≤(F\C₀).card+(ℓ+2001):=fits _ hy
 have m:=Finset.card_le_card ce
 rw[one_mul]
 have eq:D.n0=Z₀.card:=by unfold n0; rfl
 have a:1477060≤(F\Z₀).card+Z₀.card+Tloss47 D 1:=by omega
 rw[←eq] at a
 exact a
theorem unitGcd60 (D:KerD45Data):(EuclideanDomain.gcd 1 (D.gj 0)).natDegree=0:=by
 have h:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left 1 (D.gj 0)) one_ne_zero
 simpa using h
end Plain60
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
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
open Push Field44 LinearJet.Pencil.Reduced.Equiv
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Plain60
variable {ℓ:ℕ} {s:KerD45Syzygy D}
theorem nodes60 (D:KerD45Data):∀i:I,D.k i=1→(1:K[X]).eval (BinaryIRSProfile.domain i)=0→
    Nonempty (Node50 D 1 (X-C (BinaryIRSProfile.domain i))):=by simp
theorem price60 (ct:ChartNative47 D) (input:AbInput47 s) (le:ℓ≤D.n0)
 (half:2*ℓ≤D.n0+2) (quarter:4*ℓ≤D.n0+300) {loss:ℕ} (small:loss≤gapLoss63 D)
 (δ:ℤ) (pos:0≤δ) (gl:2*(loss:ℤ)≤(D.n0:ℤ)+δ)
 (subloss:4*(ℓ:ℤ)+δ≤D.n0+300)
 (bad66:((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 ∧ (D.n0:ℤ)-δ≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*δ≤346616128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)):
 Ready44 s 1 1 1 0 0 ℓ∧(Criteria60 (cost D) (317381+2*D.n3) (cost D) D.n0 D.n1 D.n3 0 0 0 0 0 loss 0 0) ∧
 Gate60 (cost D) D.n0 D.n1 D.n3 0 0 0 0 0
  (denominator (D.gj 2)).natDegree (tags47 D).card loss 0 0 (40*loss-(40*ℓ+D.n0)):=by
 have extra71:1000000*(cost D:ℤ)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-
   74742*((denominator (D.gj 2)).natDegree:ℤ)+31034*(((tags47 D).card:ℤ)-D.n3)<292888000000:=by
  have tags:(tags47 D).card≤B6407H16Total.nativeExceptional D+D.n3:=by
   unfold B6407H16Total.nativeExceptional n3
   rw[←nativeExceptionalTwoSites_fibre]
   have sub:tags47 D ⊆ nativeExceptionalTwoSites D ∪ Finset.univ.filter (fun i=>3≤D.k i):=by
    intro i hi
    obtain ⟨_,two,ne⟩:=Finset.mem_filter.mp hi
    apply Finset.mem_union.mpr
    by_cases h:3≤D.k i
    ·exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,ne⟩)
   exact (Finset.card_le_card sub).trans (Finset.card_union_le (nativeExceptionalTwoSites D) (Finset.univ.filter (fun i=>3≤D.k i)))
  have h:=D.hWF_lo
  have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by unfold cost;rw[show wY=1048575 from rfl] at h ⊢;omega
  rw[nc]
  obtain ⟨_,_,neg,_⟩:=input
  by_contra! paid
  apply neg
  unfold CrossObjective6430
  iterate 9 right
  left
  right
  left
  clear * - paid tags
  omega
 have mu63:=input.mu63
 have high:=input.high49
 obtain ⟨f,fc,_,_,_,_,tail⟩:=input
 obtain ⟨H,M⟩:=unitRoof60 D
 obtain ⟨tp,jet⟩:=unitInput60 D
 have width:=nodeLimit51 (r:=1) (U:=1) f fc tp jet ct (nodes60 D)
   one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
      (by simp) H M
 have wide:10*(D.n3:ℤ)+(off s).card≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by omega
 have cap:11*(D.n3:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by omega
 have lo:=D.hWF_lo
 have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by unfold cost;rw[show wY=1048575 from rfl] at lo ⊢;omega
 have dg:((denominator (D.gj 2)).natDegree:ℤ)≤cost D:=by
  have e:=LinearJet.Pencil.move_core47 (D:=D) (T₀:=1) (by simp)
  have:= (degABC D).1
  omega
 obtain ⟨sh,tail⟩:=tail
 rw[←nc] at tail
 have bad:4300000000000+1600000000*δ≤346616128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3):=by
  clear * - bad66
  split_ifs at bad66 <;> omega
 have base:4300000000000≤346616128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3):=by
  clear * - bad pos
  omega
 have cash:=unitCash65 (cost D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (off s).card (by clear * - mu63; omega)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by exact_mod_cast le) cap wide (by exact_mod_cast half) (by exact_mod_cast quarter) (Int.natCast_nonneg _) (by clear * - tail; omega) dg base
 have blend:=scalarBlend60 (cost D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (tags47 D).card loss (off s).card
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by exact_mod_cast (small.trans (gapLoss63_le D))) cap wide (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - tail; omega) dg δ pos gl bad
 have splitLoss:loss=0∨4*loss+cost D≤317381+2*D.n3:=by
  have h:=gapLoss63_or D
  unfold cost
  rw[show wY=1048575 from rfl] at h ⊢
  clear * - h small
  omega
 have gate:=scalarCuts60 (cost D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (tags47 D).card loss δ
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by exact_mod_cast (small.trans (gapLoss63_le D))) cap (by clear * - tail; omega) dg extra71 (by clear * - sh; omega) (by exact_mod_cast splitLoss) pos gl ((40*loss-(40*ℓ+D.n0):ℕ):ℤ) (by omega) (by clear * - quarter;omega) (by clear * - subloss;omega) bad66
 obtain ⟨tlo,thi,res,lim,time⟩:=cash
 refine ⟨⟨le,le_rfl,?_,?_,?_,?_,.inl rfl⟩,?_,?_⟩
 ·rw[natDegree_one]
  exact ⟨by clear * - tlo;omega,by exact_mod_cast thi,by decide,by decide,by decide,by decide,by clear * - tlo;omega⟩
 ·rw[unitGcd60,natDegree_one,unitLoss60]
  clear * - res
  omega
 ·rw[natDegree_one,unitLoss60];exact_mod_cast lim
 ·rw[natDegree_one,unitLoss60];exact_mod_cast time
 ·obtain ⟨j,price⟩:=rates60 (cost D) (317381+2*(D.n3:ℤ)) (cost D) D.n0 D.n1 D.n3 0 0 0 0 0 loss 0 0 (by simpa only [mul_zero,add_zero] using blend)
  exact ⟨by exact_mod_cast j,by simpa only [Int.cast_natCast,Nat.cast_zero,Int.cast_zero,Int.cast_add,Nat.cast_add,Int.cast_mul,Nat.cast_mul,Int.cast_ofNat,Nat.cast_ofNat] using price⟩
 unfold Gate60
 simp only[mul_zero,add_zero]
 exact_mod_cast gate
end Plain60
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitPlainPrice60

section UnitPlainClose60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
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
open Push Field44 LinearJet.Pencil.Reduced.Equiv
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Plain60
variable {U:Finset K} {P:K→ K[X]} {ℓ:ℕ} {s:KerD45Syzygy D}
local notation "τ" => (fun y:K=>φ (P y))
include N NL in
theorem field60 {loss:ℕ} (sloss:loss≤D.n0) (quarter:4*ℓ≤D.n0+300)
 (ct:ChartNative47 D) (cap:∀i,D.k i≤3)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (fits:∀y∈U,1479061≤(fitsProjective47 D (P y) 1 1).card+(ℓ+2001))
 (mass:∀y∈U,FullSignal67 D (fitsProjective47 D (P y) 1 1))
 (strong:∀y∈U,1477060≤(fitsProjective47 D (P y) (1*1) 1 \
  (Finset.univ.filter fun i=>D.k i=0)).card+loss+Tloss47 D 1)
 (many:59000000000≤U.card)
 (ok:Ready44 s 1 1 1 0 0 ℓ)
 (t:Twin s) (fc:t.C0.derivative=0)
 (pr:Criteria60 (cost D) (317381+2*D.n3) (cost D) D.n0 D.n1 D.n3 0 0 0 0 0 loss 0 0):
 ∃ (V:Finset RatK) (A a:BiPoly K) (_:Recovered d D.f1 D.f0 A a 1300 V)
    (k:Survey D 1 0 ((1:K[X]).natDegree-0) dL (a.map μ) (A.map μ)),
    Joined60 D 1 1 1 loss k.P k.Q∧k.Gift70 loss ((((40*loss-(40*ℓ+D.n0)):ℕ):ℝ) / 5):=by
 obtain ⟨V,sv,num,A,a,recov,ad,bd⟩:=recover60 N NL ct cap inj deg graph fits many ok
 obtain ⟨T,ts,n,tracked⟩:=recov.clean
 have taginj:=tagInj60 inj
 obtain ⟨Y₀,ys,cy,ys'⟩:=labels taginj (ts.trans sv)
 have large:72000000≤Y₀.card:=by omega
 let R:=fun i:↥Y₀=>μ (P i)
 let S:=fun _:↥Y₀=>μ (1*1:K[X])
 let y:=fun i:↥Y₀=>ψ (R i)/ψ (S i)
 have sn (i:↥Y₀):S i=1:=by simp[S]
 have up (i:↥Y₀):
    y i=liftRat K L (φ (P i)) ∧
    V(y i) (a.map μ)≠0 ∧
    V(y i) (D.f0.map μ)=V(y i) (D.f1.map μ)*dL.d1 (y i) ∧
    V(y i) (A.map μ)=(V(y i) (a.map μ))^2*(V(y i) (D.f1.map μ))^3*dL.d2 (y i):=
   promote (p:=P i) (q:=1*1) N NL (by simp) (by simp) (slope60 N (graph i (ys i.property))).1
    (tracked _ (ys' i i.property))
 have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
 have gn:a.map μ≠0:=fun z=>recov.jet.gn (Polynomial.map_injective μ mi (by rwa [Polynomial.map_zero]))
 have tu:=ok.funds.thi
 obtain ⟨c⟩:=tier_of gn (natDegree_map_le.trans ad) (natDegree_map_le.trans bd)
   (show 1048575≤1048575+0 from le_rfl)
   (show cost D+2≤361402 from Nat.add_le_add_right tu 2)
 have qn (i:↥Y₀):S i≠0:=by rw[sn i];exact one_ne_zero
 have cp (i:↥Y₀):IsCoprime (R i) (S i):=by rw[sn i];exact isCoprime_one_right
 have pd (i:↥Y₀):(R i).natDegree≤1048575+0+(S i).natDegree:=
   ((natDegree_map_le (f:=ι)).trans (deg i (ys i.property))).trans (Nat.le_add_right _ _)
 have sep:Function.Injective y:=by
   intro i j e
   rw[(up i).1,(up j).1] at e
   exact Subtype.ext (taginj (ys i.property) (ys j.property) ((liftRat K L).injective e))
 have sh:=c.assemble recov.jet.gn recov.rel qn cp pd (fun i=>(up i).2.1) sep
 obtain ⟨H,M⟩:=unitRoof60 D
 obtain ⟨tp,jet⟩:=unitInput60 D
 have costs:=roofCost60 (r:=1) (U:=1) ct cap t fc tp jet (nodes60 D)
  one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
      (by simp) H M
 have gr:=oneGraph60 inj deg graph fits
 obtain ⟨h,_⟩:=globalBound60 (limit:=0) (credit:=cost D) (fee:=317381+2*D.n3) (ℓ:=loss) NL gr ct s cap (fun _ _=>isCoprime_one_left)
    (fun _ _=>le_rfl) ys large (fun j hj=>by
      rw[one_mul]
      obtain ⟨A,sz,gap,inc⟩:=(mass j (ys hj)).2
      have paid:=income65 D A sz cap gap
      have part:(∑i∈A,unitFee60 D i)≤∑i∈fitsProjective47 D (P j) 1 1,unitFee60 D i:=by
       let good:=A.filter fun i=>D.k i≠0
       have eq:(∑i∈good,unitFee60 D i)=∑i∈A,unitFee60 D i:=by
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro i hi outside
        have k:D.k i=0:=by by_contra h;exact outside (Finset.mem_filter.mpr ⟨hi,h⟩)
        simp[unitFee60,k]
       rw[←eq]
       exact Finset.sum_le_sum_of_subset (fun i hi=>inc i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
      clear * - paid part
      omega) costs
    (by rw[natDegree_one,unitLoss60,unitGcd60];exact pr) ok.funds c sh (fun i=>(up i).2.2)
 have ad':=c.gd
 have bd':=c.bd.trans c.high
 rw[h] at ad' bd'
 obtain ⟨v⟩:=vert_of gn (Nat.eq_zero_of_le_zero ad') bd' (show 1048575≤1048575+0 from le_rfl)
    (show cost D≤361402 from tu.trans (by decide))
 have sh':=v.assemble recov.jet.gn recov.rel qn cp pd (fun i=>(up i).2.1) sep
 have e:A.natDegree≤v.e:=(natDegree_map_eq_of_injective mi A).symm.trans_le v.bd
 have rn:=hres44 t ct recov e
 have hc:=(capNative51 ct 0).2.2.1
 have fn (i:↥Y₀):Push.form (D.f1.map μ) 4 (R i) (S i)≠0:=by
   have hd:(D.f1.map μ).natDegree=4:=ct.hc
   apply form_nz (qn i) hd.le
   change V(y i) (D.f1.map μ)≠0
   rw[(up i).1,←liftRat_eval]
   exact (_root_.map_ne_zero _).mpr (slope60 N (graph i (ys i.property))).2
 have splitT (i:↥Y₀):SplitT (D.f1.map μ) (a.map μ) (μ 1) (S i):=by
   rw[sn i]
   exact ⟨1,one_dvd _,one_ne_zero,isCoprime_one_left,isCoprime_one_left⟩
 have hits (i:↥Y₀):hasHits D 1 (R i) (S i):=by
   exact shrink (c:=1) (q:=1) (B:=1*1) (A:=P i) D (one_mul _).symm (one_mul _).symm
    isCoprime_one_left ((strong i (ys i.property)).trans (Nat.add_le_add_right (Nat.add_le_add_left sloss _) _))
 have j:Joined60 D 1 1 1 loss R S:=by
   have pole:∃G:L[X],G∣μ 1∧G∣μ (EuclideanDomain.gcd 1 (D.gj 0))∧∀i,∃C₀ M:L[X],IsCoprime (μ 1) C₀∧IsCoprime (μ 1) M ∧
      C₀^4*Push.form (D.f1.map μ) 4 (R i) (S i)=(μ 1)^4*G*M:=by
     rw[map_one]
     exact ⟨1,one_dvd _,one_dvd _,fun i=>⟨1,Push.form (D.f1.map μ) 4 (R i) (S i),isCoprime_one_left,isCoprime_one_left,by simp⟩⟩
   refine ⟨?_,?_,?_,?_,isCoprime_one_left,fun i j=>by rw[map_one];exact one_dvd _,dvd_refl _,pole,fun i=>by rw[map_one];exact one_dvd _⟩
   ·intro i
    have sig:=signalOne60 (c:=1) (q:=1) (B:=1*1) (A:=P i) (one_mul _).symm (one_mul _).symm
      isCoprime_one_left (strong i (ys i.property))
    simp only[wage,target_eq,marksLow_eq]
    exact sig
   ·intro i;rw[map_one];exact isCoprime_one_left
   ·intro i j;rw[map_one];exact one_dvd _
   intro i
   rw[map_one]
   exact ⟨1,Push.form (D.f1.map μ) 4 (R i) (S i),isCoprime_one_left,isCoprime_one_left,by simp⟩
 let k:Survey D 1 0 ((1:K[X]).natDegree-0) dL (a.map μ) (A.map μ):=⟨Y₀,by omega,R,S,v,⟨sh',ct.hc,hc,rn,fn,Nat.le_add_right _ _⟩,
    (fun i=>by rw[sn i,natDegree_one];exact Nat.zero_le _),fun i=>(up i).2.2,hits,splitT,
    one_ne_zero,ct,cap⟩
 refine ⟨V,A,a,recov,k,j,?_⟩
 by_cases l:40*loss≤40*ℓ+D.n0
 ·exact Or.inl (by rw[Nat.sub_eq_zero_of_le l,Nat.cast_zero,zero_div])
 right
 refine ⟨⟨rfl,?_⟩,ℓ,?_,?_⟩
 ·intro n nk i h
  change wage R S (Field44.target D) (idle70 D) (some (point n)) i=1 at h
  have hit:(μ (P i)).eval (point n)=ι (D.y n):=by
   by_contra bad; rw[wage,sn i,Field44.target_eq,eval_one,mul_one] at h;change (if (μ (P i)).eval (point n)=ι (D.y n) then idle70 D (point n) else 0)=1 at h;rw[if_neg bad] at h;exact Nat.zero_ne_one h
  change valueG 1048575 (4*1048575+cost D) 4 (D.f1.map μ) R S (some (point n)) i=0
  have yes:=fitZero70 ct (P i) (graph i (ys i.property)).1 n nk hit
  simpa only [valueG,Push.up,Push.dn,sn,R] using yes
 ·rw [Nat.cast_sub (by omega)]
  push_cast
  have q:(4:ℝ)*ℓ≤D.n0+300:=by exact_mod_cast quarter
  linarith only[q]
 intro i
 have s0:=money70 (D:=D) (P i) ℓ (fits i (ys i.property))
 change (1477060:ℝ)-ℓ≤∑j:I,((wage R S (Field44.target D) (marksLow D 1) (some (point j)) i:ℝ)+
   (wage R S (Field44.target D) (idle70 D) (some (point j)) i:ℝ))
 simpa only [wage,sn,R] using s0
end Plain60
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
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
open Push Field44 LinearJet.Pencil.Reduced.Equiv
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Plain60
variable {U:Finset K} {P:K→ K[X]} {ℓ:ℕ} {s:KerD45Syzygy D}
local notation "τ" => (fun y:K=>φ (P y))
theorem blocked60 {loss:ℕ} (sloss:loss≤gapLoss63 D) (δ:ℤ) (pos:0≤δ) (gl:2*(loss:ℤ)≤(D.n0:ℤ)+δ)
 (ct:ChartNative47 D) (cap:∀i,D.k i≤3)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (fits:∀y∈U,1479061≤(fitsProjective47 D (P y) 1 1).card+(ℓ+2001))
 (mass:∀y∈U,FullSignal67 D (fitsProjective47 D (P y) 1 1))
 (strong:∀y∈U,1477060≤(fitsProjective47 D (P y) (1*1) 1 \
  (Finset.univ.filter fun i=>D.k i=0)).card+loss+Tloss47 D 1)
 (many:59000000000≤U.card)
 (input:AbInput47 s) (le:ℓ≤D.n0) (half:2*ℓ≤D.n0+2) (quarter:4*ℓ≤D.n0+300)
 (subloss:4*(ℓ:ℤ)+δ≤D.n0+300)
 (bad:((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 ∧ (D.n0:ℤ)-δ≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*δ≤346616128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)):False:=by
 obtain ⟨ok,pr,gate⟩:=price60 ct input le half quarter sloss δ pos gl subloss bad
 obtain ⟨t,fc,_⟩:=input
 obtain ⟨d,N⟩:=FifthJet.native_exists K
 obtain ⟨dL,NL⟩:=FifthJet.native_exists L
 obtain ⟨V,A,a,recov,k,sd,gift⟩:=field60 N NL (sloss.trans (gapLoss63_le D)) quarter ct cap inj deg graph fits mass strong many ok t fc pr
 obtain ⟨H,M⟩:=unitRoof60 D
 obtain ⟨tp,jet⟩:=unitInput60 D
 exact k.solve60 (limit:=0) NL gift sd (fun he=>Survey.leadingDiv60 k t recov he)
  t fc tp jet (nodes60 D) one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
      (by simp) H M
  ⟨D.gj 2,(one_mul _).symm,isCoprime_one_left⟩ ok.funds
  (by rw[unitLoss60];exact pr.1) (Nat.zero_le _)
  (by rw[natDegree_one,unitLoss60,unitGcd60];exact gate)
theorem priceAB60 (ct:ChartNative47 D) (cap:∀i,D.k i≤3)
 (input:AbInput47 s)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (C₀:Finset I) (low:∀i∈C₀,D.k i=0) (le:ℓ≤C₀.card) (subHalf:2*ℓ≤C₀.card) (sm:C₀.card≤D.n0) (half:2*ℓ≤D.n0+2) (quarter:4*ℓ≤C₀.card+300)
 (fits:∀y∈U,1479061≤((fitsProjective47 D (P y) 1 1)\C₀).card+(ℓ+2001))
 (signal:∀y∈U,FullSignal67 D (fitsProjective47 D (P y) 1 1))
 (many:59000000000≤U.card):
 346616128000000-1100000000*((D.W_F:ℤ)-5242874)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)<((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 ∧ (D.n0:ℤ)-((D.n0:ℤ)-C₀.card)≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*((D.n0:ℤ)-C₀.card):=by
 have n:=D.hWF_lo
 have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by unfold cost;rw[show wY=1048575 from rfl] at n ⊢;omega
 rw[←nc]
 -- Keep the count of omitted zero-order sites in the scalar payment.
 let Z₀:Finset I:=Finset.univ.filter fun i=>D.k i=0
 have zc:Z₀.card=D.n0:=by unfold n0; rfl
 have inside:C₀⊆Z₀:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,low i hi⟩
 have diff:(Z₀ \ C₀).card=D.n0-C₀.card:=by rw[Finset.card_sdiff_of_subset inside,zc]
 let loss:=min (gapLoss63 D) (ℓ+(D.n0-C₀.card))
 have sloss:loss≤gapLoss63 D:=min_le_left _ _
 have gl:2*(loss:ℤ)≤(D.n0:ℤ)+((D.n0:ℤ)-C₀.card):=by
  have k:loss≤ℓ+(D.n0-C₀.card):=min_le_right _ _
  clear * - k subHalf sm
  omega
 have improve (y:K) (hy:y∈U):
   1477060≤(fitsProjective47 D (P y) 1 1 \ Z₀).card+loss:=by
  let A:=fitsProjective47 D (P y) 1 1
  have cover:A \ C₀⊆(A \ Z₀)∪(Z₀ \ C₀):=by
   intro i hi
   obtain ⟨ia,ic⟩:=Finset.mem_sdiff.mp hi
   by_cases iz:i∈Z₀
   · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨iz,ic⟩)
   exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ia,iz⟩)
  have bound:=(Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  rw[diff] at bound
  have h:1479061≤(A \ C₀).card+(ℓ+2001):=fits y hy
  have k:1477060≤(A \ Z₀).card+gapLoss63 D:=(signal y hy).1
  change 1477060≤(A \ Z₀).card+loss
  unfold loss
  clear * - bound h k
  omega
 exact lt_of_not_ge (blocked60 (ℓ:=ℓ) sloss ((D.n0:ℤ)-C₀.card) (by omega) gl ct cap inj deg graph
   (fun i hi=>(fits _ hi).trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _))
   signal (fun y hy=>by rw[one_mul];exact (improve y hy).trans (Nat.le_add_right _ _)) many input (le.trans sm) half (by clear * - sm quarter;omega) (by clear * - quarter;omega))
end Plain60
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitPlainClose60

section UnitLine60
namespace ProximityPrize.SubmissionBinaryLower.Affine60
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
noncomputable section
local notation (priority := high) "X" => Polynomial.X
section
private theorem one_row (W T w i:ℕ) (h:i≤T):
 W*T+w*i*i≤ (W-w*i)*(T-i)+i*(W+w*T):=by
 have a:=Nat.mul_le_mul_right (T-i) (show W≤ W-w*i+w*i by omega)
 have f (u:ℕ):u*(T-i)+u*i=u*T:=by rw[←mul_add,Nat.sub_add_cancel h]
 nlinarith only[a,f W,f (w*i)]
theorem area (W T w d:ℕ) (h:d≤T):
 (d+1)*(6*W*T+w*d*(2*d+1))≤
  6*(∑i∈Finset.range (d+1),(W-w*i)*(T-i))+3*d*(d+1)*(W+w*T):=by
 induction d with
 | zero=>simp;exact le_of_eq (by ring)
 | succ d ih=>
  rw[Finset.sum_range_succ]
  have a:=ih (Nat.le_of_succ_le h)
  have b:=one_row W T w (d+1) h
  nlinarith only[a,b]
theorem columns (b:Box):
 (b.d+1)*(6*(b.W+1)*(b.T+1)+b.w*b.d*(2*b.d+1))≤
  6*Fintype.card (Col b)+3*b.d*(b.d+1)*((b.W+1)+b.w*(b.T+1)):=by
 simp only[Col,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun i=>(b.W+1-b.w*i)*(b.T+1-i))]
 exact area _ _ _ _ (b.h.trans (Nat.le_succ _))
end
section
def scale (a:ℕ):ℕ:=(a+4)/5
theorem scale_lb (a:ℕ):a≤5*scale a:=by unfold scale;omega
theorem scale_bill (a:ℕ) (h:10000≤a∧5∣a):
 2500000*(scale a*(scale a+1))≤100050*a^2:=by
 obtain ⟨ha,k,rfl⟩:=h
 have hs:scale (5*k)=k:=by unfold scale;omega
 rw[hs]
 nlinarith only[ha]
def level (F n j r reg n3:ℕ):ℕ:=
 (10485659389*1000000000000+1000478*F+3108241040000000*n+
  10000123080000000*j+194667960000000*r-
  2196610000000*reg-4682640000000*n3)/1000000000000
def crate (F n j r reg n3:ℕ):Box:=⟨1048575,level F n j r reg n3,20000,362279250,by decide⟩
structure Range (F n j r k reg n3 n1:ℕ):Prop where
 n0:n≤15000
 joint:j≤10000
 motion:r≤k
 extra:k≤10933
 many:reg+n3≤2097152
 joint1:j≤n1
 manyB:2074000≤reg+n3
 defic:level F n j r reg n3+2950*n+10050*(n1-j)≤14100*1477060+301256000
theorem ceiling {F n j r k reg n3 n1:ℕ} (h:Range F n j r k reg n3 n1):level F n j r reg n3≤21500000000:=by
 have:=h.defic
 omega
private theorem level_bounds (F n j r reg n3:ℕ) (h56:reg+n3≤2097152):
 let L:=level F n j r reg n3
 1000000000000*L+2196610000000*reg+4682640000000*n3 ≤
   10485659389*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*r ∧
 10485659389*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*r <
   1000000000000*(L+1)+2196610000000*reg+4682640000000*n3:=by
 dsimp only
 set S:=10485659389*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*r
 have hs:2196610000000*reg+4682640000000*n3≤S:=by dsimp only[S];linarith only[h56]
 have eq:S-2196610000000*reg-4682640000000*n3+2196610000000*reg+4682640000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-2196610000000*reg-4682640000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-2196610000000*reg-4682640000000*n3) (b:=1000000000000) (by decide)
 unfold level
 constructor<;>linarith only[eq,hd1,hd2]
/-- The level already controls the number of active sites. -/
theorem funds_ceiling68 {F n j r k reg n3 n1:ℕ} (h:Range F n j r k reg n3 n1):
 F≤10660000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(level_bounds F n j r reg n3 many).2
 omega
theorem fieldEnough {F n j r k reg n3 n1 A:ℕ} (h:Range F n j r k reg n3 n1)
 (a:2500000*(6*A)+
    (3*(362279250+1)*213262500000+2500000*14099*14100*14101)*reg+
    (3*(362279250+1)*450000000000+2500000*19999*20000*20001)*n3 ≤
    3*(362279250+1)*100050*F+
    2500000*((3*(362279250+1)*11150*11151-11149*11150*11151)*n+
             (3*(362279250+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (TriangleW 2790 (level F n j r reg n3+362279250*r+20000*k) 1048575)<
 Fintype.card (Col (crate F n j r reg n3)):=by
 have c:=columns (crate F n j r reg n3)
 simp only[crate] at c ⊢
 have funds:=funds_ceiling68 h
 rcases h with ⟨h1,h2,h3,h4,h56,h7,manyB,h9⟩
 obtain ⟨_,hhi⟩:=level_bounds F n j r reg n3 h56
 have hcap:1048575*2790≤level F n j r reg n3+362279250*r+20000*k+1:=by linarith only[a,hhi,h56]
 have mw:=rows_sizeW_eq 2790 (level F n j r reg n3+362279250*r+20000*k) 1048575 hcap
 linarith only[c,mw,a,hhi,h4,funds,manyB,h1,h2,show r≤10933 by omega,Nat.zero_le reg,Nat.zero_le n3]
end
end
end ProximityPrize.SubmissionBinaryLower.Affine60
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open B6407NativeLabelAssembly B6407NativePlace B6407NativePlace.Fourth47
open B6401QuotInterp B6402HardFactor B6407GradedShear
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
variable {D:KerD45Data}
set_option maxHeartbeats 2000000
open Family47
def PaidBase72 (D:KerD45Data):Prop :=
 346616128000000-1100000000*((D.W_F:ℤ)-5242874)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)≤
      (4300000000000+(if D.n0≤2000 then 0 else 300000000000))+20000000*(back49 D 1 1 1:ℤ)
def Paid60 (D:KerD45Data):Prop := PaidBase72 D ∨ UnitGood72 D
def UnitPriceG60:Prop :=
 ∀{D:KerD45Data} {s:KerD45Syzygy D},GTame47 s → Paid60 D
def PaidSubset64 (D:KerD45Data) (c:ℕ):Prop :=
 346616128000000-1100000000*((D.W_F:ℤ)-5242874)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)≤
      ((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 ∧ c≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*((D.n0:ℤ)-c)+20000000*(back49 D 1 1 1:ℤ)
theorem Area.price54 (ar:Area D) (l c:ℕ) (ps:PaidBase72 D ∨ PaidSubset64 D c) (sm:c≤D.n0) {a:ℤ} {B:ℕ}
  (ticket:Ticket54 a B) (buy:Credit54 a l c):
  ∃s:ℤ,Graph47.Ledger.quote51 D (2*(l+2001)) s (B-7651) ∧
   Graph47.Ledger.rate D 1 1 1 0 (l+2001) s c:=by
 obtain ⟨_,ll,cc,ia⟩:=buy
 have ht:=ar.ok.2
 have hx:HeightSlack47 D 0=0:=by unfold HeightSlack47;omega
 have exc:=ar.exc
 obtain ⟨N,hN,s,d,m,e,x,y,p,u1,u2,u3,u4,u5,ka,lv⟩:=
  ticket.2 ((D.n0:ℤ)+D.n1+D.n3) (by positivity) (by omega) (by omega)
 unfold Graph47.Ledger.quote51 Graph47.Ledger.bad Graph47.Ledger.rate
 simp only[hx,natDegree_one]
 have bound:(targets D).card≤N:=by
  have u:(targets D).card≤(regular D).card:=Finset.card_image_le
  have v:=sumsR D
  omega
 refine ⟨s,⟨N,bound,d,m,e,x,y,p,u1,u2,?_,?_,?_,lv⟩,?_⟩
 ·clear * - u3;omega
 ·clear * - u4 u2 ll sm ht;omega
 ·clear * - u5;omega
 rcases ps with ps|ps
 · unfold PaidBase72 at ps
   clear * - ps ka sm ia
   split_ifs at ps ka <;> omega
 unfold PaidSubset64 at ps
 clear * - ps ka sm ia cc
 split_ifs at ps ka <;> omega
theorem layered51 (gprice:UnitPriceG60) {D:KerD45Data} (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (rt:Route47 D)
  (U:Finset K) (P:K→ K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
  (l:ℕ) (C:Finset I) (loC:∀i∈C,D.k i=0)
  (fits:∀y∈U,1479061≤((fitsProjective47 D (P y) 1 1)\C).card+(l+2001))
  (signal:∀y∈U,FullSignal67 D (fitsProjective47 D (P y) 1 1))
  (sm:C.card≤D.n0) (B:ℕ) (ok:UnitCoupon72 l C.card B):
  U.card≤B:=by
 obtain ⟨⟨b₀,leB,a,tk,buy⟩,ofr⟩:=ok
 by_cases special:UnitGood72 D
 ·obtain ⟨s,q,ok⟩:=unitRate72 l C.card special sm (ofr (by have := special.2.1;omega))
  have minB:=tk.1
  exact (layerUnit72 ct cap U P inj deg graph _ (by omega) C loC fits _ _ q ok).trans (by omega)
 have minB:=tk.1
 by_cases many:59000000000≤U.card
 case neg=>omega
 obtain ⟨s,side⟩:=rt
 have pair:Area D∧(PaidBase72 D ∨ PaidSubset64 D C.card):=by
  rcases side with t|t
  ·exact ⟨Area.g47 t.1 t.2,Or.inl ((gprice t).resolve_right special)⟩
  refine ⟨Area.ab47 t,Or.inr ?_⟩
  have qq:=buy.1
  have h:=buy.2.1
  have p:=Plain60.priceAB60 (ℓ:=l) ct cap t inj deg graph C loC (by omega) h sm (by omega) (by omega) fits signal many
  unfold PaidSubset64
  clear * - p
  split_ifs at * <;> omega
 obtain ⟨s',q,b⟩:=pair.1.price54 l C.card pair.2 sm tk buy
 refine le_trans (layer51 ct cap U P inj deg graph _ C loC fits _ _ q b) ?_
 omega
theorem scalar51 (gprice:UnitPriceG60):ScalarLaw51:=by
 intro u g U P Az low same many gap63 live
 have cap:g.WF≤5664000:=by
  obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega:0<U.card)
  obtain ⟨d,s,_,t⟩:=live j hj
  have ar:Area d.D:=by
   rcases t with t|t
   ·exact Area.g47 t.1 t.2
   exact Area.ab47 t
  have ht:=ar.cap
  unfold N47.H at ht
  rw[d.weight] at ht
  omega
 obtain ⟨A,b,c⟩:=N47.clean47 g low cap
 obtain ⟨z,hz,cz⟩:∃z∈U,z∉A:=by
  by_contra! h
  have:=Finset.card_le_card (show U⊆A from fun z hz=>h z hz)
  omega
 obtain ⟨d,s,ds,side⟩:=live z hz
 have ct:=N47.chart47 d (c z cz)
 have each (y:K) (hy:y∈U):
   (P y).natDegree≤1048575 ∧
   (d.D.f0.eval (P y)=d.D.f1.eval (P y)*(P y).derivative∧d.D.f1.eval (P y)≠0) ∧
   1479061≤((fitsProjective47 d.D (P y) 1 1)\(∅:Finset I)).card+2001:=by
  obtain ⟨e,_,_⟩:=live y hy
  rw[←e.message]
  have hh:d.D.F=e.D.F:=d.contact.trans ((same z y).trans e.contact.symm)
  refine ⟨e.D.hPdeg,?_,?_⟩
  ·have h0:d.D.f0=e.D.f0:=by
    unfold KerD45Data.f0
    rw[hh]
   have h1:d.D.f1=e.D.f1:=by
    unfold KerD45Data.f1
    rw[hh]
   rw[h0,h1]
   refine ⟨?_,e.D.f1_eval_P_ne_zero⟩
   have h:=Projective47.at_real47 e.D
   rw[mul_comm]
   exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  ·have sub:e.D.Az⊆fitsProjective47 d.D e.D.P 1 1:=by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
     rw[e.D.hagree i hi,e.received,d.received,eval_one,mul_one,mul_zero,mul_zero]⟩
   rw[Finset.sdiff_empty]
   have ha:1477060≤e.D.Az.card:=e.D.hAz_card
   have:=Finset.card_le_card sub
   omega
 let T:=U.image P
 choose! r hr he using show ∀Q∈T,∃y∈U,P y=Q from fun Q h=>Finset.mem_image.mp h
 let V:=T.image r
 have sub:V⊆U:=by
  intro y hy
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hy
  exact hr Q hQ
 have inj:Set.InjOn P V:=by
  intro x hx y hy e
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨R,hR,rfl⟩:=Finset.mem_image.mp hy
  rw[he Q hQ,he R hR] at e
  exact congrArg r e
 have sur:T⊆V.image P:=fun Q hQ=>Finset.mem_image.mpr ⟨r Q,Finset.mem_image_of_mem _ hQ,he Q hQ⟩
 have sig63:∀y∈V,FullSignal67 d.D (fitsProjective47 d.D (P y) 1 1):=by
  intro y hy
  obtain ⟨e,_,_⟩:=live y (sub hy)
  refine gapSignal63 d.D (Az y) _ ?_ ?_ ?_
  ·rw[←e.fitSet];exact e.D.hAz_card
  ·rw[d.weight,d.orders];exact gap63 y (sub hy)
  intro i hi _
  rw[←e.message]
  rw[←e.fitSet] at hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
    rw[e.D.hagree i hi,e.received,d.received,eval_one,mul_one,mul_zero,mul_zero]⟩
 have bnd:=layered51 gprice ct ds ⟨s,side⟩ V P inj (fun y h=>(each y (sub h)).1)
  (fun y h=>(each y (sub h)).2.1) 0 ∅ (by simp) (fun y h=>(each y (sub h)).2.2)
  sig63 (by simp) _ (unitBuy0x8 (by simp) (by simp) (by simp))
 exact ((Finset.card_le_card sur).trans Finset.card_image_le).trans_lt (bnd.trans_lt (by decide))
end
section
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
section
open AlphaTerminalLog6430
noncomputable def earnedBack71 (D:KerD45Data) (r t u:K[X]):ℕ:=
 back49 D r t u+(u.natDegree+9*t.natDegree)
def Account60 (D:KerD45Data) (r t u:K[X]) (i:ℕ):Prop :=
 Price72 ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
   (earnedBack71 D r t u) (poleBoost72 t) ∧
 ((D.n0:ℚ)+D.n1+D.n3≤23300 ∧ (D.n0:ℚ)+D.n1≤19000 ∧
 ((D.W_F:ℚ)-5242874)+3*((D.n0:ℚ)+D.n1)≤343800)
def Terms60 (t n m v db dt du ix back j l g:ℤ):Prop:=
   1387204070649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 ∧
   -1712859929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0
def TermsG68 (t n m v db dt du ix back j l g:ℤ):Prop:=
   1286300809476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0 ∧
   -1804739190523008+3919575600*t-87101680*back+9222815149*n+32810605600*m+12578354149*v-7862777960*db-7490744480*dt-3832473920*du+8710168000*ix-3306763251*j≤0
def TermsE68 (t n m v db dt du ix back j l g:ℤ):Prop:=
   1387205366649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0 ∧
   -1720410633350144+3601720800*t-80038240*back+10921074642*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525546518*j≤0
variable {r t u:K[X]} {i:ℕ}
theorem Account60.bounds (ac:Account60 D r t u i):
  150*r.natDegree+230*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=by
 exact ⟨by exact_mod_cast ac.1.span,by exact_mod_cast ac.1.few⟩
theorem Account60.paid (ac:Account60 D 1 1 1 0):Paid60 D:=by
 have p:=ac.1.unit (by simp) (by simp) (by simp) rfl
 by_cases easy:UnitExcess72 D≤0
 ·left
  unfold PaidBase72
  unfold UnitExcess72 at easy
  split <;> omega
 right
 refine ⟨lt_of_not_ge easy,?_⟩
 simp only[earnedBack71,natDegree_one,mul_zero,add_zero,Nat.sub_zero] at p
 rcases p with h|⟨size,lo,hi⟩
 ·exfalso
  apply easy
  unfold UnitExcess72
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  linarith only[h]
 unfold UnitExcess72
 refine ⟨by exact_mod_cast size,?_,?_⟩
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  linarith only[lo]
 apply (Int.cast_le (R:=ℚ)).mp
 push_cast
 linarith only[hi]
structure AccountB68 (D:KerD45Data) (r t u:K[X]) (i:ℕ):Prop where
 base : Account60 D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬Graph47.Ledger.shade49 D r t u i (2001+l+Tloss47 D t) g 510 →
  Terms60 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (earnedBack71 D r t u) (Tloss47 D t) l g
theorem AccountB68.bounds (ac:AccountB68 D r t u i):
  150*r.natDegree+230*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.bounds
structure AccountG68 (D:KerD45Data) (r t u:K[X]) (i:ℕ):Prop where
 base : Account60 D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬Graph47.Ledger.shade49 D r t u i (2001+l+Tloss47 D t) g 510 →
  TermsG68 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (earnedBack71 D r t u) (Tloss47 D t) l g
theorem AccountG68.bounds (ac:AccountG68 D r t u i):
  150*r.natDegree+230*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.bounds
structure AccountE68 (D:KerD45Data) (r t u:K[X]) (i:ℕ):Prop where
 base : Account60 D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬Graph47.Ledger.shade49 D r t u i (2001+l+Tloss47 D t) g 510 →
  TermsE68 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (earnedBack71 D r t u) (Tloss47 D t) l g
theorem AccountE68.bounds (ac:AccountE68 D r t u i):
  150*r.natDegree+230*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.bounds

def TermsH70 (t n m v db dt du ix back j l g:ℤ):Prop:=
   1202808589236608-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0 ∧
   -1977031410763392+4192880400*t-93175120*back+9626905311*n+38273924120*m+12287838271*v-8411034840*db-8013060320*dt-4099705280*du+9317512000*ix-4234141329*j≤0
structure AccountH70 (D:KerD45Data) (r t u:K[X]) (i:ℕ):Prop where
 base : Account60 D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬Graph47.Ledger.shade49 D r t u i (2001+l+Tloss47 D t) g 510 →
  TermsH70 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (earnedBack71 D r t u) (Tloss47 D t) l g
theorem AccountH70.bounds (ac:AccountH70 D r t u i):
  150*r.natDegree+230*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.bounds
def TermsH71 (t n m v db dt du ix back j l g:ℤ):Prop:=
   1112924046107264-3503538800*t-99921360*back-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0 ∧
   -2065987953892736+4496461200*t-99921360*back+10070561623*n+21131872160*m+11975527543*v-9020027000*db-8593236960*dt-4396539840*du+9992136000*ix+17754646983*j≤0
structure AccountH71 (D:KerD45Data) (r t u:K[X]) (i:ℕ):Prop where
 base : Account60 D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬Graph47.Ledger.shade49 D r t u i (2001+l+Tloss47 D t) g 510 →
  TermsH71 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (earnedBack71 D r t u) (Tloss47 D t) l g
theorem AccountH71.bounds (ac:AccountH71 D r t u i):
  150*r.natDegree+230*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.bounds
private theorem limitH71 (t n m v db dt du ix back j:ℚ)
 (span:150*db+230*dt+90*n+183*ix≤1640000)
 (area:n+m+v≤23300) (low:n+m≤19000) (rg:t+3*(n+m)≤343800)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1712859929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -2065987953892736+4496461200*t-99921360*back+10070561623*n+21131872160*m+11975527543*v-9020027000*db-8593236960*dt-4396539840*du+9992136000*ix+17754646983*j≤0:=by
 linarith

def TermsH73 (t n m v db dt du ix back j l g boost:ℤ):Prop:=
   1129732028699520-3561182000*t-98640400*(back+boost)-1813420525*n-3047282880*m+4434357795*v-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0 ∧
   -1905307971300480+4438818000*t-98640400*back+9986579475*n+20952717120*m+12034357795*v-8904392360*db-8483074400*dt-4340177600*du+9864040000*ix+17026718795*j≤0
structure AccountH73 (D:KerD45Data) (r t u:K[X]) (i:ℕ):Prop where
 base : Account60 D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬Graph47.Ledger.shade49 D r t u i (2001+l+Tloss47 D t) g 510 →
  TermsH73 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (earnedBack71 D r t u) (Tloss47 D t) l g (poleBoost72 t)
theorem AccountH73.bounds (ac:AccountH73 D r t u i):
  150*r.natDegree+230*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.bounds
private theorem limitH73 (t n m v db dt du ix back j:ℚ)
 (span:150*db+230*dt+90*n+183*ix≤1640000)
 (area:n+m+v≤23300) (low:n+m≤19000) (rg:t+3*(n+m)≤343800)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1712859929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1905307971300480+4438818000*t-98640400*back+9986579475*n+20952717120*m+12034357795*v-8904392360*db-8483074400*dt-4340177600*du+9864040000*ix+17026718795*j≤0:=by
 linarith

def TermsH74 (t n m v db dt du ix back j l g boost:ℤ):Prop:=
   1149687952809984-3629052800*t-97132160*(back+boost)+1369518808*n-3259896440*m+4505231208*v-9538319880*db-3267330560*dt+3726184960*du-7770572800*ix-17407055312*j-17968000000*l+27200000000*g<0 ∧
   -1885352047190016+4370947200*t-97132160*back+7401518808*n+20740103560*m+12105231208*v-9538319880*db-8353365760*dt-4273815040*du+9713216000*ix+16160944688*j≤0
structure AccountH74 (D:KerD45Data) (r t u:K[X]) (i:ℕ):Prop where
 base : Account60 D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬Graph47.Ledger.shade49 D r t u i (2001+l+Tloss47 D t) g 510 →
  TermsH74 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (earnedBack71 D r t u) (Tloss47 D t) l g (poleBoost72 t)
theorem AccountH74.bounds (ac:AccountH74 D r t u i):
  150*r.natDegree+230*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.bounds
private theorem limitH74 (t n m v db dt du ix back j:ℚ)
 (span:150*db+230*dt+90*n+183*ix≤1640000)
 (area:n+m+v≤23300) (low:n+m≤19000) (rg:t+3*(n+m)≤343800)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1712859929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1885352047190016+4370947200*t-97132160*back+7401518808*n+20740103560*m+12105231208*v-9538319880*db-8353365760*dt-4273815040*du+9713216000*ix+16160944688*j≤0:=by
 linarith

def TermsH72 (t n m v db dt du ix back j l g:ℤ):Prop:=
   1316998209190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0 ∧
   -1861913790809984+3821446800*t-84921040*back+9082024887*n+19023791480*m+12674039447*v-7665929200*db-7303209440*dt-3736525760*du+8492104000*ix+8828588647*j≤0
structure AccountH72 (D:KerD45Data) (r t u:K[X]) (i:ℕ):Prop where
 base : Account60 D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬Graph47.Ledger.shade49 D r t u i (2001+l+Tloss47 D t) g 510 →
  TermsH72 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (earnedBack71 D r t u) (Tloss47 D t) l g
theorem AccountH72.bounds (ac:AccountH72 D r t u i):
  150*r.natDegree+230*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.bounds
private theorem limitH72 (t n m v db dt du ix back j:ℚ)
 (span:150*db+230*dt+90*n+183*ix≤1640000)
 (area:n+m+v≤23300) (low:n+m≤19000) (rg:t+3*(n+m)≤343800)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1712859929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1861913790809984+3821446800*t-84921040*back+9082024887*n+19023791480*m+12674039447*v-7665929200*db-7303209440*dt-3736525760*du+8492104000*ix+8828588647*j≤0:=by
 linarith

private theorem limitH70 (t n m v db dt du ix back j:ℚ)
 (span:150*db+230*dt+90*n+183*ix≤1640000)
 (area:n+m+v≤23300) (low:n+m≤19000) (rg:t+3*(n+m)≤343800)
 (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1712859929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1977031410763392+4192880400*t-93175120*back+9626905311*n+38273924120*m+12287838271*v-8411034840*db-8013060320*dt-4099705280*du+9317512000*ix-4234141329*j≤0:=by
 linarith

private theorem limitG68 (t n m v db dt du ix back j:ℚ)
 (span:150*db+230*dt+90*n+183*ix≤1640000)
 (area:n+m+v≤23300) (low:n+m≤19000) (rg:t+3*(n+m)≤343800)
 (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1712859929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1804739190523008+3919575600*t-87101680*back+9222815149*n+32810605600*m+12578354149*v-7862777960*db-7490744480*dt-3832473920*du+8710168000*ix-3306763251*j≤0:=by
 linarith

private theorem limitE68 (t n m v db dt du ix back j:ℚ)
 (span:150*db+230*dt+90*n+183*ix≤1640000)
 (area:n+m+v≤23300) (low:n+m≤19000) (rg:t+3*(n+m)≤343800)
 (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1712859929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1720410633350144+3601720800*t-80038240*back+10921074642*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525546518*j≤0:=by
 linarith

set_option maxHeartbeats 6000000 in
theorem Account60.split68 (ac:Account60 D r t u i) (tn:t≠0) (b72:poleBoost72 t≤50*Graph47.Ledger.tCut50 D t) :
 AccountB68 D r t u i ∨ AccountG68 D r t u i ∨ AccountE68 D r t u i ∨ AccountH70 D r t u i ∨ AccountH71 D r t u i ∨ AccountH72 D r t u i ∨ AccountH73 D r t u i ∨ AccountH74 D r t u i:=by
 rcases ac.1.fixed72 (Tloss47 D t) (by positivity)
   (by exact_mod_cast Tloss47_t D tn) (by exact_mod_cast Tloss47_n D t) with gate|gate|gate|gate|gate|gate|gate|gate
 ·left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (Tloss47 D t) l g (by positivity)
    (by exact_mod_cast Tloss47_t D tn) (by exact_mod_cast Tloss47_n D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  unfold Graph47.Ledger.shade49 back49 at no
  have x: -341516128000+1100000*((D.W_F:ℤ)-5242874)+20000*((earnedBack71 D r t u:ℤ)+poleBoost72 t)+
     3863250*D.n0+1413000*D.n1-1336750*D.n3-8000000*r.natDegree-9680000*t.natDegree-
     1120000*u.natDegree-8400000*i-5519750*Tloss47 D t-8100000*l+12000000*g≤0:=by
   clear * - no b72
   unfold earnedBack71 back49
   omega
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold Terms60
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact p2
 ·right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (Tloss47 D t) l g (by positivity)
    (by exact_mod_cast Tloss47_t D tn) (by exact_mod_cast Tloss47_n D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  unfold Graph47.Ledger.shade49 back49 at no
  have x: -341516128000+1100000*((D.W_F:ℤ)-5242874)+20000*((earnedBack71 D r t u:ℤ)+poleBoost72 t)+
     3863250*D.n0+1413000*D.n1-1336750*D.n3-8000000*r.natDegree-9680000*t.natDegree-
     1120000*u.natDegree-8400000*i-5519750*Tloss47 D t-8100000*l+12000000*g≤0:=by
   clear * - no b72
   unfold earnedBack71 back49
   omega
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold TermsG68
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact limitG68 _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast Tloss47_t D tn) p2
 ·right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (Tloss47 D t) l g (by positivity)
    (by exact_mod_cast Tloss47_t D tn) (by exact_mod_cast Tloss47_n D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  unfold Graph47.Ledger.shade49 back49 at no
  have x: -341516128000+1100000*((D.W_F:ℤ)-5242874)+20000*((earnedBack71 D r t u:ℤ)+poleBoost72 t)+
     3863250*D.n0+1413000*D.n1-1336750*D.n3-8000000*r.natDegree-9680000*t.natDegree-
     1120000*u.natDegree-8400000*i-5519750*Tloss47 D t-8100000*l+12000000*g≤0:=by
   clear * - no b72
   unfold earnedBack71 back49
   omega
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold TermsE68
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact limitE68 _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast Tloss47_t D tn) p2
 ·right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (Tloss47 D t) l g (by positivity)
    (by exact_mod_cast Tloss47_t D tn) (by exact_mod_cast Tloss47_n D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  unfold Graph47.Ledger.shade49 back49 at no
  have x: -341516128000+1100000*((D.W_F:ℤ)-5242874)+20000*((earnedBack71 D r t u:ℤ)+poleBoost72 t)+
     3863250*D.n0+1413000*D.n1-1336750*D.n3-8000000*r.natDegree-9680000*t.natDegree-
     1120000*u.natDegree-8400000*i-5519750*Tloss47 D t-8100000*l+12000000*g≤0:=by
   clear * - no b72
   unfold earnedBack71 back49
   omega
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold TermsH70
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact limitH70 _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast Tloss47_t D tn) p2
 ·right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (Tloss47 D t) l g (by positivity)
    (by exact_mod_cast Tloss47_t D tn) (by exact_mod_cast Tloss47_n D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  unfold Graph47.Ledger.shade49 back49 at no
  have x: -341516128000+1100000*((D.W_F:ℤ)-5242874)+20000*((earnedBack71 D r t u:ℤ)+poleBoost72 t)+
     3863250*D.n0+1413000*D.n1-1336750*D.n3-8000000*r.natDegree-9680000*t.natDegree-
     1120000*u.natDegree-8400000*i-5519750*Tloss47 D t-8100000*l+12000000*g≤0:=by
   clear * - no b72
   unfold earnedBack71 back49
   omega
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold TermsH71
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact limitH71 _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast Tloss47_t D tn) p2
 ·right; right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (Tloss47 D t) l g (by positivity)
    (by exact_mod_cast Tloss47_t D tn) (by exact_mod_cast Tloss47_n D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  unfold Graph47.Ledger.shade49 back49 at no
  have x: -341516128000+1100000*((D.W_F:ℤ)-5242874)+20000*((earnedBack71 D r t u:ℤ)+poleBoost72 t)+
     3863250*D.n0+1413000*D.n1-1336750*D.n3-8000000*r.natDegree-9680000*t.natDegree-
     1120000*u.natDegree-8400000*i-5519750*Tloss47 D t-8100000*l+12000000*g≤0:=by
   clear * - no b72
   unfold earnedBack71 back49
   omega
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold TermsH72
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact limitH72 _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast Tloss47_t D tn) p2
 ·right; right; right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (Tloss47 D t) l g (by positivity)
    (by exact_mod_cast Tloss47_t D tn) (by exact_mod_cast Tloss47_n D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  unfold Graph47.Ledger.shade49 back49 at no
  have x: -341516128000+1100000*((D.W_F:ℤ)-5242874)+20000*((earnedBack71 D r t u:ℤ)+poleBoost72 t)+
     3863250*D.n0+1413000*D.n1-1336750*D.n3-8000000*r.natDegree-9680000*t.natDegree-
     1120000*u.natDegree-8400000*i-5519750*Tloss47 D t-8100000*l+12000000*g≤0:=by
   clear * - no b72
   unfold earnedBack71 back49
   omega
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold TermsH73
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact limitH73 _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast Tloss47_t D tn) p2
 ·right; right; right; right; right; right; right
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (Tloss47 D t) l g (by positivity)
    (by exact_mod_cast Tloss47_t D tn) (by exact_mod_cast Tloss47_n D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  unfold Graph47.Ledger.shade49 back49 at no
  have x: -341516128000+1100000*((D.W_F:ℤ)-5242874)+20000*((earnedBack71 D r t u:ℤ)+poleBoost72 t)+
     3863250*D.n0+1413000*D.n1-1336750*D.n3-8000000*r.natDegree-9680000*t.natDegree-
     1120000*u.natDegree-8400000*i-5519750*Tloss47 D t-8100000*l+12000000*g≤0:=by
   clear * - no b72
   unfold earnedBack71 back49
   omega
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold TermsH74
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact limitH74 _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast Tloss47_t D tn) p2
end
section
open Affine60
section
theorem directBound60 {w n m v db dt du ix back j l g reg a h q F E:ℕ}
 (ps:Terms60 ((w:ℤ)-5242874) n m v db dt du ix back j l g)
 (wf:5242874≤w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+230*dt+90*n+183*ix≤1640000) (few:n≤15000) (large:2074000≤reg+v)
 (jt:j≤dt) (jm:j≤m) (sl:h≤4*ix) (gg:q≤dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+40500*1477060+9500*v ≤
    E+10000*(4*db+du+4*dt+q+h)+40500*(l+j)) (degree:db≤g+a):
 Range F n j db (db+dt+ix) reg v m ∧
 5*level F n j db reg v<E+5*(11150*l+20000*j+2790*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v≤2097152:=by clear * - shape;omega
 obtain ⟨hlo,_⟩:=level_bounds F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)≤(back-(du+9*dt):ℕ):=by clear * - back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear * - wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(level F n j db reg v:ℤ)+2196610000000*reg+4682640000000*v ≤
   10485659389*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear * - sm jt;omega,by clear * - sm;omega,by clear * - sm;omega,h56,jm,large,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear * - jm;omega
  have hq0:(0:ℤ)≤q:=by positivity
  have hh0:(0:ℤ)≤h:=by positivity
  have:(level F n j db reg v:ℤ)+2950*n+10050*((m-j:ℕ):ℤ)≤14100*1477060+301256000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+40500*1477060+9500*v ≤
     E+10000*(4*db+du+4*dt+q+h)+40500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear * - wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)≤4*ix:=by exact_mod_cast sl
  have hggZ:(q:ℤ)≤dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)≤g+a:=by exact_mod_cast degree
  have:5*(level F n j db reg v:ℤ)<E+5*(11150*l+20000*j+2790*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ]
  exact_mod_cast this
end
noncomputable section
namespace Slot47
variable (a:Slot47)
def past (k:List L):=a.d.keys.filter fun j=>j.length<k.length ∧
 ∀P:L[X],keyMatches k P→keyMatches j P
def mass60 (k:List L):=scale (a.d.wt k)
def pack60 (y:K):=a.d.keys.filter (a.scored y)
def value60 (y:K):=∑j∈a.pack60 y,a.mass60 j
def size60 :=∑j∈a.d.keys,a.mass60 j*(a.mass60 j+1)
theorem past_eq {y:K} {k:List L} (h:a.scored y k):
 (a.pack60 y).filter (fun j=>j.length<k.length)=a.past k:=by
 ext i
 simp only[pack60,past,Finset.mem_filter]
 constructor
 ·rintro ⟨⟨hi,_,p⟩,l⟩
  refine ⟨hi,l,?_⟩
  intro s hh j
  let u:Fin k.length:=⟨j.val,j.isLt.trans l⟩
  exact (hh u).trans ((h.2 u).symm.trans (p j))
 rintro ⟨hi,l,hk⟩
 exact ⟨⟨hi,h.1,hk _ h.2⟩,l⟩
theorem past_cnt {i j:K} {k:List L} (hk:k∈a.d.keys) (h:a.scored i k) (g:a.scored j k):
 (a.past k).card+1≤a.cnt i j:=by
 rw[←Finset.card_insert_of_notMem (a:=k) (by simp[past])]
 apply Finset.card_le_card
 apply Finset.insert_subset (Finset.mem_filter.mpr ⟨hk,h,g⟩)
 intro w hw
 obtain ⟨m,_,e⟩:=Finset.mem_filter.mp hw
 exact Finset.mem_filter.mpr ⟨m,⟨h.1,e _ h.2⟩,g.1,e _ g.2⟩
theorem past_single (x:L):a.past [x]=∅:=by
 apply Finset.eq_empty_of_forall_notMem
 intro k h
 obtain ⟨m,e,_⟩:=Finset.mem_filter.mp h
 have:=List.length_pos_iff.mpr (a.d.pos k m)
 change k.length<1 at e
 omega
theorem value_le (y:K):a.credit y≤5*a.value60 y:=by
 rw[points,value60,pack60,←Finset.sum_filter,Finset.mul_sum]
 exact Finset.sum_le_sum fun _ _=>scale_lb _
theorem zero_value {y:K} (h:a.cnt y y≤0):a.value60 y=0:=by
 have g:a.pack60 y=∅:=by
  apply Finset.eq_empty_of_forall_notMem
  intro k hk
  obtain ⟨m,s⟩:=Finset.mem_filter.mp hk
  have:=a.past_cnt m s s
  omega
 simp only[value60,g,Finset.sum_empty]
def sizeT60 (t:ℕ):=∑j∈a.d.keys,Fintype.card (TriangleT (a.mass60 j) t)
theorem sizeT_one (t:ℕ) {j:List L} (hj:j∈a.d.keys):
 2500000*(6*Fintype.card (TriangleT (a.mass60 j) t))≤3*(t+1)*100050*(a.d.wt j)^2:=by
 have h1:6*Fintype.card (TriangleT (a.mass60 j) t)≤3*(t+1)*(a.mass60 j*(a.mass60 j+1)):=by
  have:=rows_sizeT_le (a.mass60 j) t
  have h0:=Nat.mul_le_mul_left 3 this
  linarith only[h0]
 calc 2500000*(6*Fintype.card (TriangleT (a.mass60 j) t))
     ≤ 2500000*(3*(t+1)*(a.mass60 j*(a.mass60 j+1))):=Nat.mul_le_mul_left _ h1
   _ = 3*(t+1)*(2500000*(a.mass60 j*(a.mass60 j+1))):=by ring
   _ ≤ 3*(t+1)*(100050*(a.d.wt j)^2):=Nat.mul_le_mul_left _ (scale_bill _ (a.d.unit j hj))
   _ = 3*(t+1)*100050*(a.d.wt j)^2:=by ring
theorem sizeT_le (t:ℕ):2500000*(6*a.sizeT60 t)≤3*(t+1)*100050*a.d.cost:=by
 unfold sizeT60 Deck.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum fun j hj=>a.sizeT_one t hj
theorem sizeT_save_reg {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500):
 2500000*(6*a.sizeT60 362279250)+
  (3*(362279250+1)*213262500000+2500000*14099*14100*14101)≤
  3*(362279250+1)*100050*a.d.cost:=by
 unfold sizeT60 Deck.cost
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.sizeT_one 362279250 (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have hm:a.mass60 k=14100:=by unfold mass60 scale;rw[hw]
 have htri:=rows_sizeT_eq 14100 362279250 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem sizeT_save_three {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000):
 2500000*(6*a.sizeT60 362279250)+
  (3*(362279250+1)*450000000000+2500000*19999*20000*20001)≤
  3*(362279250+1)*100050*a.d.cost:=by
 unfold sizeT60 Deck.cost
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.sizeT_one 362279250 (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have hm:a.mass60 k=20000:=by unfold mass60 scale;rw[hw]
 have htri:=rows_sizeT_eq 20000 362279250 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
def center60 (v:Option L) (f g:List L→ L[X]) (k:List L):Center L:=
 ⟨v,f k,g k,(a.past k).card,∑j∈a.past k,a.mass60 j,a.mass60 k⟩
theorem through {b:Box} (v:Option L) (f g:List L→ L[X]) (c:Col b→ L)
 (i:K) (z:L) (P:L[X])
 (ok:∀k∈a.d.keys,Rows (fiber c v z) ((a.center60 v f g k).atZ z)
    (a.past k).card (∑j∈a.past k,a.mass60 j) (a.mass60 k))
 (hit:∀k∈a.d.keys,a.scored i k→(X:L[X])^((a.past k).card+1)∣P-(f k+C z*g k)):
 (X:L[X])^(a.value60 i)∣(fiber c v z).eval P:=by
 apply Order.eval (h:=(a.pack60 i).card)
 apply Affine60.path a.mass60 List.length (fun k=>f k+C z*g k) P (fiber c v z) (a.pack60 i)
 ·intro k hk j hj he
  have x:=(Finset.mem_filter.mp hk).2.2
  have y:=(Finset.mem_filter.mp hj).2.2
  refine List.ext_get he ?_
  intro l h g
  exact (x ⟨l,h⟩).symm.trans (y ⟨l,g⟩)
 intro k hk
 obtain ⟨m,s⟩:=Finset.mem_filter.mp hk
 dsimp only
 rw[a.past_eq s]
 exact ⟨ok _ m,hit _ m s⟩
end Slot47
namespace Graph47.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
def J60 (D:KerD45Data) (t:K[X]):Finset I:=
 Finset.univ.filter fun i=> D.k i=1∧t.eval (BinaryIRSProfile.domain i)=0
def threeSet60 (D:KerD45Data):Finset I:=
 Finset.univ.filter fun i=> D.k i=3
def oneLive60 (D:KerD45Data) (t:K[X]):Finset I:=
 Finset.univ.filter fun i=> D.k i=1∧t.eval (BinaryIRSProfile.domain i)≠0
theorem oneLive_card60 (D:KerD45Data) (t:K[X]):(oneLive60 D t).card+Tloss47 D t=D.n1:=by
 unfold oneLive60 Tloss47 KerD45Data.n1
 have e:=Finset.card_filter_add_card_filter_not (s:=Finset.univ.filter fun i=>D.k i=1)
   (fun i=>t.eval (BinaryIRSProfile.domain i)=0)
 simp only[Finset.filter_filter] at e
 rw[add_comm] at e
 exact e
abbrev Rows60 (M:Finset L):Type:=
 (Σ v:places M,(b.d v.val).d.keys) ⊕ (Z₀ ⊕ J60 D t)
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
def marks60 (M:Finset L):b.Rows60 M→Center L:=
 Sum.elim (fun z=>(b.d z.1.val).center60 z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 11150)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem billT60 (M:Finset L):
 Affine60.billT 362279250 (b.marks60 f h u₀ u₁ M)=
   (∑v∈places M,(b.d v).sizeT60 362279250)+
   Z₀.card*Fintype.card (TriangleT 11150 362279250)+
   Tloss47 D t*Fintype.card (TriangleT 20000 362279250):=by
 rw[Affine60.billT,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.marks60 f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.d x.val).mass60 y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.marks60 f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=11150:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.marks60 f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,←add_assoc]
 have hJ:(J60 D t).card=Tloss47 D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.d x_1.val).mass60 x_2.val) 362279250))=
   ∑v∈places M,(b.d v).sizeT60 362279250:=by
  rw[←Finset.sum_coe_sort (places M) (fun v=>(b.d v).sizeT60 362279250)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.d i.val).mass60 k) 362279250))
 rw[hL]
include w
theorem save60 (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3):
 2500000*(6*(∑v∈places M,(b.d v).sizeT60 362279250))+
  (3*(362279250+1)*213262500000+2500000*14099*14100*14101)*(regular D).card+
  (3*(362279250+1)*450000000000+2500000*19999*20000*20001)*D.n3 ≤
  3*(362279250+1)*100050*b.funds M:=by
 let Creg:=3*(362279250+1)*213262500000+2500000*14099*14100*14101
 let C3:=3*(362279250+1)*450000000000+2500000*19999*20000*20001
 let R:=(regular D).image (fun i=>some (x i))
 let R3:=(threeSet60 D).image (fun i=>some (x i))
 have subR:R⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR3:R3⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have disj:Disjoint R R3:=by
  refine Finset.disjoint_left.mpr fun v hv1 hv2=>?_
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv1
  obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hv2
  have:=x_inj (Option.some.inj he)
  subst j
  have h2:=(Finset.mem_filter.mp hi).2
  have h3:=(Finset.mem_filter.mp hj).2
  omega
 have eqR:R.card=(regular D).card:=Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))
 have h3c:(threeSet60 D).card=D.n3:=by unfold threeSet60 KerD45Data.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈places M,if v∈R then Creg else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈places M,if v∈R3 then C3 else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.d v).sizeT60 362279250))+Creg*(regular D).card+C3*D.n3≤_
 rw[funds,valR,valR3,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d _).sizeT_save_reg mi mw
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by omega))).1 hk3
   exact (b.d _).sizeT_save_three mi mw
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d _).sizeT_le 362279250
theorem price60 (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3) (zn:Z₀.card=D.n0)
 (a:Range (b.funds M) D.n0 (Tloss47 D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=crate (b.funds M) D.n0 (Tloss47 D t) r.natDegree (regular D).card D.n3
 Affine60.billT B.T (b.marks60 f h u₀ u₁ M)+
  Fintype.card (TriangleW 2790 (B.W+362279250*r.natDegree+20000*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply fieldEnough a
 dsimp only[crate]
 rw[b.billT60,zn]
 have sv:=b.save60 w cl kcap
 have htn:=rows_sizeT_eq 11150 362279250 (by decide)
 have htj:=rows_sizeT_eq 20000 362279250 (by decide)
 have hn:6*(D.n0*Fintype.card (TriangleT 11150 362279250))+D.n0*((11150-1)*11150*(11150+1))=D.n0*(3*11150*(11150+1)*(362279250+1)):=by
  calc 6*(D.n0*Fintype.card (TriangleT 11150 362279250))+D.n0*((11150-1)*11150*(11150+1))
      = D.n0*(6*Fintype.card (TriangleT 11150 362279250)+(11150-1)*11150*(11150+1)):=by ring
    _ = _:=by rw[htn]
 have hj:6*(Tloss47 D t*Fintype.card (TriangleT 20000 362279250))+Tloss47 D t*((20000-1)*20000*(20000+1))=Tloss47 D t*(3*20000*(20000+1)*(362279250+1)):=by
  calc 6*(Tloss47 D t*Fintype.card (TriangleT 20000 362279250))+Tloss47 D t*((20000-1)*20000*(20000+1))
      = Tloss47 D t*(6*Fintype.card (TriangleT 20000 362279250)+(20000-1)*20000*(20000+1)):=by ring
    _ = _:=by rw[htj]
 linarith only[sv,hn,hj]
theorem insured60
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.marks60 f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 14100:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[marks60,Sum.elim_inl,Slot47.center60,Slot47.mass60,Slot47.past_single,
   Finset.card_empty,Finset.sum_empty,E,(m i hi).1,(m i hi).2]
 rfl
theorem insured3_60
 (m:∀i∈threeSet60 D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈threeSet60 D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.marks60 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[marks60,Sum.elim_inl,Slot47.center60,Slot47.mass60,Slot47.past_single,
   Finset.card_empty,Finset.sum_empty,E,(m i hi).1,(m i hi).2]
 rfl
theorem insured1_60
 (m:∀i∈oneLive60 D t,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈oneLive60 D t):
 ∃k,4050≤k∧∃j,b.marks60 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.d (some (x i))).mass60 [y D i],by unfold Slot47.mass60 scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[marks60,Sum.elim_inl,Slot47.center60,Slot47.past_single,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem insured0_60 (i:I) (hi:i∈Z₀):
 ∃j,b.marks60 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 11150:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem insuredJ_60 (i:I) (hi:i∈J60 D t):
 ∃j,b.marks60 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def bonus60 (T:Finset I) (n:ℕ) (v:L):ℕ:=if v∈T.image x then n else 0
def tally60 (T:Finset I) (i:K):Option L→ℕ
 | none=>(b.d none).value60 i
 | some v=>(b.d (some v)).value60 i+bonus60 T 11150 v+bonus60 (J60 D t) 20000 v
def active60 (M:Finset L):= (M.filter (fun v=>(b.d (some v)).d.keys.Nonempty))∪Finset.univ.image x
theorem live60 (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.tally60 T i (some v)):
 v∈b.active60 M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.d (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[tally60,Slot47.value60,Slot47.pack60,d,bonus60,no] at h
theorem active_size60 (M:Finset L)
 (h:Range (b.funds M) D.n0 (Tloss47 D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 (b.active60 M).card≤200000000:=by
 let A:=M.filter fun v=>(b.d (some v)).d.keys.Nonempty
 have sm:100000000*A.card≤b.funds M:=by
  unfold funds
  rw[split_inf]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (show A⊆M from Finset.filter_subset _ _))
  rw[mul_comm,←smul_eq_mul,←Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨e,he⟩:=(Finset.mem_filter.mp hv).2
  have l:=((b.d (some v)).d.unit e he).1
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j=>((b.d (some v)).d.wt j)^2)
    (fun _ _=>Nat.zero_le _) he)
  exact Nat.pow_le_pow_left l 2
 have e:=funds_ceiling68 h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ x_inj,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card≤_
 omega
theorem overlay60 {T:Finset I} (cost:ℕ) (grid:Finset.univ.image x⊆M):
 (∑v∈M,bonus60 T cost v)=cost*T.card:=by
 have sub:T.image x⊆M:=(Finset.image_mono x (Finset.subset_univ T)).trans grid
 unfold bonus60
 rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub,Finset.sum_const,
  Finset.card_image_of_injective _ x_inj,smul_eq_mul,mul_comm]
include w in
theorem credit60 (T:Finset I) (i:K):
 b.reward M i+5*(11150*T.card+20000*Tloss47 D t)≤
  5*(b.tally60 T i none+∑v∈M,b.tally60 T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.d v).value_le i)
 rw[←Finset.mul_sum,split_inf M (fun v=>(b.d v).value60 i)] at z
 change b.reward M i≤_ at z
 simp only[tally60,Finset.sum_add_distrib,overlay60 _ w.grid]
 change _≤5*((b.d none).value60 i+
   ((∑v∈M,(b.d (some v)).value60 i)+11150*T.card+20000*Tloss47 D t))
 omega
def localP60 (A:L[X]):Option L→ L[X]
 | none=>reflect 1048575 A
 | some v=>taylor v A
theorem mark_dvd60 {B:Box} {c:Col B→ L} {u₀ u₁:I→ K} {z:L} {A:L[X]} {i:I} {m:ℕ}
 (hit:A.eval (x i)=ι (u₀ i)+z*ι (u₁ i))
 (a:Rows (fiber c (some (x i)) z) ((Mark (x i) (ι (u₀ i)) (ι (u₁ i)) m).atZ z) 0 0 m):
 (X:L[X])^m∣(fiber c (some (x i)) z).eval (taylor (x i) A):=by
 have n:Order (fiber c (some (x i)) z) (taylor (x i) A) 0 0:=fun j=>by simp
 rw[←Nat.zero_add m]
 apply (n.step a ?_).eval
 rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,taylor_eval,zero_add,hit]
 simp[Center.atZ,Mark]
end
section
def triple60 {F:Type} [Field F] (z:K→F) (P:K→ F[X]) (a b c:K):F[X]:=
 C (z b-z a)*P c-C (z c-z a)*P b+C (z c-z b)*P a
theorem triple_local60 (z:K→ K) (P:K→ K[X]) (a b c:K) (v:Option L):
 localP60 ((triple60 z P a b c).map ι) v=
 triple60 (fun i=>ι (z i)) (fun i=>localP60 ((P i).map ι) v) a b c:=by
 cases v<;>simp only[triple60,localP60,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
  map_C,map_sub,map_add,taylor_mul,taylor_C,reflect_add,reflect_sub]
 simp only[←map_sub C,reflect_C_mul]
theorem triple_fit60 (z:K→ L) (P:K→ L[X]) (Q:K→Prop) (n:ℕ) (inj:Function.Injective z)
 (ok:∀a b c,Q a→Q b→Q c→a≠b→(X:L[X])^n∣triple60 z P a b c):
 ∃f h:L[X],∀y,Q y→(X:L[X])^n∣P y-(f+C (z y)*h):=by
 by_cases e:∃a b,Q a∧Q b∧a≠b
 ·obtain ⟨a,b,ha,hb,ne⟩:=e
  let d:=z b-z a
  have dn:d≠0:=sub_ne_zero.mpr (fun h=>ne (inj h.symm))
  let h:=C d⁻¹*(P b-P a)
  refine ⟨P a-C (z a)*h,h,?_⟩
  intro c hc
  have eq:C d*(P c-(P a-C (z a)*h+C (z c)*h))=triple60 z P a b c:=by
   have he:C d*h=P b-P a:=by unfold h;rw[←mul_assoc,←map_mul,mul_inv_cancel₀ dn,map_one,one_mul]
   unfold triple60
   rw[map_sub,map_sub,map_sub]
   unfold d at he
   rw[map_sub] at he
   linear_combination (C (z a)-C (z c))*he
  have d0:=dvd_mul_of_dvd_right (ok a b c ha hb hc ne) (C d⁻¹)
  rw[←eq,←mul_assoc,←map_mul,inv_mul_cancel₀ dn,map_one,one_mul] at d0
  exact d0
 by_cases m:∃a,Q a
 ·obtain ⟨a,ha⟩:=m
  refine ⟨P a,0,?_⟩
  intro c hc
  have eq:c=a:=by by_contra ne;exact e ⟨c,a,hc,ha,ne⟩
  simp[eq]
 exact ⟨0,0,fun y hy=>False.elim (m ⟨y,hy⟩)⟩
theorem top60 (P:K[X]) (n:ℕ) (a:P≠0→P.natDegree+n≤1048575):
 (X:L[X])^n∣localP60 (P.map ι) none:=by
 by_cases e:P=0
 ·simp[localP60,e]
 have ht:=a e
 rw[localP60,X_pow_dvd_iff]
 intro j hj
 rw[coeff_reflect,revAt_le (by omega)]
 apply coeff_eq_zero_of_natDegree_lt
 rw[natDegree_map]
 omega
theorem finite60 (P:K[X]) (n:ℕ) (v:L) (a:P≠0→n≤ord v P):
 (X:L[X])^n∣localP60 (P.map ι) (some v):=by
 by_cases e:P=0
 ·simp[localP60,e]
 exact (taylor_power_dvd _ _ _).mpr ((pow_dvd_pow _ (a e)).trans (pow_rootMultiplicity_dvd _ _))
end
section
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
abbrev box60 (M:Finset L):=crate (b.funds M) D.n0 (Tloss47 D t) r.natDegree (regular D).card D.n3
def Across60 (M:Finset L) (i:K) (z:L) (A:L[X]):Prop:=
 ∀v∈places M,∀k∈(b.d v).d.keys,(b.d v).scored i k→
 (X:L[X])^(((b.d v).past k).card+1)∣localP60 A v-(f v k+C z*h v k)
structure Proof60 (M:Finset L) (i:K) (z:L) (A:L[X]) (T:Finset I):Prop where
 matchKey:b.Across60 f h M i z A
 sub:T⊆Z₀
 avoid:∀j∈T,D.k j=0∧(b.d (some (x j))).value60 i=0
 both:∀j∈T∪J60 D t,A.eval (x j)=ι (u₀ j)+z*ι (u₁ j)
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B→ L}
theorem overlay_dvd60
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 (check:Meets (b.marks60 f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.tally60 T i v)∣(fiber c v z).eval (localP60 A v):=by
 have step:(X:L[X])^((b.d v).value60 i)∣(fiber c v z).eval (localP60 A v):=by
  refine (b.d v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[tally60,bonus60,bonus60]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=x_inj he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.avoid _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[(p.avoid _ hm).2,Nat.zero_add,Nat.add_zero]
   exact mark_dvd60 (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.d (some (x m))).value60 i=0:=by
    rw[dry]
    exact Slot47.blank.zero_value (by rw[Slot47.self,ite_eq_right (show ¬Slot47.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact mark_dvd60 (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem sweep60 (N:Motion L (b.box60 M)) (m:N.m=2790)
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 {c:Col (b.box60 M)→ L}
 (check:Meets (b.marks60 f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree≤1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.active60 M,IsCoprime (X-C x) G)
 (many:5*(b.box60 M).W<b.reward M i+5*(11150*T.card+20000*Tloss47 D t+2790*G.natDegree)):
 sectionValue c z A=0:=by
 refine vanish N c ok z A G pd cut cu cv gap M (b.tally60 T i)
  (fun x hx e=>ex x (b.live60 T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.overlay_dvd60 f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.overlay_dvd60 f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.credit60 w T i
 rw[m]
 omega
end
section
def Room60 (M:Finset L):Prop:=
 Range (b.funds M) D.n0 (Tloss47 D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem rebate60 (a:Graph47 D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:AccountB68 D r t u ix) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l≤D.n0) (kg:k≤r.natDegree) (deg:r.natDegree≤k+(S i).natDegree)
 (ok:1477060≤good D P S t i Z₀+l+Tloss47 D t)
 (no:¬shade49 D r t u ix (2001+l+Tloss47 D t) k 510):
 b.Room60 M∧5*(b.box60 M).W<b.reward M i+5*(11150*l+20000*Tloss47 D t+2790*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.left49 w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874≤D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 have large:2074000≤(regular D).card+D.n3:=by
  have a0:D.n0+D.n1≤19000:=by exact_mod_cast pay.base.2.2.1
  have sz:=sumsR D
  omega
 refine directBound60 (a:=(S i).natDegree) ps wf (sumsR D) pay.bounds.1 pay.bounds.2 large
  (Tloss47_t D a.tn) (Tloss47_n D t) b.lc (natDegree_le_of_dvd a.gt a.tn) (by unfold earnedBack71;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[heightH,cover] at er
 unfold N47.H at er
 clear * - er ok
 omega
end
section
open B6407IntFarkas (CapWitness)
open B6407NativeLabelAssembly P64LineOrder P64Caps.Weighted BCHKSSubstitutionVanish
open B6407HybridP64 (linePow)
def cap60 (q:ℕ):CapWitness:=
 ⟨true,1151,9173334317,150,114,428371,11817698353,(if q=1 then 20988935518 else 36070111444),0,0⟩
theorem deficit60 {W:ℕ} {T z0 z1:Finset I} (v:I→ℕ)
 (disj:Disjoint z0 z1)
 (h:W+2950*z0.card+10050*z1.card≤14100*1477060+301256000)
 (k0:∀i∈z0,11150≤v i) (k1:∀i∈z1,4050≤v i) (k2:∀i:I,i∉z0→i∉z1→14100≤v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(7050:ℤ)*((T.card:ℤ)-1477060)≤301256000:=by
 have lb (i:I):14100≤v i+(if i∈z0 then 2950 else 0)+(if i∈z1 then 10050 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp disj h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 2950 else 0)≤2950*z0.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 2950 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 10050 else 0)≤10050*z1.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 10050 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[←Nat.cast_sum]
 omega
theorem pay60 {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
 {E:Finset K} {P:K→ K[X]} {Az:K→Finset I}
 (ok:b.Room60 M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (oneLive60 D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree≤20000)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree≤q*362279250)
 (wt:weightedSupportDegree Q wY≤(b.box60 M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,11150≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈oneLive60 D t,4050≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0→i∉oneLive60 D t→14100≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (4282000000000000000*q):=by
 have sz:weightedSupportDegree Q wY≤21500000000:=wt.trans (ceiling ok)
 have debt:=ok.defic
 have h1c:=oneLive_card60 D t
 have hd:weightedSupportDegree Q wY+2950*z0.card+10050*(oneLive60 D t).card≤14100*1477060+301256000:=by
  rw[z0c]
  change weightedSupportDegree Q wY≤level _ _ _ _ _ _ at wt
  clear * - wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (4281999999900000000*q):=
  SliceTicket.lineOrder Q 7050 20000 (q*362279250) 21500000000 301256000
   (cap60 q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>deficit60 (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>4281999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end Graph47.Ledger
end
end
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end UnitLine60
