import ProximityPrize.SubmissionBinaryLower.PairQuote69
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertEarth51
set_option Elab.async false
set_option linter.all false
section UnitFlexDisc60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:kA}
open Ew Ew.TK Ew.Ns
open Gy.Push
namespace DF
noncomputable def ais (e:ℕ):ℝ:=(if e=13 then 19 else if e=14 then 387/20 else 27)/3
noncomputable def uig (D:kA) (i:I) (q e:ℕ):ℝ:=
 if utl D i∧q≤2 then 22-ais e else 0
variable {s:pX D} (f:DF s)
include f
theorem l2m (ct:adH D) (i:I) (hi:2≤ D.k i) (cap:D.k i≤3) (d e:ℕ) (he:13≤e) (high:e≤15)
  (div:∀j,(X-C (BinaryIRSProfile.domain i))^d∣D.gj j):
  (if 0< d then aq5 e else 0)+(if utl D i then ax5 e d (3≤D.k i) (cpK D i d) else 0) ≤
   aq5 e*(if i∈ac7 D then (1:ℝ) else 0)+
   ais e*(((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i):ℝ)-
    11*(if 3≤ D.k i then 1 else 0))+
    (if e=14 then 182/5 else if e=13 then 30 else 37)*(if 3≤ D.k i then 1 else 0)+
   uig D i ((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i)) e:=by
  let x:=BinaryIRSProfile.domain i
  let l:=X-C x
  let q:=(f.E*f.C0^2).rootMultiplicity x
  have nn:=u80 high
  have un:0≤ais e:=by unfold ais;split_ifs<;>norm_num
  have exn:0≤uig D i q e:=by unfold uig ais; split_ifs<;>norm_num
  have ht:(if 0< d then aq5 e else 0)≤aq5 e*(if i∈ac7 D then (1:ℝ) else 0):=by
   split_ifs with v n
   ·norm_num
   ·exact False.elim (n (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,
     dvd_iff_isRoot.mp ((dvd_pow_self _ v.ne').trans (div 2))⟩))
   all_goals norm_num<;>assumption
  dsimp only[q,x] at exn
  rw[add_assoc (aq5 e*_),add_assoc (aq5 e*_)]
  refine add_le_add ht ?_
  by_cases h3:3≤ D.k i
  ·have hq:11≤ q:=f.aRk i 11
    ((pow_dvd_pow_of_dvd (atn i (uhr.aAh D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ i,h3⟩)) _).trans (uhr.bsk f))
   have ed:d≤1:=by
    rw[←dsW ct i (by omega)]
    exact (le_rootMultiplicity_iff D.GV).mpr (div 2)
   have hq':(11:ℝ)≤ q:=by exact_mod_cast hq
   dsimp only[q,x] at hq'
   rw[if_pos h3]
   refine le_trans ?_ (le_add_of_nonneg_right exn)
   rcases show d=0∨d=1 by omega with rfl|rfl<;>norm_num[ax5,ais]<;>split_ifs<;>linarith only[hq']
  rw[if_neg h3]
  by_cases m:utl D i
  case neg=>
   rw[if_neg m]
   refine le_trans ?_ (le_add_of_nonneg_right exn)
   norm_num<;>positivity
  rw[if_pos m]
  by_cases hd:d=0
  ·have hq:1≤ q:=by
    refine f.aRk i 1 ?_
    rw[pow_one]
    by_cases os:i∈off s
    ·exact dvd_mul_of_dvd_left ((atn _ _ os).trans (DF.acG.acd.afC.u1a.bPO f)) _
    have inc:i∈b9Z s:=Finset.mem_filter.mpr
     ⟨Finset.mem_filter.mpr ⟨by
     by_contra nf
     exact os (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,nf⟩),hi⟩,by omega,m⟩
    exact (atn _ _ inc).trans f.cpI
   have hq':(1:ℝ)≤ q:=by exact_mod_cast hq
   dsimp only[q,x] at hq'
   rw[hd]
   by_cases one:q≤2
   ·dsimp only[q,x] at one
    norm_num[ax5,uig,ais,m,one]<;>split_ifs<;>linarith only[hq']
   have h2:(3:ℝ)≤q:=by exact_mod_cast (by omega:3≤q)
   dsimp only[q,x] at h2
   refine le_trans ?_ (le_add_of_nonneg_right exn)
   norm_num[ax5,ais];split_ifs<;>linarith only[h2]
  refine le_trans ?_ (le_add_of_nonneg_right exn)
  have hh:3≤ q:=f.eiO i hi m ((dvd_pow_self _ hd).trans (div 2))
  have ht:3*d≤ q:=f.dDl i hi m d div
  have hq':(3:ℝ)≤ q:=by exact_mod_cast hh
  have ht':3*(d:ℝ)≤ q:=by exact_mod_cast ht
  dsimp only[q,x] at hq' ht'
  by_cases d1:d=1
  ·norm_num[ax5,ais,d1,h3]<;>split_ifs<;>linarith only[hq']
  by_cases deep:cpK D i d
  ·have s0:(3:ℝ)*d≤q:=by exact_mod_cast f.lut i hi d deep div
   dsimp only[q,x] at s0
   norm_num[ax5,ais,hd,d1,deep]
   split_ifs<;>linarith only[s0]
  norm_num[ax5,ais,hd,d1,deep]
  have d2:(2:ℝ)≤d:=by exact_mod_cast (by omega:2≤d)
  split_ifs<;>linarith only[hq',ht',d2]
end DF
end
section
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace ah3
variable {ix b:ℕ} {a A:BiPoly L} (t:ah3 D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open DF (ais uig)
def uk6 (x:Option L):ℝ:=
 let z:ℝ:=UT t.tier.e
 let n:ℝ:=Fintype.card (↥t.KT)
 let p:=anH t.P t.Q (target D) (arA D T)
 let η:=ue3 t.tier.e
 6*(z/n)*(∑i,(agb W₀ H₀ 4 h₀ t.P t.Q x i:ℝ))+
 6*(z/n)*η*(∑i,(p x i:ℝ))+29*(token D x:ℝ)-3*(η+3)^2*(token D x:ℝ)+
 uhc t.tier.e*(ald W₀ t.tier.G a x:ℝ)-
 (aSx W₀ H₀ t.tier.J t.tier.e h₀ A x:ℝ)-
 3*(z/n)^2*(∑i,∑j,aWY W₀ t.tier.G H₀ a h₀ t.P t.Q p (token D) x i j)
theorem cab (j:I) (kj:2≤ D.k j):
  let x:=some (DJ j)
  t.uk6 x=
  umF (Push.RG W₀ H₀ h₀ x) (Push.RG W₀ t.tier.J A x) t.tier.e
   (up W₀ t.P t.Q x) (dn t.Q x) (agb W₀ H₀ 4 h₀ t.P t.Q x)
   (anH t.P t.Q (target D) (arA D T) x) (ald W₀ t.tier.G a x):=by
  simp only[uk6,umF,aWY,aSx,token,a8Y,a6p,if_pos kj,Nat.cast_one,mul_one]
/-- When the cR4 factor occurs at least three times the aY1
coefficient of the other form vanishes on the alk.  Primitivity then
excludes bEW order five at any finite DJ of this alk. -/
private theorem hWD {f:BiPoly L} (x:L) (fd:f.natDegree≤5)
 (fp:f.map (evalRingHom 0)≠0) (fz:(f.coeff 5).eval 0=0):
 ¬Oi (f.comp (C (C x)+X)) 5:=by
 intro ht
 let F:=f.map (evalRingHom 0)
 have fl:F.natDegree<5:=by
  have le:F.natDegree≤5:=natDegree_map_le.trans fd
  apply lt_of_le_of_ne le
  intro a
  have c:=leadingCoeff_ne_zero.mpr fp
  rw[leadingCoeff,show (f.map (evalRingHom 0)).natDegree=5 from a,coeff_map,coe_evalRingHom] at c
  exact c fz
 have z:F.comp (C x+X)=0:=by
  ext j
  rw[coeff_zero]
  by_cases sm:j<5
  ·have h:=ht 0 j (by omega)
   rw[coeff_zero_eq_eval_zero,←coe_evalRingHom,←coeff_map,Polynomial.map_comp,Polynomial.map_add,
     map_C,map_X,coe_evalRingHom,eval_C] at h
   exact h
  apply coeff_eq_zero_of_natDegree_lt
  have deg:(C x+X).natDegree≤1:=(natDegree_add_le _ _).trans (by simp)
  rw[natDegree_comp]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ deg) (by rw[mul_one];omega)
 apply fp
 have h:=congrArg (fun p:L[X]=>p.comp (X-C x)) z
 simpa only [comp_assoc,add_comp,C_comp,X_comp,add_sub_cancel,add_sub_cancel_left,comp_X,zero_comp,
   show C x+(X-C x)=X by ring] using h
include NL in
private theorem m3C (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  (j:I) (hj:2≤ D.k j):
  ∃d:ℕ,(∀k,(X-C (BinaryIRSProfile.domain j))^d∣D.gj k) ∧
   (j∈ac7 D→0<d) ∧
   t.uk6 (some (DJ j))≤(if 0<d then aq5 t.tier.e-(if utl D j then 0 else bY1 t.tier.e) else 0)+
    (if utl D j then ax5 t.tier.e d (3≤D.k j) (cpK D j d) else 0):=by
  letI:Nonempty (↥t.KT):=Finset.card_pos.mp (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
  let x:=some (DJ j)
  have b:=t.dsb NL clear j hj
  obtain ⟨d,u,fac,pr⟩:=aSB b.hn
  have p:=t.fxI NL clear j hj fac
  obtain ⟨rk,y,ye,sl,recov⟩:=t.frame.cpp (DJ j) (f:=D.f0.map μ) NL t.eq
  obtain ⟨b0,h0⟩:=fxW (D:=D) (ix:=ix) j hj
  have fp:0<d→((D.f0.map μ).map (Xd (DJ j))).map (evalRingHom 0)≠0:=by
   intro hd
   have hp:(h₀).map (Xd (DJ j))=C (X^d)*u:=fac
   have flat (p:BiPoly L):residue (tU (DJ j) 0 p)=(p.map (Xd (DJ j))).map (evalRingHom 0):=by
    rw[tU,bGf,C_0,C_0,zero_add,comp_X]
   have pr':=t.ct.prim (DJ j)
   rw[flat,flat,hp,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,
     zero_pow hd.ne',C_0,zero_mul] at pr'
   exact pr'.resolve_right (not_not.mpr rfl)
  have exactOrd:¬3≤D.k j→¬Oi (TK.sf D j) 5∨¬Oi (TK.sh D j) 5:=by
   intro no
   exact (t.ct.two j (by omega)).2.2.2.2
  unfold TK.sf TK.sh at exactOrd
  rw[tU,tU,bGf] at exactOrd
  have third:d=3→¬Oi (((D.f0.map μ).map (Xd (DJ j))).comp (C (C (ι (D.y j)))+X)) 5:=by
   intro eq
   refine hWD (f:=(D.f0.map μ).map (Xd (DJ j))) _ (natDegree_map_le.trans t.ct.fc) (fp (by omega)) ?_
   have h:(X-C (BinaryIRSProfile.domain j))^2∣D.gj 2:=
    (pow_dvd_pow _ (by omega:2≤d)).trans (b95 j fac 2)
   have dh:(X-C (BinaryIRSProfile.domain j))^2∣(D.gj 2).derivative:=by
    obtain ⟨A,eq⟩:=h
    rw[eq,derivative_mul,RA,zero_mul,zero_add]
    exact dvd_mul_right _ _
   have h5:D.f0.coeff 5=(D.gj 2).derivative:=(D.uqE 2).trans (ulj D 2).symm
   rw[coeff_map,coeff_map,h5,←coeff_zero_eq_eval_zero]
   exact X_pow_dvd_iff.mp ((uxO j 2 _).mpr dh) _ (by decide)
  have q:=b.fxM NL t.tier.high fac pr p (u5q j) b0 h0 (natDegree_map_le.trans t.ct.fc) fp rk y ye (3≤D.k j) exactOrd third sl recov
  simp only[dsY] at q
  simp only[dsF,uxO] at q
  rw[t.cab j hj]
  refine ⟨d,b95 j fac,?_,q⟩
  intro tag
  by_contra! jR
  have dz:d=0:=by omega
  rw[dz,pow_zero,map_one,one_mul] at fac
  rw[←fac] at pr
  have az:X∣aQS j (D.gj 2):=by
   rw[←pow_one (X:L[X]),uxO,pow_one]
   exact dvd_iff_isRoot.mpr (Finset.mem_filter.mp tag).2.2
  rw[X_dvd_iff,coeff_zero_eq_eval_zero] at az b0 h0
  rw[u5q] at h0
  simp [az,b0] at h0
  apply pr
  rw[u5q]
  simp[az,b0,h0]
include NL in
private theorem ejZ (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  (j:I) (hj:2≤ D.k j):
  ∃d:ℕ,(∀k,(X-C (BinaryIRSProfile.domain j))^d∣D.gj k) ∧
   t.uk6 (some (DJ j))≤(if 0<d then aq5 t.tier.e else 0)+
    (if utl D j then ax5 t.tier.e d (3≤D.k j) (cpK D j d) else 0):=by
  obtain ⟨d,div,_,kO⟩:=t.m3C NL clear j hj
  refine ⟨d,div,kO.trans ?_⟩
  gcongr
  split_ifs <;> linarith only[nQ1 t.tier.e]
include NL in
theorem fvh (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  {s:pX D} (f:DF s) (j:I) (hj:2≤ D.k j):
  t.uk6 (some (DJ j))≤
   aq5 t.tier.e*(if j∈ac7 D then (1:ℝ) else 0)+
   ais t.tier.e*(((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):ℝ)-
    11*(if 3≤ D.k j then 1 else 0))+
    (if t.tier.e=14 then 182/5 else 37)*(if 3≤ D.k j then 1 else 0)+
   uig D j ((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)) t.tier.e:=by
  obtain ⟨d,div,kO⟩:=t.ejZ NL clear j hj
  have deltaRate78:((if t.tier.e=14 then 182/5 else if t.tier.e=13 then 30 else 37):ℝ)≤
     (if t.tier.e=14 then 182/5 else 37):=by split_ifs <;> norm_num
  refine kO.trans ((f.l2m t.ct j hj (t.cap j) d t.tier.e t.tier.low t.tier.high div).trans ?_)
  exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_right deltaRate78
    (by split <;> norm_num)) _) _
end ah3
end ugi
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.dr7
open Polynomial
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
section
variable {R:Type} [CommRing R] [IsDomain R] [CharP R 2]
omit [IsDomain R] in
theorem bracket {a b u v x y δ r s:R}
  (l:x*r+a*s=δ*u) (m:y*r+b*s=δ*v) (P Q:R):
 (x*b+a*y)*(r*Q+δ*P)=δ*(a*(y*P+v*Q)+b*(x*P+u*Q)):=by
 linear_combination b*Q*l+a*Q*m-CharTwo.two_eq_zero (R:=R)*(a*b*Q*s)
theorem aAP {a b c l m n q p r U δ ξ:R} (P Q π:R)
 (hd:δ≠0) (ha:p^2*U=δ*(a*n+c*l)) (hb:q^2*U=δ*(a*m+b*l))
 (hc:r^2*U=δ*(b*n+c*m)) (pay:p^2+q*r=δ*ξ)
 (mb:π^2∣b) (mm:π^2∣m)
 (H:π^5∣a*P^4+b*P^2*Q^2+c*Q^4)
 (F:π^5∣l*P^4+m*P^2*Q^2+n*Q^4):
 π^9∣(ξ*U*Q^4)^2:=by
 let h:=a*P^4+b*P^2*Q^2+c*Q^4
 let f:=l*P^4+m*P^2*Q^2+n*Q^4
 let k:=a*m+b*l
 have eq:(ξ*U)^2=(a*n+c*l)^2+k*(b*n+c*m):=by
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  rw[←mul_pow,←mul_assoc,←pay,mul_pow,add_pow_char _ _ 2,mul_pow]
  unfold k
  linear_combination (p^2*U+δ*(a*n+c*l))*ha+r^2*U*hb+δ*(a*m+b*l)*hc
 have ae:(a*n+c*l)*Q^4=(a*f+h*l)+k*(P^2*Q^2):=by
  unfold h f k
  linear_combination -CharTwo.two_eq_zero (R:=R)*(a*l*P^4+(a*m+b*l)*P^2*Q^2)
 have be:(b*n+c*m)*Q^4=(b*f+h*m)+k*P^4:=by
  unfold h f k
  linear_combination -CharTwo.two_eq_zero (R:=R)*(b*m*P^2*Q^2+(a*m+b*l)*P^4)
 have out:(ξ*U*Q^4)^2=(a*f+h*l)^2+k*(b*f+h*m)*Q^4:=by
  rw[mul_pow,eq,add_mul,←mul_pow,ae,add_pow_char _ _ 2,
   show k*(b*n+c*m)*(Q^4)^2=k*((b*n+c*m)*Q^4)*Q^4 by ring,be]
  linear_combination CharTwo.two_eq_zero (R:=R)*(k^2*P^4*Q^4)
 rw[out]
 apply dvd_add
 ·have d:π^5∣a*f+h*l:=dvd_add (dvd_mul_of_dvd_right F _) (dvd_mul_of_dvd_left H _)
  have y:=pow_dvd_pow_of_dvd d 2
  rw[←pow_mul] at y
  exact dvd_trans (pow_dvd_pow _ (by decide:9≤5*2)) y
 have u:π^2∣k:=dvd_add (dvd_mul_of_dvd_right mm _) (dvd_mul_of_dvd_left mb _)
 have v:π^7∣b*f+h*m:=by
  apply dvd_add
  ·rw[show (7:ℕ)=2+5 by decide,pow_add];exact mul_dvd_mul mb F
  rw[show (7:ℕ)=5+2 by decide,pow_add];exact mul_dvd_mul H mm
 rw[show (9:ℕ)=2+7 by decide,pow_add]
 exact dvd_mul_of_dvd_left (mul_dvd_mul u v) _
end
end ProximityPrize.SubmissionBinaryLower.dr7
end UnitFlexDisc60

section UnitFlexSingle60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace ah3
variable {ix b:ℕ} {a A:BiPoly L} (t:ah3 D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open ujA
set_option maxHeartbeats 3000000
private theorem u1D {F:Type*} [Field F] (f:BiPoly F) (x y:F) (j:ℕ):
  ((taylor (C y) f).coeff j).comp (C x+X)=(tU x y f).coeff j:=by
 let j₀:=compRingHom (C x+X)
 have inside:(X+C (C y):BiPoly F).map j₀=C (C y)+X:=by
  rw[Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  change X+C ((C y).comp (C x+X))=C (C y)+X
  rw[C_comp,add_comm]
 have e:(taylor (C y) f).map j₀=tU x y f:=by
  rw[taylor_apply,Polynomial.map_comp,inside]
  rfl
 have h:=congrArg (fun p:BiPoly F=> p.coeff j) e
 rw[coeff_map] at h
 exact h
private theorem u5W (D:kA) (y:K):
  (taylor (C y) D.f0).coeff 2=(D.Pj 1).comp (X^2)+(D.gj 1).derivative*C y ∧
  (taylor (C y) D.f0).coeff 4=(D.Pj 2).comp (X^2)+(D.gj 2).derivative*C y:=by
 have noShift (j:ℕ):(taylor (C y) D.f0).coeff j=(tU 0 y D.f0).coeff j:=by
  have e:=u1D D.f0 0 y j
  simpa only [map_zero,zero_add,comp_X] using e
 rw[noShift 2,noShift 4,D.uwD,Fin.sum_univ_three]
 constructor <;>
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow] <;>
  norm_num[ulj,kA.ahV,kA.Bsh,add_comp,mul_comp,C_comp]<;>ring
theorem gyD (j:I) (kj:2≤D.k j) (m:utl D j):
 X^2∣aQS j (D.gj 1).derivative∧X^2∣aQS j ((D.Pj 1).comp (X^2)):=by
 rw[uxO,uxO]
 have hd:(X-C (BinaryIRSProfile.domain j))^2∣(D.gj 1).derivative:=by
  obtain ⟨u,e⟩:=m.1
  rw[e,derivative_mul,RA,zero_mul,zero_add]
  exact dvd_mul_right _ _
 refine ⟨hd,?_⟩
 have g:=(pow_dvd_pow _ (by omega:2≤2*D.k j-2)).trans
   (u7s (D:=D) j 2 (.inr (.inl rfl)))
 rw[(u5W D (D.y j)).1] at g
 exact (dvd_add_left (dvd_mul_of_dvd_left hd _)).mp g
theorem dsX (j:I) (r:K[X]):
 (aQS j r).eval 0=ι (r.eval (BinaryIRSProfile.domain j)):=by
 change (taylor (ι (BinaryIRSProfile.domain j)) (r.map ι)).eval 0=_
 rw[taylor_eval,zero_add,eval_map_apply]
theorem hWG (j:I) {r:K[X]} (hr:r≠0):aQS j r≠0:=by
 intro e
 have h:=(uxO j (r.natDegree+1) r).mp (by rw[e]; exact dvd_zero _)
 have le:=natDegree_le_of_dvd h hr
 rw[natDegree_pow,natDegree_X_sub_C,mul_one] at le
 omega
variable {s:pX D} (f:DF s)
theorem jRB (j:I) (one:(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)≤2):
 ¬(X-C (BinaryIRSProfile.domain j))^2∣f.C0:=by
 intro h
 have v:=f.aRk j (2*2) (by rw[pow_mul];exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h 2) _)
 omega
theorem hN5 (j:I) (kj:2≤D.k j) (m:utl D j)
 (one:(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)≤2):s.aUT j≠0:=by
 let x:=BinaryIRSProfile.domain j
 let l:=X-C x
 intro z
 have hp:j∈brW s:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩
 have hi:j∈ueL s:=Finset.mem_filter.mpr ⟨hp,kj⟩
 by_cases dz:(delta s).eval x=0
 ·have rz:s.R.eval x=0:=by
   rw[show s.R.eval x=(delta s).eval x*D.y j from uvu s hp,dz,zero_mul]
  have rn:s.R.derivative.eval x≠0:=by
   have u:=dR (RingHom.id K) x s ((aol _ _ (uiH s)).mpr (by simpa using dz)) (by simpa using rz)
   simpa using u
  have t:(D.gj 2).eval x=0:=by
   have u:=congrArg (fun p:K[X]=>p.eval x) (uk2 s 2)
   rw[derivative_mul] at u
   change ((D.gj 2).derivative*s.R+D.gj 2*s.R.derivative).eval x=
    (delta s*((D.Pj 2).comp (X^2))).eval x at u
   rw[eval_add,eval_mul,rz,mul_zero,zero_add,eval_mul,eval_mul,dz,zero_mul] at u
   exact (mul_eq_zero.mp u).resolve_right rn
  have y:=f.eiO j kj m (dvd_iff_isRoot.mpr t)
  omega
 have gd:l∣loc (ueL s):=atn _ _ hi
 have gn: ¬ l∣loc (off s):=by
  intro od
  have d:l^2∣jF:=by
   rw[aWS s,pow_two]
   exact mul_dvd_mul (dvd_mul_of_dvd_right od _) gd
  obtain ⟨P,e⟩:=d
  have u:=f.md
  rw[e,derivative_mul,RA,zero_mul,zero_add] at u
  have pc:=congrArg (fun p:K[X]=>p.eval x) u
  simp[l,Ne.symm f.mn] at pc
 have si:l^8∣(f.p^2+f.q*f.r)^2:=by
  rw[add_pow_char _ _ 2,mul_pow,f.p2,f.q2,f.r2]
  exact flc _ _ _ _ _ m.1 m.2
 have tf:l^4∣f.p^2+f.q*f.r:=by
  exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:(2:ℕ)≠0)).mp
   (by rw[←pow_mul];exact si)
 rw[f.ck] at tf
 have cp1:IsCoprime l (delta s):=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
  (fun h=>dz (dvd_iff_isRoot.mp h))
 have cp2:IsCoprime l (loc (off s)):=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr gn
 rw[show delta s*loc (ueL s)^2*loc (off s)^4*f.C0=
   (delta s*loc (off s)^4)*(loc (ueL s)^2*f.C0) by ring] at tf
 have df:=((cp1.mul_right cp2.pow_right).pow_left).dvd_of_dvd_mul_left tf
 apply jRB f j one
 refine f.u8i (u:=2) x f.md ?_ (ujw j)
 rw[aWS s,mul_pow,mul_assoc];exact dvd_mul_of_dvd_right df _
theorem hVB (j:I) (P Q:L[X]):
 form (Push.RG W₀ H₀ h₀ (some (DJ j))) 4 P Q=
 aQS j (D.gj 2)*P^4+aQS j (D.gj 1)*P^2*Q^2+aQS j (D.gj 0)*Q^4:=by
 rw[u5q]
 norm_num[form,Finset.sum_range_succ,coeff_C_mul,coeff_X_pow,coeff_C]
 <;> ring
theorem hVA (j:I) (P Q:L[X]):
 let u:=fun k=>aQS j (D.gj k).derivative*P+aQS j ((D.Pj k).comp (X^2))*Q
 form ((D.f0.map μ).map (Xd (DJ j))) 5 P Q=u 2*P^4+u 1*P^2*Q^2+u 0*Q^4:=by
 intro u
 unfold u
 rw[D.uwq,Fin.sum_univ_three]
 simp only[form,Finset.sum_range_succ,coeff_map,coeff_add,coeff_C_mul_X_pow,ulj,
   aQS,RingHom.comp_apply]
 norm_num<;>ring
theorem hWc (j:I) (kj:2≤D.k j) (m:utl D j)
 (one:(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)≤2)
 (P Q:L[X]) (qe:Q.eval 0≠0) (hit:P.eval 0=ι (D.y j)*Q.eval 0)
 (H:X^5∣form (Push.RG W₀ H₀ h₀ (some (DJ j))) 4 P Q)
 (F:X^5∣form ((D.f0.map μ).map (Xd (DJ j))) 5 P Q):False:=by
 let τ:=aQS j
 let G:=fun k=>τ (D.gj k)
 let B:=fun k=>τ (D.gj k).derivative
 let M:=fun k=>τ ((D.Pj k).comp (X^2))
 let J:=fun k=>B k*P+M k*Q
 let U:=τ s.R*Q+τ (delta s)*P
 let ξ:=loc (ueL s)^2*loc (off s)^4*f.C0
 have sy (k:Fin 3):B k*τ s.R+G k*τ s.R.derivative=τ (delta s)*M k:=by
  have d:=uk2 s k
  rw[derivative_mul] at d
  simpa only [B,G,M,delta,_root_.map_add,_root_.map_mul] using congrArg τ d
 have br (i k:Fin 3) (z:K[X]) (sq:z^2=(D.gj i*D.gj k).derivative):
    (τ z)^2*U=τ (delta s)*(G i*J k+G k*J i):=by
  rw[←_root_.map_pow,sq,derivative_mul,_root_.map_add,_root_.map_mul,_root_.map_mul]
  exact dr7.bracket (sy i) (sy k) P Q
 have ck:(τ f.p)^2+τ f.q*τ f.r=τ (delta s)*τ ξ:=by
  unfold ξ
  simpa only [_root_.map_add,_root_.map_mul,_root_.map_pow,mul_assoc] using congrArg τ f.ck
 obtain ⟨hd,hm⟩:=gyD j kj m
 have mm:X^2∣J 1:=dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hm _)
 rw[hVB] at H
 rw[hVA] at F
 have nine:=dr7.aAP P Q X (hWG j (uiH s))
   (br 2 0 _ f.p2) (br 2 1 _ f.q2) (br 1 0 _ f.r2) ck
   ((uxO j _ _).mpr m.1) mm H F
 have un:U.eval 0≠0:=by
  have nn:ι (s.aUT j)≠0:=(_root_.map_ne_zero_iff ι ι.injective).mpr (hN5 f j kj m one)
  have eq:U.eval 0=ι (s.aUT j)*Q.eval 0:=by
   unfold U τ
   rw[eval_add,eval_mul,eval_mul,dsX,dsX,hit,aUT,delta,eval_comp,eval_pow,eval_X,
    _root_.map_add,_root_.map_mul]
   ring
  rw[eq];exact mul_ne_zero nn qe
 have cp:IsCoprime X (U*Q^4):=by
  apply irreducible_X.coprime_iff_not_dvd.mpr
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_mul,eval_pow]
  exact mul_ne_zero un (pow_ne_zero _ qe)
 rw[mul_assoc,mul_pow] at nine
 have raw:(X-C (BinaryIRSProfile.domain j))^9∣ξ^2:=by
  rw[←uxO,_root_.map_pow]
  exact cp.pow.dvd_of_dvd_mul_right nine
 have tail:(X-C (BinaryIRSProfile.domain j))^1∣f.C0^2:=by
  refine f.u8i (u:=8) _ f.md ?_ (ujw j)
  apply dvd_trans raw
  rw[aWS s]
  exact ⟨loc (low D)^8*loc (ueL s)^4,by unfold ξ;ring⟩
 rw[pow_one] at tail
 have oo:j∈off s:=by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,kj,?_⟩
  intro on
  exact hN5 f j kj m one (Finset.mem_filter.mp on).2
 have ee:=(atn _ _ oo).trans (DF.acG.acd.afC.u1a.bPO f)
 have v:=f.aRk j 3 (by rw[show (3:ℕ)=1+2 from rfl,pow_add,pow_one];exact mul_dvd_mul ee (pow_dvd_pow_of_dvd ((prime_X_sub_C _).dvd_of_dvd_pow tail) 2))
 omega
theorem gyJ (j:I) (one:(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)≤3):
 ¬(X-C (BinaryIRSProfile.domain j))^2∣f.C0:=by
 intro h
 have v:=f.aRk j (2*2) (by rw[pow_mul];exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h 2) _)
 omega
theorem jdy (j:I) (pr:(Push.RG W₀ H₀ h₀ (some (DJ j))).map (evalRingHom 0)≠0) (kj:2≤D.k j) (m:utl D j)
 (one:(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)≤3):s.aUT j≠0:=by
 let x:=BinaryIRSProfile.domain j
 let l:=X-C x
 intro z
 have hp:j∈brW s:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩
 have hi:j∈ueL s:=Finset.mem_filter.mpr ⟨hp,kj⟩
 by_cases dz:(delta s).eval x=0
 ·have rz:s.R.eval x=0:=by
   rw[show s.R.eval x=(delta s).eval x*D.y j from uvu s hp,dz,zero_mul]
  have rn:s.R.derivative.eval x≠0:=by
   have u:=dR (RingHom.id K) x s ((aol _ _ (uiH s)).mpr (by simpa using dz)) (by simpa using rz)
   simpa using u
  have t (k:Fin 3):(D.gj k).eval x=0:=by
   have u:=congrArg (fun p:K[X]=>p.eval x) (uk2 s k)
   rw[derivative_mul] at u
   change ((D.gj k).derivative*s.R+D.gj k*s.R.derivative).eval x=
    (delta s*((D.Pj k).comp (X^2))).eval x at u
   rw[eval_add,eval_mul,rz,mul_zero,zero_add,eval_mul,eval_mul,dz,zero_mul] at u
   exact (mul_eq_zero.mp u).resolve_right rn
  apply pr
  rw[u5q]
  simp only[Polynomial.map_add,Polynomial.map_mul,map_C,coe_evalRingHom,dsX,show ∀k,(D.gj k).eval (BinaryIRSProfile.domain j)=0 from t,_root_.map_zero,zero_mul,zero_add]
 have gd:l∣loc (ueL s):=atn _ _ hi
 have gn: ¬ l∣loc (off s):=by
  intro od
  have d:l^2∣jF:=by
   rw[aWS s,pow_two]
   exact mul_dvd_mul (dvd_mul_of_dvd_right od _) gd
  obtain ⟨P,e⟩:=d
  have u:=f.md
  rw[e,derivative_mul,RA,zero_mul,zero_add] at u
  have pc:=congrArg (fun p:K[X]=>p.eval x) u
  simp[l,Ne.symm f.mn] at pc
 have si:l^8∣(f.p^2+f.q*f.r)^2:=by
  rw[add_pow_char _ _ 2,mul_pow,f.p2,f.q2,f.r2]
  exact flc _ _ _ _ _ m.1 m.2
 have tf:l^4∣f.p^2+f.q*f.r:=by
  exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:(2:ℕ)≠0)).mp
   (by rw[←pow_mul];exact si)
 rw[f.ck] at tf
 have cp1:IsCoprime l (delta s):=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
  (fun h=>dz (dvd_iff_isRoot.mp h))
 have cp2:IsCoprime l (loc (off s)):=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr gn
 rw[show delta s*loc (ueL s)^2*loc (off s)^4*f.C0=
   (delta s*loc (off s)^4)*(loc (ueL s)^2*f.C0) by ring] at tf
 have df:=((cp1.mul_right cp2.pow_right).pow_left).dvd_of_dvd_mul_left tf
 apply gyJ f j one
 refine f.u8i (u:=2) x f.md ?_ (ujw j)
 rw[aWS s,mul_pow,mul_assoc];exact dvd_mul_of_dvd_right df _
theorem jdQ (j:I) (fc:f.C0.derivative=0) (pr:(Push.RG W₀ H₀ h₀ (some (DJ j))).map (evalRingHom 0)≠0) (kj:2≤D.k j) (m:utl D j)
 (one:(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)≤3)
 (P Q:L[X]) (qe:Q.eval 0≠0) (hit:P.eval 0=ι (D.y j)*Q.eval 0)
 (H:X^5∣form (Push.RG W₀ H₀ h₀ (some (DJ j))) 4 P Q)
 (F:X^5∣form ((D.f0.map μ).map (Xd (DJ j))) 5 P Q):False:=by
 let τ:=aQS j
 let G:=fun k=>τ (D.gj k)
 let B:=fun k=>τ (D.gj k).derivative
 let M:=fun k=>τ ((D.Pj k).comp (X^2))
 let J:=fun k=>B k*P+M k*Q
 let U:=τ s.R*Q+τ (delta s)*P
 let ξ:=loc (ueL s)^2*loc (off s)^4*f.C0
 have sy (k:Fin 3):B k*τ s.R+G k*τ s.R.derivative=τ (delta s)*M k:=by
  have d:=uk2 s k
  rw[derivative_mul] at d
  simpa only [B,G,M,delta,_root_.map_add,_root_.map_mul] using congrArg τ d
 have br (i k:Fin 3) (z:K[X]) (sq:z^2=(D.gj i*D.gj k).derivative):
    (τ z)^2*U=τ (delta s)*(G i*J k+G k*J i):=by
  rw[←_root_.map_pow,sq,derivative_mul,_root_.map_add,_root_.map_mul,_root_.map_mul]
  exact dr7.bracket (sy i) (sy k) P Q
 have ck:(τ f.p)^2+τ f.q*τ f.r=τ (delta s)*τ ξ:=by
  unfold ξ
  simpa only [_root_.map_add,_root_.map_mul,_root_.map_pow,mul_assoc] using congrArg τ f.ck
 obtain ⟨hd,hm⟩:=gyD j kj m
 have mm:X^2∣J 1:=dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hm _)
 rw[hVB] at H
 rw[hVA] at F
 have nine:=dr7.aAP P Q X (hWG j (uiH s))
   (br 2 0 _ f.p2) (br 2 1 _ f.q2) (br 1 0 _ f.r2) ck
   ((uxO j _ _).mpr m.1) mm H F
 have un:U.eval 0≠0:=by
  have nn:ι (s.aUT j)≠0:=(_root_.map_ne_zero_iff ι ι.injective).mpr (jdy f j pr kj m one)
  have eq:U.eval 0=ι (s.aUT j)*Q.eval 0:=by
   unfold U τ
   rw[eval_add,eval_mul,eval_mul,dsX,dsX,hit,aUT,delta,eval_comp,eval_pow,eval_X,
    _root_.map_add,_root_.map_mul]
   ring
  rw[eq];exact mul_ne_zero nn qe
 have cp:IsCoprime X (U*Q^4):=by
  apply irreducible_X.coprime_iff_not_dvd.mpr
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_mul,eval_pow]
  exact mul_ne_zero un (pow_ne_zero _ qe)
 rw[mul_assoc,mul_pow] at nine
 have raw:(X-C (BinaryIRSProfile.domain j))^9∣ξ^2:=by
  rw[←uxO,_root_.map_pow]
  exact cp.pow.dvd_of_dvd_mul_right nine
 have tail:(X-C (BinaryIRSProfile.domain j))^1∣f.C0^2:=by
  refine f.u8i (u:=8) _ f.md ?_ (ujw j)
  apply dvd_trans raw
  rw[aWS s]
  exact ⟨loc (low D)^8*loc (ueL s)^4,by unfold ξ;ring⟩
 rw[pow_one] at tail
 have ca:(X-C (BinaryIRSProfile.domain j))∣f.C0:=(prime_X_sub_C _).dvd_of_dvd_pow tail
 obtain ⟨g,hg⟩:=ca
 rw[hg,derivative_mul,derivative_X_sub_C,one_mul] at fc
 have ga:(X-C (BinaryIRSProfile.domain j))∣g:=by
  refine ⟨-g.derivative,?_⟩
  rw[mul_neg]
  exact eq_neg_of_add_eq_zero_left fc
 apply gyJ f j one
 rw[hg,pow_two]
 exact mul_dvd_mul_left _ ga
end ah3
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof

set_option maxHeartbeats 850000
set_option maxRecDepth 6000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial ubi Gj Od Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Om (FractionRing L[X])} (N:Ra (F:=L) d)
include N in
theorem aNz.ceC [Infinite L] {I:Type} [Fintype I] [Nonempty I]
  {h f B:L[X][X]} {e g:ℕ} {P Q:I→ L[X]}
  {a p:I→ℕ} {x:L} (v:aNz h B e P Q a p x g)
  (he:e≤15)
  (pr:h.map (evalRingHom 0)≠0) (no:∀U V:L[X],V.eval 0≠0→U.eval 0=x*V.eval 0→
   X^5∣form h 4 U V→X^5∣form f 5 U V→False)
  {A₄ A₂ A₀ r:L[X]}
  (src:h=C A₄*X^4+C A₂*X^2+C A₀)
  (b0:X^2∣A₂) (h0:X^4∣h.eval (C x))
  (fd:f.natDegree≤5) (rk:X^(2*g)∣r)
  (y:I→ FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i))):
  umF h B e P Q a p g≤(if e=13 then 9/2 else 5):=by
 have tr:=a4T (w:=4) v.hd v.hit (ce5 src pr x)
 by_cases gh:1<g
 ·have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
   rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
  refine cN1 (v.repair (u:=0) (c:=0+1) (fun _=>pr) tr (fun _=>rfl) ?_)
    (by omega) v.room he (by split_ifs<;>norm_num) (.inr (.inl gh))
  intro _
  simp only[b0f,pow_zero,map_one,one_mul]
  exact fUn N x P Q a v.hd.le fd v.bd v.room v.qn v.pq
   y ye slo recov (by omega) rk kh
 have bd:∀i,p i=1→a i≤4:=by
  intro i hit
  have h0:(P i).eval 0=x*(Q i).eval 0:=by
   by_contra jR
   simp only[v.hit i,if_neg jR] at hit
   contradiction
  have qe:(Q i).eval 0≠0:=by
   intro z
   rw[z,mul_zero] at h0
   exact (v.pq i).elim (fun u=>u h0) (fun u=>u z)
  by_contra! hi
  have hh:X^5∣form h 4 (P i) (Q i):=by
   rw[v.eq i] at hi
   apply dvd_trans (pow_dvd_pow _ (Nat.succ_le_of_lt hi))
   simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
  apply no _ _ qe h0 hh
  apply bzY (v.qn i) (ye i) fd
  rw[slo i]
  have yf:=(bOG (v.pq i) h0 (ye i)).1
  have paid:=bh9 (h:=h) (k:=5) qe (v.qn i) (ye i) v.hd.le hh
  have pp:=paid.mul (usU N yf).1
  exact pp
 exact lvR (v.repair (fun _=>pr) tr (fun _=>rfl) (by omega)) bd v.room he (by omega)
  (hSH N src b0 h0 pr fd v.hd.le v.pq ye slo v.hit)
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace ah3
variable {ix b:ℕ} {a A:BiPoly L} (t:ah3 D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open DF (ais uig)
set_option maxHeartbeats 1800000
include NL in
private theorem m3D (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  {s:pX D} (f:DF s) (j:I) (hj:2≤ D.k j)
  (small:utl D j∧(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)≤2):
  t.uk6 (some (DJ j))≤(if t.tier.e=13 then 9/2 else 5):=by
  obtain ⟨m,one⟩:=small
  letI:Nonempty (↥t.KT):=Finset.card_pos.mp (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
  let x:=some (DJ j)
  have b:=t.dsb NL clear j hj
  obtain ⟨d,u,fac,pr⟩:=aSB b.hn
  have dz:d=0:=by
   by_contra nz
   have hh:=f.eiO j hj m ((dvd_pow_self _ nz).trans (b95 j fac 2))
   omega
  subst d
  rw[pow_zero,map_one,one_mul] at fac
  rw[←fac] at pr
  obtain ⟨rk,y,ye,sl,recov⟩:=t.frame.cpp (DJ j) (f:=D.f0.map μ) NL t.eq
  obtain ⟨b0,h0⟩:=(dsY (D:=D) (ix:=ix) j).mpr m
  have q:=b.ceC NL t.tier.high pr (hWc (ix:=ix) f j hj m one) (u5q j)
    b0 h0 (natDegree_map_le.trans t.ct.fc) rk y ye sl recov
  rwa [t.cab j hj]

include NL in
private theorem dth (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  {s:pX D} (f:DF s) (j:I) (hj:2≤ D.k j)
  (small:utl D j∧(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)≤2):
  t.uk6 (some (DJ j))≤5:=by
  apply (t.m3D NL clear f j hj small).trans
  split<;> norm_num
include NL in
theorem fxS (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  {s:pX D} (f:DF s) (j:I) (hj:2≤ D.k j):
  t.uk6 (some (DJ j))≤
   aq5 t.tier.e*(if j∈ac7 D then (1:ℝ) else 0)+
   ais t.tier.e*(((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):ℝ)-
    11*(if 3≤ D.k j then 1 else 0))+
    (if t.tier.e=14 then 182/5 else 37)*(if 3≤ D.k j then 1 else 0):=by
  by_cases small:utl D j∧(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)≤2
  case neg =>
   have u:=t.fvh NL clear f j hj
   rw[uig,if_neg small,add_zero] at u
   exact u
  obtain ⟨m,one⟩:=small
  have nonpeak:¬3≤ D.k j:=by
   intro jR
   have hh:=f.aRk j 11
    ((pow_dvd_pow_of_dvd (atn j (uhr.aAh D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ j,jR⟩)) _).trans (uhr.bsk f))
   omega
  have q:=t.dth NL clear f j hj ⟨m,one⟩
  have mn:1≤(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):=by
   refine f.aRk j 1 ?_
   rw[pow_one]
   by_cases os:j∈off s
   ·exact dvd_mul_of_dvd_left ((atn _ _ os).trans (DF.acG.acd.afC.u1a.bPO f)) _
   have inc:j∈b9Z s:=Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨by
    by_contra nf
    exact os (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,nf⟩),hj⟩,by omega,m⟩
   exact (atn _ _ inc).trans f.cpI
  have mn':(1:ℝ)≤(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):=by exact_mod_cast mn
  rw[if_neg nonpeak]
  refine q.trans ?_
  have nn:=u80 t.tier.high
  have cn:0≤aq5 t.tier.e*(if j∈ac7 D then (1:ℝ) else 0):=mul_nonneg nn (by split<;>norm_num)
  rw[mul_zero,sub_zero,mul_zero,add_zero]
  apply le_trans _ (le_add_of_nonneg_left cn)
  unfold ais
  split_ifs<;>linarith only[mn']

include NL in
theorem nxp (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  {s:pX D} (f:DF s) (j:I) (hj:2≤ D.k j) (e:t.tier.e=14):
  let k:ℕ:=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j)
  let q:ℕ:=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)
  t.uk6 (some (DJ j))≤(156:ℝ)/25*((q:ℝ)-11*(if 3≤D.k j then 1 else 0))+
    (182:ℝ)/5*(if 3≤D.k j then 1 else 0)+(189:ℝ)/200*((k-k%2:ℕ):ℝ):=by
  intro k q
  have kc:0≤((k-k%2:ℕ):ℝ):=Nat.cast_nonneg _
  by_cases pk:3≤D.k j
  ·have first:=t.fxS NL clear f j hj
   have m:11≤q:=f.aRk j 11
    ((pow_dvd_pow_of_dvd (atn j (uhr.aAh D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ _,pk⟩)) _).trans (uhr.bsk f))
   have mr:(11:ℝ)≤q:=by exact_mod_cast m
   obtain ⟨d,div,kO⟩:=t.ejZ NL clear j hj
   have one:d≤1:=by
    rw[←dsW t.ct j (by have:=t.cap j;omega)]
    exact (le_rootMultiplicity_iff D.GV).mpr (div 2)
   rcases show d=0∨d=1 by omega with rfl|rfl <;>
    rw[if_pos pk] <;> norm_num[e,pk,ax5,aq5] at kO ⊢ <;>
    split_ifs at kO <;> linarith only[kO,mr,kc]
  rw[if_neg pk]
  norm_num only[Nat.cast_zero,mul_zero,sub_zero,add_zero]
  by_cases small:utl D j∧q≤2
  ·have kO:=t.dth NL clear f j hj small
   have mn:1≤q:=by
    refine f.aRk j 1 ?_
    rw[pow_one]
    by_cases os:j∈off s
    ·exact dvd_mul_of_dvd_left ((atn _ _ os).trans (DF.acG.acd.afC.u1a.bPO f)) _
    have inc:j∈b9Z s:=Finset.mem_filter.mpr
     ⟨Finset.mem_filter.mpr ⟨by
     by_contra nf
     exact os (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,nf⟩),hj⟩,by omega,small.1⟩
    exact (atn _ _ inc).trans f.cpI
   have mr:(1:ℝ)≤q:=by exact_mod_cast mn
   linarith only[kO,mr,kc]
  obtain ⟨d,div,kO⟩:=t.ejZ NL clear j hj
  have nn:0≤(q:ℝ):=Nat.cast_nonneg _
  by_cases marks:utl D j
  case neg=>
   norm_num[e,aq5,marks] at kO
   linarith only[kO,nn,kc]
  have three:3≤q:=by by_contra! lt;exact small ⟨marks,by omega⟩
  have qr:(3:ℝ)≤q:=by exact_mod_cast three
  by_cases dz:d=0
  ·subst d
   norm_num[e,aq5,marks,ax5] at kO
   linarith only[kO,qr,kc]
  have kd:d≤k:=(le_rootMultiplicity_iff D.GV).mpr (div 2)
  have qd:3*d≤q:=f.dDl j hj marks d div
  have qdr:3*(d:ℝ)≤q:=by exact_mod_cast qd
  rcases eq_or_lt_of_le (Nat.one_le_of_lt (Nat.pos_of_ne_zero dz)) with de|de
  ·subst d
   norm_num [e,aq5,marks,pk,ax5] at kO
   norm_num at qdr
   linarith only[kO,qr,kc]
  have kk:2*d≤3*(k-k%2):=by omega
  have kr:2*(d:ℝ)≤3*((k-k%2:ℕ):ℝ):=by exact_mod_cast kk
  have db:(2:ℝ)≤d:=by exact_mod_cast (by omega:2≤d)
  have out:t.uk6 (some (DJ j))≤(387:ℝ)/20*d:=by
   norm_num[e,aq5,marks,pk,ax5,dz,show d≠1 by omega] at kO
   split_ifs at kO <;> linarith only[kO,db]
  linarith only[out,qdr,kr]

include NL in
theorem iqG (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  {s:pX D} (f:DF s) (j:I) (hj:2≤ D.k j) (e:t.tier.e=13):
  let q:ℕ:=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)
  t.uk6 (some (DJ j))+(51:ℝ)/2000*(if j∈ac7 D then (1:ℝ) else 0)≤(113/25:ℝ)*((q:ℝ)-11*(if 3≤D.k j then 1 else 0))+
    (2403/100)*(if 3≤D.k j then 1 else 0):=by
  intro q
  obtain ⟨d,div,tg,kO⟩:=t.m3C NL clear j hj
  have dt:(if j∈ac7 D then (51/2000:ℝ) else 0)≤51/2000:=by split<;>norm_num
  have hd:0≤(d:ℝ):=Nat.cast_nonneg _
  by_cases pk:3≤D.k j
  ·have m:11≤q:=f.aRk j 11
    ((pow_dvd_pow_of_dvd (atn j (uhr.aAh D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ _,pk⟩)) _).trans (uhr.bsk f))
   have mr:(11:ℝ)≤q:=by exact_mod_cast m
   have one:d≤1:=by
    rw[←dsW t.ct j (by have:=t.cap j;omega)]
    exact (le_rootMultiplicity_iff D.GV).mpr (div 2)
   rcases show d=0∨d=1 by omega with rfl|rfl <;>
    rw[if_pos pk] <;> norm_num[e,pk,ax5,aq5] at kO ⊢ <;>
    split_ifs at kO <;> norm_num[bY1] at kO <;> linarith only[kO,mr,dt]
  rw[if_neg pk]
  norm_num only[Nat.cast_zero,mul_zero,sub_zero,add_zero]
  have nonneg:0≤(q:ℝ):=Nat.cast_nonneg _
  by_cases mt:utl D j
  case neg=>
   simp only[if_neg mt,add_zero] at kO
   by_cases tag:j∈ac7 D
   ·simp only[if_pos tag]
    norm_num[tg tag,aq5,bY1,e] at kO
    linarith only[kO,nonneg]
   simp only[if_neg tag]
   norm_num[aq5,bY1,e] at kO
   split_ifs at kO <;>linarith only[kO,nonneg]
  by_cases dz:d=0
  ·subst d
   have nt:j∉ac7 D:=fun a=>(Nat.lt_irrefl 0) (tg a)
   rw[if_neg nt]
   by_cases qs:q≤2
   ·have pay:=t.m3D NL clear f j hj ⟨mt,qs⟩
    rw[if_pos e] at pay
    have mn:1≤q:=by
     refine f.aRk j 1 ?_
     rw[pow_one]
     by_cases os:j∈off s
     ·exact dvd_mul_of_dvd_left ((atn _ _ os).trans (DF.acG.acd.afC.u1a.bPO f)) _
     have inc:j∈b9Z s:=Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨by
      by_contra nf
      exact os (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,nf⟩),hj⟩,by omega,mt⟩
     exact (atn _ _ inc).trans f.cpI
    have mr:(1:ℝ)≤q:=by exact_mod_cast mn
    linarith only[pay,mr]
   have mr:(3:ℝ)≤q:=by exact_mod_cast (by omega:3≤q)
   norm_num[e,mt,ax5] at kO
   linarith only[kO,mr]
  have lo:3*d≤q:=f.dDl j hj mt d div
  have lr:3*(d:ℝ)≤q:=by exact_mod_cast lo
  have pos:(0:ℝ)<d:=by exact_mod_cast Nat.pos_of_ne_zero dz
  by_cases one:d=1
  ·subst d
   norm_num[e,mt,pk,ax5,aq5] at kO
   have lower:(3:ℝ)≤q:=by exact_mod_cast (by omega:3≤q)
   split_ifs <;> linarith only[kO,lower,dt]
  by_cases deep:cpK D j d
  ·norm_num[e,mt,pk,ax5,aq5,dz,one,deep,Nat.pos_of_ne_zero dz] at kO
   split_ifs <;> linarith only[kO,lr,pos,dt,show (1:ℝ)≤d by exact_mod_cast Nat.pos_of_ne_zero dz]
  by_cases two:d=2
  ·subst d
   norm_num[e,mt,pk,ax5,aq5,deep] at kO
   have lower:(6:ℝ)≤q:=by exact_mod_cast (by omega:6≤q)
   split_ifs <;> linarith only[kO,lower,dt]
  norm_num[e,mt,pk,ax5,aq5,dz,one,two,deep,Nat.pos_of_ne_zero dz] at kO
  split_ifs <;> linarith only[kO,lr,pos,dt]

end ah3
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexSingle60


section UnitFlexLowSingle60
section EarlierProof
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial ubi Gj Od Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Om (FractionRing L[X])} (N:Ra (F:=L) d)
variable {I:Type} [Fintype I] {h H f B:L[X][X]} {e d₀ g w c:ℕ} {P Q:I→ L[X]}
  {a p:I→ℕ} {x:L} {z:ℝ}

/-- Two evaluations away from the aZL value would force bEW order
at least three. The linear coefficient already vanishes to order two. -/
theorem mLw {F:BiPoly L} (low:X^2∣F.coeff 1)
 (jR:¬Ew.Oi F 3) :
 ¬X^3∣F.eval 0 ∨ ¬X^3∣F.eval X:=by
 by_contra! z
 have zz:X^3∣F.coeff 0:=by simpa [coeff_zero_eq_eval_zero] using z.1
 have aux (p:BiPoly L):p.divX.eval X * X+p.coeff 0=p.eval X:=by
  simpa only[eval_add,eval_C,eval_mul,eval_X] using congrArg (fun b:BiPoly L=>b.eval X) (divX_mul_X_add p)
 have eq:F.eval X=F.divX.divX.divX.eval X * X^3+F.coeff 2*X^2+F.coeff 1*X+F.coeff 0:=by
  rw[←aux F,←aux F.divX,←aux F.divX.divX]
  norm_num only[coeff_divX]
  ring
 have box:=z.2
 rw[eq] at box
 have one:X^3∣F.coeff 1*X:=by
  rw[show (3:ℕ)=2+1 by decide,pow_add,pow_one]
  exact mul_dvd_mul low dvd_rfl
 have tj:X^3∣F.coeff 2*X^2:=by
  exact (dvd_add_right (dvd_mul_left _ _)).mp ((dvd_add_left one).mp ((dvd_add_left zz).mp box))
 rw[show (3:ℕ)=1+2 by decide,pow_add] at tj
 have tl:X^1∣F.coeff 2:=(mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp tj
 apply jR
 intro i j e
 have j2:j≤2:=by omega
 interval_cases j
 ·exact X_pow_dvd_iff.mp zz i (by omega)
 ·exact X_pow_dvd_iff.mp low i (by omega)
 ·exact X_pow_dvd_iff.mp tl i (by omega)

theorem hT0 (fd:f.natDegree≤5)
 (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
 (jR:¬Ew.Oi (f.comp (C (C x)+X)) 3)
 (fc:X^2∣(f.comp (C (C x)+X)).coeff 1):KO f 5 P Q p 2:=by
 have choose:∃T:L[X],T.eval 0=x∧¬X^3∣f.eval T:=by
  rcases mLw fc jR with l|r
  ·refine ⟨C x,eval_C,?_⟩
   simpa only[eval_comp,eval_add,eval_C,eval_X,add_zero] using l
  refine ⟨C x+X,by simp,?_⟩
  simpa only[eval_comp,eval_add,eval_C,eval_X] using r
 obtain ⟨T,te,no⟩:=choose
 right
 refine ⟨T,?_,?_,by rw[te];exact hit⟩
 ·rw[bro _ _ _ fd]
  intro h;exact no (h ▸ dvd_zero _)
 rw[bro _ _ _ fd]
 have nn:f.eval T≠0:=by intro h;exact no (h ▸ dvd_zero _)
 by_contra! h
 apply no
 simpa using (le_rootMultiplicity_iff (a:=(0:L)) nn).mp (show 3≤(f.eval T).rootMultiplicity 0 by omega)

theorem l10 [Infinite L] (r:aCt h B e P Q a p w 0 0 0)
 (sh:uwB P Q p) (fd:f.natDegree≤5)
 (pay:∀i,X^(a i)∣form f 5 (P i) (Q i)) (tr:KO f 5 P Q p 2)
 (alt:(∃i,p i=1∧a i≤3)∨(cpf P Q p ∧ (∀i,p i=1→4≤a i) ∧ ((∃i,p i=1∧a i≤5) ∨ (cx3 P Q p ∧ ∀i,p i=1→6≤a i)))):

 uqx h B e P Q a p 0≤uiI e:=by
 have cap (i:I):3*a i+0+0*p i≤ad6 a p 0 0 i:=by unfold ad6 aoi;omega
 have pm (i:I):2*p i≤ad6 a p 0 0 i:=by unfold ad6 aoi;omega
 have data:aiO h B 4 e P Q a a (ad6 a p 0 0):=by
  have abl:azl a p 0 0=a:=by funext i;simp[azl]
  simpa only [abl,pow_zero,map_one,one_mul] using r.inputs cap
 rcases alt with sm|⟨th,thick78,arx⟩
 ·have q:=data.hIm pm sh sm r.aln (ue3 e) (UT e/Fintype.card I)
    (by unfold ue3;split_ifs<;>norm_num)
  have kO:3*(ue3 e)^2*((1:ℝ)/2)+6*ue3 e*(3/2)≤uiI e:=by
   unfold ue3 uiI;split_ifs<;>norm_num
  norm_num[uqx] at q ⊢
  linarith only[q,kO]
 have pm3(i:I):3*p i≤ad6 a p 0 0 i:=by
  have h:p i=0∨p i=1:=by
   rcases tr with h|⟨_,_,_,e⟩
   ·exact .inl (h i)
   rw[e];split <;>simp
  have :=thick78 i
  unfold ad6 aoi
  omega
 rcases arx with mid|⟨deep,lng⟩
 ·have q:=data.jdt pm3 th mid r.aln (ue3 e) (UT e/Fintype.card I)
    (by unfold ue3;split_ifs<;>norm_num)
  have kO:3*(ue3 e)^2*((1:ℝ)/3)+6*ue3 e*(5/3)≤uiI e:=by
   unfold ue3 uiI;split_ifs<;>norm_num
  norm_num[uqx] at q ⊢
  linarith only[q,kO]
 have pm4(i:I):4*p i≤ad6 a p 0 0 i:=by
  have h:p i=0∨p i=1:=by
   rcases tr with h|⟨_,_,_,e⟩
   ·exact .inl (h i)
   rw[e];split <;>simp
  have :=lng i
  unfold ad6 aoi
  omega
 have q:=data.jdx pm4 deep r.aln fd pay tr (ue3 e) (UT e/Fintype.card I)
  (by unfold ue3;split_ifs<;>norm_num)
 have kO:3*(ue3 e)^2*((1:ℝ)/4)+6*ue3 e*2≤uiI e:=by
  unfold ue3 uiI;split_ifs<;>norm_num
 norm_num[uqx] at q ⊢
 linarith only[q,kO]
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
end EarlierProof

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial ubi Gj Od Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Om (FractionRing L[X])} (N:Ra (F:=L) d)
variable {I:Type} [Fintype I] {h H f B:L[X][X]} {e d₀ g w c:ℕ} {P Q:I→ L[X]}
  {a p:I→ℕ} {x:L} {z:ℝ}
include N in
theorem aNz.l11 [Nonempty I] [Infinite L] (v:aNz h B e P Q a p x g)
  (he:e≤15)
  (fac:h=C (X^d₀)*H) (pr:H.map (evalRingHom 0)≠0)
  {A₄ A₂ A₀ r:L[X]}
  (src:h=C A₄*X^4+C A₂*X^2+C A₀)
  (ex:¬Ew.Oi (f.comp (C (C x)+X)) 3∨¬Ew.Oi (h.comp (C (C x)+X)) 3)
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fe3:(f.comp (C (C x)+X)).coeff 3=((h.comp (C (C x)+X)).coeff 2).derivative)
  (fe5:(f.comp (C (C x)+X)).coeff 5=((h.comp (C (C x)+X)).coeff 4).derivative)
  (fd:f.natDegree≤5) (fp:0<d₀→f.map (evalRingHom 0)≠0)
  (cl:0<d₀→∀i,(Q i).eval 0≠0) (rk:X^(2*g)∣r) (nz:g=0 → (r.eval 0) ≠ 0)
  (y:I→ FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i)))
  (acw:ℝ) (r14:e=14→ acw=0) (paid:acw=0∨acw=1∧A₄.eval 0=0∧(B.coeff e).eval 0=0∧∀i,(Q i).eval 0≠0)
  (fare:ℝ) (MS:uiI e≤fare ∨ e=13∧337/20≤fare∧(0<d₀∨acw=0∧¬X^2∣h.eval (C x))):
  uqx h B e P Q a p g+acw≤fare+(0:ℝ)+
   (if e=13 then (27/2:ℝ) else if e=14 then 15 else 27)*d₀:=by
 obtain ⟨v',eq,_⟩:=v.toWall.reduce fac
 have unique:=lPZ N src ex fe v.pq ye slo v.hit
 have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
  rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
 have fa(hd:0<d₀)(i:I):X^(a i)∣form f 5 (P i) (Q i):=by
  have qe:=cl hd i
  have yf:high 0 (y i):=aGk qe (by rw[ye i];exact high.basic _)
  apply bzY (v.qn i) (ye i) fd
  rw[slo i]
  have paid:=bh9 (h:=h) (k:=a i) qe (v.qn i) (ye i) v.hd.le (kh i)
  have pp:=paid.mul (usU N yf).1
  exact pp
 have nn:(0:ℝ)≤0:=le_rfl
 have lift (kO:uqx h B e P Q a p g≤unT e+(0:ℝ)+
      (if e=13 then (25/2:ℝ) else if e=14 then 15 else 27)*d₀):
    uqx h B e P Q a p g+acw≤fare+(0:ℝ)+
      (if e=13 then (27/2:ℝ) else if e=14 then 15 else 27)*d₀:=by
   have r1:acw≤1:=by rcases paid with u|⟨u,_⟩<;>rw[u]<;>norm_num
   have rz:acw≤(if e=14 then (0:ℝ) else 1):=by split;exact (r14 ‹_›).le;exact r1
   have dd:=Nat.cast_nonneg (α:=ℝ) d₀
   rcases MS with up|⟨rfl,up,ww⟩
   ·unfold uiI at up
    unfold unT at kO
    split_ifs at kO rz up ⊢ <;> linarith only[kO,r1,rz,up,dd]
   norm_num[unT] at kO ⊢
   rcases ww with q|⟨q,_⟩
   ·have pos:(1:ℝ)≤d₀:=by exact_mod_cast q
    linarith only[kO,r1,up,pos]
   linarith only[kO,up,q,dd]
 by_cases lo:0<d₀
 ·apply lift
  by_cases cc:X^3∣h.eval (C x)
  ·have bb:X∣A₂:=by
    have h2:h.coeff 2=A₂:=by rw[src];simp[coeff_C_mul,coeff_X_pow]
    rw[←h2,fac,coeff_C_mul]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ lo.ne') _
   have ho:=ao1 x src bb cc
   have fc:X^2∣(f.comp (C (C x)+X)).coeff 1:=by
    rw[fe,X_pow_dvd_iff]
    intro i hi
    rw[coeff_derivative,ho (i+1) 0 (by omega),zero_mul]
   have via:=hT0 (P:=P) (Q:=Q) (x:=x) (f:=f) fd v.hit (ex.resolve_right (fun no=>no ho)) fc
   exact v.diX he fac pr (a4T (w:=4) v'.hd v.hit (ce5 (dr6 src fac) pr x))
    (.inl lo) nn (ρ:=1/2) (by omega) (.inr (.inr ⟨rfl,rfl,unique bb cc⟩)) fd fp (fun _=>fa lo) (fun _=>via)
  have no:¬X^2∣H.eval (C x):=by
   intro k
   apply cc
   rw[fac,eval_mul,eval_C,show (3:ℕ)=1+2 by decide,pow_add]
   exact mul_dvd_mul (pow_dvd_pow _ lo) k
  have le:d₀≤2:=by
   by_contra! high
   apply cc
   rw[fac,eval_mul,eval_C]
   exact dvd_mul_of_dvd_left (pow_dvd_pow _ high) _
  exact v.diX he fac pr (a4T (w:=1) v'.hd v.hit ⟨C x,eval_C,no⟩)
   (.inl lo) nn (ρ:=1) (fun _=>le) (.inl ⟨rfl,rfl⟩) fd fp (fun _=>fa lo) (by intro h;omega)
 have dz:d₀=0:=by omega
 subst d₀
 have abl:h=H:=by simpa using fac
 subst H
 have base:unT e≤unT e+(0:ℝ)+ (if e=13 then (25/2:ℝ) else if e=14 then 15 else 27)*(0:ℕ):=by
  rw[Nat.cast_zero,mul_zero,add_zero]
  exact le_add_of_le_of_nonneg le_rfl nn
 by_cases two:X^2∣h.eval (C x)
 case neg=>
  apply lift
  have tr:=a4T (w:=1) v.hd v.hit ⟨C x,eval_C,two⟩
  rcases Nat.eq_zero_or_pos g with rfl|gg
  ·exact (l1E (v.repair (fun _=>pr) tr (fun _=>rfl) (by omega))).trans base
  exact v.diX he fac pr tr (.inr gg) nn (ρ:=1) (by omega) (.inl ⟨rfl,rfl⟩) fd fp (by intro h;omega) (by intro;omega)
 have allowed:uiI e≤fare:=MS.resolve_right (by
  rintro ⟨_,_,h⟩
  rcases h with h|h
  ·omega
  exact h.2 two)
 by_cases thick:X∣A₂∧X^3∣h.eval (C x)
 case neg=>
  have s:∃T:L[X],T.eval 0=x∧¬X^3∣h.eval T:=by
   by_cases e:X^3∣h.eval (C x)
   ·exact mE5 src (fun w=>thick ⟨w.1,e⟩)
   exact ⟨C x,eval_C,e⟩
  have fan:=mEZ N src two thick fe fd v.hd.le v.pq ye slo v.hit
  have tr:=a4T (w:=2) v.hd v.hit s
  rcases Nat.eq_zero_or_pos g with rfl|gg
  ·have rr:aCt h B e P Q a p 2 0 0 0:=v.repair (fun _=>pr) tr (fun _=>rfl) (by omega)
   by_cases lb:∀i,p i=1→a i≤2
   ·obtain ⟨S,c,k⟩:=fan
    have u:=l12 rr ⟨S,c,k⟩ lb
    have h:acw≤1:=by rcases paid with e|⟨e,_⟩<;>rw[e]<;>norm_num
    simp only[Nat.cast_zero,mul_zero,add_zero]
    linarith only[h,u,allowed]
   push Not at lb
   obtain ⟨i,ip,hi⟩:=lb
   have qn:(Q i).eval 0≠0:=by
    have hit:(P i).eval 0=x*(Q i).eval 0:=by by_contra ne;simp[v.hit,ne] at ip
    rcases v.pq i with t|t
    ·exact right_ne_zero_of_mul (hit ▸ t)
    exact t
   have aFZ:high 3 (V(y i) h):=(bh9 (h:=h) (k:=a i) qn (v.qn i) (ye i) v.hd.le (kh i)).down hi
   have twoFan:=mE0 N src two thick fe fd v.hd.le v.pq ye slo v.hit ⟨i,ip,aFZ⟩
   have light:uqx h B e P Q a p 0+acw≤uiI e:=by
    by_cases small:e=13
    ·subst e
     have taller (k:I) (kp:p k=1) (n:ℕ) (lb:n≤a k):high n (V(y k) h):=by
      have q:(Q k).eval 0≠0:=by
       have hit:(P k).eval 0=x*(Q k).eval 0:=by by_contra ne;simp[v.hit,ne] at kp
       rcases v.pq k with t|t
       ·exact right_ne_zero_of_mul (hit ▸ t)
       exact t
      exact (bh9 (h:=h) (k:=a k) q (v.qn k) (ye k) v.hd.le (kh k)).down lb
     have r:=l9y N rr src two thick fe fe3 fe5 fd v.hd.le v.pq ye slo v.hit ⟨i,ip,aFZ⟩ taller (nz rfl) recov
      (UT 13/Fintype.card I) acw (by
       rcases paid with eq|⟨eq,lo,hi,qu⟩
       ·exact .inl eq
       exact .inr ⟨eq,pr,by rw[src];simp[coeff_C_mul,coeff_X_pow,lo],hi,qu⟩)
     simpa only [uqx,uiI,ue3,if_pos, Nat.cast_zero,mul_zero,add_zero] using r
    have OZ:2*(ue3 e)^2+12*ue3 e≤uiI e:=by
     simp [ue3,uiI,small];split_ifs<;>norm_num
    rcases paid with paid|⟨rfl,low,top,qu⟩
    ·rw[paid,add_zero]
     exact l15 (F:=uiI e) (W:=2) rr (by decide) twoFan
      (.inr (.inr (.inr rfl))) (.inl (by norm_num))
      (by linarith only[OZ])
    let M:=ad6 a p 0 0
    have cap (j:I):3*a j+2*0+0*p j≤M j:=by unfold M ad6 aoi;omega
    have pm (j:I):2*p j≤M j:=by unfold M ad6 aoi;omega
    have data:aiO h B 4 e P Q a a M:=by
     have abl:azl a p 0 0=a:=by funext j;simp[azl]
     simpa only [abl,pow_zero,map_one,one_mul] using rr.inputs cap
    have low':(h.coeff 4).eval 0=0:=by rw[src];simp[coeff_C_mul,coeff_X_pow,low]
    have kO:=data.mK8 pm twoFan tr (c:=0) (V:=0) (fun j=>by simp)
     (by omega) v.hd pr low' top qu (ue3 e) (UT e/Fintype.card I)
     (by unfold ue3;split_ifs<;>norm_num)
    norm_num [uqx,M] at kO ⊢
    linarith only[kO,OZ]
   exact light.trans (by rw[Nat.cast_zero,mul_zero,add_zero];linarith only[nn,allowed])
  apply lift
  exact v.diX he fac pr tr (.inr gg) nn (ρ:=3/4) (by omega) (.inr (.inl ⟨rfl,rfl,rfl,fan⟩)) fd fp (by intro h;omega) (by intro;omega)
 have ne:A₄.eval 0≠0:=by
  intro a4
  apply pr
  have a2:A₂.eval 0=0:=by simpa only[X_dvd_iff,coeff_zero_eq_eval_zero] using thick.1
  have a0:=thick.2
  have h0:X∣h.eval (C x):=(dvd_pow_self _ (by decide:3≠0)).trans a0
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,src] at h0
  simp [a4,a2] at h0
  simp [src,a4,a2,h0]
 have lift':unT e≤uiI e:=by unfold unT uiI;split_ifs<;>norm_num
 have r0:acw=0:=paid.resolve_right (fun h=>ne h.2.1)
 rw[r0,add_zero]
 have sh:=unique thick.1 thick.2
 have tr:=a4T (w:=4) v.hd v.hit (ce5 src pr x)
 have ho:=ao1 x src thick.1 thick.2
 have fc:X^2∣(f.comp (C (C x)+X)).coeff 1:=by
  rw[fe,X_pow_dvd_iff]
  intro i hi
  rw[coeff_derivative,ho (i+1) 0 (by omega),zero_mul]
 have tf:=hT0 (P:=P) (Q:=Q) (x:=x) (f:=f) fd v.hit (ex.resolve_right (fun no=>no ho)) fc
 have fa' (i:I):X^(a i)∣form f 5 (P i) (Q i):=by
  by_cases qi:(Q i).eval 0=0
  ·have pn:=(v.pq i).resolve_right (not_not.mpr qi)
   have nn:(form h 4 (P i) (Q i)).eval 0≠0:=by
    rw[exR h 4 _ _ _ qi,show h.coeff 4=A₄ by rw[src];simp[coeff_C_mul,coeff_X_pow]]
    exact mul_ne_zero ne (pow_ne_zero _ pn)
   have zero:a i=0:=(v.eq i).trans (rootMultiplicity_eq_zero (p:=form h 4 (P i) (Q i)) (x:=(0:L)) nn)
   rw[zero,pow_zero]
   exact one_dvd _
  apply bzY (v.qn i) (ye i) fd
  rw[slo i]
  have yf:high 0 (y i):=aGk qi (by rw[ye i];exact high.basic _)
  have paid:=bh9 (h:=h) (k:=a i) qi (v.qn i) (ye i) v.hd.le (kh i)
  have pp:=paid.mul (usU N yf).1
  exact pp
 rcases Nat.eq_zero_or_pos g with rfl|gg
 ·have rr:aCt h B e P Q a p 4 (2*0) 0 0:=v.repair (u:=0) (c:=0) (fun _=>pr) tr (fun _=>rfl) (by omega)
  have alt:(∃i,p i=1∧a i≤3)∨(cpf P Q p ∧ (∀i,p i=1→4≤a i) ∧ ((∃i,p i=1∧a i≤5) ∨ (cx3 P Q p ∧ ∀i,p i=1→6≤a i))):=by
   by_cases sm:∃i,p i=1∧a i≤3
   ·exact .inl sm
   have arx:∀i,p i=1→4≤a i:=by
    intro i hi
    exact by have q:¬a i≤3:=fun h=>sm ⟨i,hi,h⟩;omega
   have three:=v.m01 N src (ex.resolve_right (fun no=>no ho)) thick.1 fe fe3 fe5 fd fc ye slo kh sh arx
   refine .inr ⟨three,arx,?_⟩
   by_cases mid:∃i,p i=1∧a i≤5
   ·exact .inl mid
   have six:∀i,p i=1→6≤a i:=by
    intro i hi
    have q:¬a i≤5:=fun h=>mid ⟨i,hi,h⟩
    omega
   exact .inr ⟨v.jd4 N src (ex.resolve_right (fun no=>no ho)) thick.1 fe fe3 fe5 fd fc ye slo kh three six,six⟩
  refine (l10 rr sh fd fa' tf alt).trans ?_
  simp only[Nat.cast_zero,mul_zero,add_zero]
  exact allowed
 have core:=v.diX he fac pr tr (.inr gg) nn (ρ:=1/2) (by omega) (.inr (.inr ⟨rfl,rfl,sh⟩))
   fd fp (fun _=>fa') (fun _=>tf)
 simp only[Nat.cast_zero,mul_zero,add_zero] at core ⊢
 exact core.trans (lift'.trans allowed)
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace ah3
variable {ix b:ℕ} {a A:BiPoly L} (t:ah3 D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
set_option maxHeartbeats 2000000
include NL in
theorem gcc (j:I) (hj:D.k j=1)
  (cl:T.eval (BinaryIRSProfile.domain j)≠0)
  (acw:ℝ) (paid:acw=0∨acw=1∧(μ (D.gj 2)).eval (DJ j)=0∧t.tier.e=13∧μ (D.gj 2)∣A.coeff 13)
  (fare:ℕ→ℝ) (cheap:∀d:ℕ,(C (X^d):BiPoly L)∣Push.RG W₀ H₀ h₀ (some (DJ j))→
    uiI t.tier.e≤fare d ∨ t.tier.e=13∧337/20≤fare d∧(0<d∨acw=0∧
    ¬X^2∣(Push.RG W₀ H₀ h₀ (some (DJ j))).eval (C (ι (D.y j))))):
  ∃d:ℕ,(C (X^d):BiPoly L)∣Push.RG W₀ H₀ h₀ (some (DJ j))∧
   t.uk6 (some (DJ j))+acw≤fare d+
    (if t.tier.e=13 then (27/2:ℝ) else if t.tier.e=14 then 15 else 27)*d:=by
  letI:Nonempty (↥t.KT):=Finset.card_pos.mp
   (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
  let x:=some (DJ j)
  have b:aNz (Push.RG W₀ H₀ h₀ x) (Push.RG W₀ t.tier.J A x) t.tier.e
    (up W₀ t.P t.Q x) (dn t.Q x)
    (agb W₀ H₀ 4 h₀ t.P t.Q x)
    (anH t.P t.Q (target D) (arA D T) x) (ι (D.y j)) (ald W₀ t.tier.G a x):=by
   apply t.frame.hFc _ _ _ t.tier.low
   ·intro i
    rw[anH,target_eq,u0n,bdc,if_pos (Or.inr ⟨hj,cl⟩)]
   intro i
   have r:=t.raw NL x i
   have tp:api (μ T) x=0:=by
    apply rootMultiplicity_eq_zero
    change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0
    rw[eval_map_apply]
    exact (_root_.map_ne_zero_iff ι (ι).injective).mpr cl
   rw[tp,mul_zero,pow_zero,one_mul] at r
   exact r
  obtain ⟨d,u,fac,pr⟩:=aSB b.hn
  obtain ⟨rk,y,ye,sl,recov⟩:=t.frame.cpp (DJ j) (f:=D.f0.map μ) NL t.eq
  obtain ⟨m,mk,_,_,one⟩:=t.ct.low j (by omega)
  have ex:¬Oi (TK.sf D j) 3∨¬Oi (TK.sh D j) 3:=by
   have smaller (g:BiPoly L) (o:Oi g 3):Oi g (m+1):=by
    intro i k h
    exact o i k (by omega)
   exact one.imp (fun u e=>u (smaller _ e)) (fun u e=>u (smaller _ e))
  have fe:=t.ct.fe j 0
  have fe3:=t.ct.fe j 1
  have fe5:=t.ct.fe j 2
  unfold TK.sf TK.sh at ex fe fe3 fe5
  rw[tU,tU,bGf] at ex fe fe3 fe5
  have fp:0<d→((D.f0.map μ).map (Xd (DJ j))).map (evalRingHom 0)≠0:=by
   intro hd
   have hp:(h₀).map (Xd (DJ j))=C (X^d)*u:=fac
   have flat (p:BiPoly L):residue (tU (DJ j) 0 p)=(p.map (Xd (DJ j))).map (evalRingHom 0):=by
    rw[tU,bGf,C_0,C_0,zero_add,comp_X]
   have pr':=t.ct.prim (DJ j)
   rw[flat,flat,hp,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,
     zero_pow hd.ne',C_0,zero_mul] at pr'
   exact pr'.resolve_right (not_not.mpr rfl)
  have clQ:0<d→∀i,(dn t.Q x i).eval 0≠0:=by
   intro hd i
   let x₀:=DJ j
   have hp:(h₀).map (Xd (DJ j))=C (X^d)*u:=fac
   have hy:(h₀).map (evalRingHom x₀)=0:=by
    unfold x₀
    rw[←ehX,hp,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,
     zero_pow hd.ne',C_0,zero_mul]
   have nh:((h₀).coeff 4).eval x₀=0:=by
    have k:=congrArg (fun q:L[X]=>q.coeff 4) hy
    simpa only [coeff_map,coe_evalRingHom,coeff_zero] using k
   have tc:(μ T).eval x₀≠0:=by
    change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0
    rw[eval_map_apply]
    exact (_root_.map_ne_zero_iff ι ι.injective).mpr cl
   obtain ⟨R,br,_,_,cp⟩:=t.clean i
   have rn:R.eval x₀≠0:=(cal cp x₀).resolve_right (by rw[eval_mul,nh,zero_mul];simp)
   have bz:(R*μ T).eval x₀≠0:=by rw[eval_mul];exact mul_ne_zero rn tc
   obtain ⟨m,hm⟩:=br
   rw[hm,eval_mul] at bz
   change eval 0 (taylor x₀ (t.Q i))≠0
   rw[taylor_eval,zero_add]
   exact left_ne_zero_of_mul bz
  have ev:(aQS j (D.gj 2)).eval 0=(μ (D.gj 2)).eval (DJ j):=by
   change eval 0 (taylor (DJ j) (μ (D.gj 2)))=_
   rw[taylor_eval,zero_add]
  have aeP:acw=0∨acw=1∧(aQS j (D.gj 2)).eval 0=0∧
     ((Push.RG W₀ t.tier.J A x).coeff t.tier.e).eval 0=0∧∀i,(dn t.Q x i).eval 0≠0:=by
   rcases paid with u|⟨u,vx,he,div⟩
   ·exact .inl u
   refine .inr ⟨u,ev.trans vx,?_,?_⟩
   ·unfold x
    rw[Push.RG,coeff_map,he]
    change (taylor (DJ j) _).eval 0=0
    rw[taylor_eval,zero_add];exact eval_eq_zero_of_dvd_of_eval_eq_zero div vx
   intro i
   have tx:(μ T).eval (DJ j)≠0:=by
    change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0
    rw[eval_map_apply]
    exact (_root_.map_ne_zero_iff ι ι.injective).mpr cl
   have hh:(h₀).coeff 4=μ (D.gj 2):=by rw[coeff_map,show D.f1.coeff 4=D.gj 2 from D.ukh 2]
   obtain ⟨R,dv,_,_,XA⟩:=t.clean i
   have rn:R.eval (DJ j)≠0:=by
    refine (cal XA (DJ j)).resolve_right ?_
    rw[hh,eval_mul,vx,zero_mul];simp
   change eval 0 (taylor (DJ j) (t.Q i))≠0
   rw[taylor_eval,zero_add]
   intro e
   have w:=eval_eq_zero_of_dvd_of_eval_eq_zero dv e
   rw[eval_mul] at w
   exact mul_ne_zero rn tx w
  have q:=b.l11 NL t.tier.high fac pr (u5q j) ex fe fe3 fe5 (natDegree_map_le.trans t.ct.fc) fp clQ rk (by
    intro e
    rw[eval_pow]
    apply pow_ne_zero
    intro h
    have hn:(RG W₀ t.tier.G a x).coeff 0≠0:=by
     have gd:(RG W₀ t.tier.G a x).natDegree=0:=Nat.eq_zero_of_le_zero (natDegree_map_le.trans t.frame.sheet.gd)
     rw[←gd]
     exact leadingCoeff_ne_zero.mpr (aUL t.frame.sheet.gn W₀ t.tier.G x).1
    exact (Nat.ne_of_gt ((rootMultiplicity_pos hn).mpr h)) e) y ye sl recov acw (by intro u;rcases paid with x|x;exact x;have:=x.2.2.1;omega) aeP (fare d) (cheap d ⟨u,fac⟩)
  dsimp only[x] at q fac
  refine ⟨d,⟨u,fac⟩,?_⟩
  have H:¬2≤D.k j:=by omega
  simpa only [uk6,uqx,aWY,aSx,token,a8Y,a6p,if_neg H,Nat.cast_zero,
   mul_zero,add_zero,sub_zero] using q
include NL in
theorem hV5 (j:I) (hj:D.k j=1)
  (cl:T.eval (BinaryIRSProfile.domain j)≠0)
  (acw:ℝ) (paid:acw=0∨acw=1∧(μ (D.gj 2)).eval (DJ j)=0∧t.tier.e=13∧μ (D.gj 2)∣A.coeff 13):
  ∃d:ℕ,(C (X^d):BiPoly L)∣Push.RG W₀ H₀ h₀ (some (DJ j))∧
   t.uk6 (some (DJ j))+acw≤uiI t.tier.e+
    (if t.tier.e=13 then (33/2:ℝ) else if t.tier.e=14 then 15 else 27)*d:=by
  obtain ⟨d,dv,z⟩:=t.gcc NL j hj cl acw paid (fun _=>uiI t.tier.e) (fun _ _=>Or.inl le_rfl)
  refine ⟨d,dv,?_⟩
  split_ifs at z ⊢ <;> linarith only[z,Nat.cast_nonneg (α:=ℝ) d]
end ah3
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexLowSingle60
