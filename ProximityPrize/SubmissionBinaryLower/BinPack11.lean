import ProximityPrize.SubmissionBinaryLower.BinPack08
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.BinPack04
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
section UnitGroupOfBinary6407T4Rows
section
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
/-!
# Fast Pure-`Int` Kernel-Decidable Certificate Verifiers & Soundness Theorems (Binary 64.01)
Provides zero-`Nat.gcd`, pure-`Int` boolean checkers (`decide`-compatible, pure kernel decide)
and 100% formal soundness proofs connecting directly to:
- `ubi.uqX` & `usf.vquotLbQ`,
- `ubx.un4` & `ubx.uAz3`,
- Sparse integer Farkas duality for ALL 116 Table 4 branches (both infeasibility and single-`(m, s)` surplus),
- Compact integer-weight dual certificates for Tables 1,2,and 3!
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace udo
open ubl ubi umb usf ubx
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary BCHKSSubstitutionVanish uiw ucV
open scoped BigOperators
def uAP9 (wY s:ℕ) (Wnum Wden:ℤ):ℤ:=
 (List.range (s+1)).foldl (fun acc k=>
  (List.range 2).foldl (fun acc2 r=>
   if k+r≤s then
    let uN:ℤ:=Wnum-((k*(wY-1)+r*wY:ℕ):ℤ)*Wden
    let u1N:ℤ:=max 0 (uN+(wY:ℤ)*Wden)
    let u0N:ℤ:=max 0 uN
    acc2+(u1N*u1N+4*Wden*u0N+8*(wY:ℤ)*Wden*Wden)
   else acc2) acc) 0
private lemma uA3O {α:Type*} (l:List α) (f:α→ℤ) (init:ℤ):
  l.foldl (fun acc x=> acc+f x) init=init+(l.map f).sum:=by
 induction l generalizing init with
 | nil=> simp
 | cons a t ih=>
   simp only[List.foldl_cons,List.map_cons,List.sum_cons,ih]
   ring
private lemma uA3Q (n:ℕ) (f:ℕ→ℤ):
  ((List.range n).map f).sum = ∑ i∈Finset.range n,f i:=by
 induction n with
 | zero=> simp
 | succ k ih=>
   rw[List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]
   simp
lemma uBP4 (wY s:ℕ) (hwY:0<wY) (Wnum Wden:ℤ) (hden:0<Wden):
  (uAP9 wY s Wnum Wden:ℚ)/((8*(wY:ℤ)*Wden*Wden:ℤ):ℚ) =
   uqX wY ((Wnum:ℚ)/(Wden:ℚ)) s:=by
 have hwQ:(0:ℚ)<(wY:ℚ):=by exact_mod_cast hwY
 have hdQ:(0:ℚ)<(Wden:ℚ):=by exact_mod_cast hden
 let term (k r:ℕ):ℤ:=
  if k+r≤s then
   let uN:ℤ:=Wnum-((k*(wY-1)+r*wY:ℕ):ℤ)*Wden
   let u1N:ℤ:=max 0 (uN+(wY:ℤ)*Wden)
   let u0N:ℤ:=max 0 uN
   u1N*u1N+4*Wden*u0N+8*(wY:ℤ)*Wden*Wden
  else 0
 have hfold:uAP9 wY s Wnum Wden =
   ∑ k∈Finset.range (s+1), ∑ r∈Finset.range 2,term k r:=by
  unfold uAP9
  have hinner: ∀ (acc:ℤ) (k:ℕ),
    (List.range 2).foldl (fun acc2 r=>
     if k+r≤s then
      let uN:ℤ:=Wnum-((k*(wY-1)+r*wY:ℕ):ℤ)*Wden
      let u1N:ℤ:=max 0 (uN+(wY:ℤ)*Wden)
      let u0N:ℤ:=max 0 uN
      acc2+(u1N*u1N+4*Wden*u0N+8*(wY:ℤ)*Wden*Wden)
     else acc2) acc =
    acc + ∑ r∈Finset.range 2,term k r:=by
   intro acc k
   have hite: ∀ (acc2:ℤ) (r:ℕ),
     (if k+r≤s then
      let uN:ℤ:=Wnum-((k*(wY-1)+r*wY:ℕ):ℤ)*Wden
      let u1N:ℤ:=max 0 (uN+(wY:ℤ)*Wden)
      let u0N:ℤ:=max 0 uN
      acc2+(u1N*u1N+4*Wden*u0N+8*(wY:ℤ)*Wden*Wden)
     else acc2)=acc2+term k r:=fun acc2 r=> by dsimp[term];split_ifs<;>ring
   simp_rw[hite]
   rw[uA3O,uA3Q]
  simp_rw[hinner]
  rw[uA3O,uA3Q,zero_add]
 rw[hfold,Int.cast_sum,Finset.sum_div]
 unfold uqX
 apply Finset.sum_congr rfl;intro k _
 rw[Int.cast_sum,Finset.sum_div]
 apply Finset.sum_congr rfl;intro r _
 dsimp only[term]
 split_ifs with hkr
 ·set c:ℕ:=k*(wY-1)+r*wY
  have hu:(Wnum:ℚ)/(Wden:ℚ)-(c:ℚ)=((Wnum-(c:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ):=by
   push_cast;field_simp[hdQ.ne']
  have hu1:max (0:ℚ) (((Wnum-(c:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ)+(wY:ℚ)) =
    ((max (0:ℤ) (Wnum-(c:ℤ)*Wden+(wY:ℤ)*Wden):ℤ):ℚ)/(Wden:ℚ):=by
   have hadd:((Wnum-(c:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ)+(wY:ℚ) =
     ((Wnum-(c:ℤ)*Wden+(wY:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ):=by
    push_cast;field_simp[hdQ.ne']
   rw[hadd,Int.cast_max,Int.cast_zero]
   by_cases h0:(0:ℚ)≤((Wnum-(c:ℤ)*Wden+(wY:ℤ)*Wden:ℤ):ℚ)
   ·have h0d:(0:ℚ)≤((Wnum-(c:ℤ)*Wden+(wY:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ):=
     div_nonneg h0 hdQ.le
    rw[max_eq_right h0,max_eq_right h0d]
   ·have h0':((Wnum-(c:ℤ)*Wden+(wY:ℤ)*Wden:ℤ):ℚ)≤0:=le_of_not_ge h0
    have h0d:((Wnum-(c:ℤ)*Wden+(wY:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ)≤0:=
     div_nonpos_of_nonpos_of_nonneg h0' hdQ.le
    rw[max_eq_left h0',max_eq_left h0d,zero_div]
  have hu0:max (0:ℚ) (((Wnum-(c:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ)) =
    ((max (0:ℤ) (Wnum-(c:ℤ)*Wden):ℤ):ℚ)/(Wden:ℚ):=by
   rw[Int.cast_max,Int.cast_zero]
   by_cases h0:(0:ℚ)≤((Wnum-(c:ℤ)*Wden:ℤ):ℚ)
   ·have h0d:(0:ℚ)≤((Wnum-(c:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ):=
     div_nonneg h0 hdQ.le
    rw[max_eq_right h0,max_eq_right h0d]
   ·have h0':((Wnum-(c:ℤ)*Wden:ℤ):ℚ)≤0:=le_of_not_ge h0
    have h0d:((Wnum-(c:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ)≤0:=
     div_nonpos_of_nonpos_of_nonneg h0' hdQ.le
    rw[max_eq_left h0',max_eq_left h0d,zero_div]
  rw[hu,hu1,hu0]
  push_cast
  field_simp[hwQ.ne',hdQ.ne']
  ring
 ·simp
def vquotDen (m:ℕ) (cDen:ℤ):ℤ:=
 (N:ℤ)*(m:ℤ)*(m:ℤ)*(8*(wY:ℤ)*cDen*cDen)
def ceilDivNat (p q:ℕ):ℕ:=(p+q-1)/q
structure CapWitness where
 useP64:Bool
 h0:ℕ
 q_aux:ℕ
 slack:ℕ
 P0:ℕ
 M0:ℕ
 Cd:ℕ
 Ch:ℕ
 c1Bkt:ℕ
 c0Bkt:ℕ
 deriving Repr
def uASY (d m B W_Phi DeltaMax q₀:ℕ) (w:CapWitness):Bool:=
 let M_W:ℕ:=(4*W_Phi)/wY
 let mb:ℕ:=max M_W (4*B)
 let N_eff:ℕ:=(ubx.A-wY)+DeltaMax
 let tNum:ℕ:=N-wY
 let tDen:ℕ:=ubx.A-wY
 let psi0:ℕ:=1+(2*wY-1)*(2*w.h0-1)+2*(w.h0-(2*wY+1))
 (d == 1) && (q₀ == 1 || q₀ == 2) &&
 (2*B*W_Phi<2^64) &&
 ((M_W+B)*(4*W_Phi)<2^64) &&
 (1≤w.h0) && (1≤w.q_aux) && (0<w.M0) &&
 (B≤2*m*(w.h0+1)) &&
 (ubx.A+4*DeltaMax+1≤4*(w.h0+1)*wY) &&
 (4*B≤w.q_aux) &&
 (M_W*(8*N)≤w.q_aux*w.slack) &&
 (8*wY*w.slack*(w.h0+1)^2 +
  16*wY*(ubx.A-wY+10000)*(w.h0+1)+(wY+2)^2 ≤
  64*wY*w.P0*(w.h0+1)^2) &&
 (w.M0+w.P0 == ubx.A-wY) &&
 ((2*N_eff≤w.M0*(w.h0+1)) ||
  ((2*(ubx.A-wY)≤w.M0*(w.h0+1)) &&
   ((2*w.h0-1)*tDen+tNum*psi0+mb*tDen≤w.Cd*tDen) &&
   (1+mb≤w.Cd) &&
   (2*N_eff*N*4+(N+mb)*w.M0≤w.Cd*w.M0) &&
   (q₀*(tNum+(N-wY-1)*tDen)+q₀*(w.q_aux+M_W)*tDen≤w.Ch*tDen) &&
   (2*N_eff*N*(2*q₀+2)+q₀*(w.q_aux+M_W)*w.M0≤w.Ch*w.M0))) &&
 ((2*w.h0-1)*tDen+tNum*psi0≤w.Cd*tDen) &&
 (208984≤w.Cd) &&
 (2*N_eff*N*4+N*w.M0≤w.Cd*w.M0) &&
 (16*N_eff*N+N*10000^2≤w.Cd*10000^2) &&
 (q₀*(w.q_aux+M_W)≤w.Ch) &&
 (q₀*(tNum+(N-wY-1)*tDen)≤w.Ch*tDen) &&
 (2*N_eff*N*(2*q₀+2)≤w.Ch*w.M0) &&
 (2*N_eff*(4*q₀+1)≤w.Ch*10000)
structure SparseRow where
 entries:List (Nat × Int)
 rhsNum:Int
 rhsDen:Int
 deriving Repr
def rankDiffQ (d m s k:ℕ):ℚ:=
 ((rankKerD m s-rankKerD (m-k) (s-d):ℕ):ℚ)/((m:ℚ)*(m:ℚ))
end udo
end ProximityPrize.SubmissionBinaryLower
end
section
open ProximityPrize.SubmissionBinaryLower udo
namespace uhe
def allowance (m B W D q H cap:ℕ) (c:CapWitness):Bool:=
 if c.useP64 then
  let mb:=max (4*W/1048575) (4*B)
  uASY 1 m B W D q c &&
  decide ((c.Cd+mb+B+1)*H+(c.Cd+mb+B)*q*B+c.Ch*B≤ cap)
 else
  let den:=1476980-1048575
  let num:=2097152-1048575
  let psi:=1+(2*1048575-1)*(2*B-1)+2*(B-(2*1048575+1))
  decide (1≤ B∧(((2*B-1)*den+num*psi)*H+num*q*B+q*(2097152-1048575-1)*B*den≤cap*den))
end uhe
end
namespace ProximityPrize.SubmissionBinaryLower
namespace u3W
open ubl
open ubx (A)
open udo
inductive T4ABranch where
 | det
 | p0Zero
 | p0 (m21Nz rGt p0M10D4 q2M21M10:Bool)
 | b1c1 (rGt r4g4:Bool) (bCase:Nat)
 deriving Repr,DecidableEq
structure T4BBranch where
 rGt:Bool
 vCancel:Bool
 q1Case:Nat
 odeCase:Nat
 deriving Repr,DecidableEq
end u3W
end ProximityPrize.SubmissionBinaryLower
end
end UnitGroupOfBinary6407T4Rows
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.uACu
open Polynomial ubi ubw ucq
open uck uf8 ucK u3T
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
noncomputable def ydeg {A:Type*} [CommRing A] (P:ContactPoly A):ℕ:=
 (Polynomial.Bivariate.swap P).natDegree
private theorem swap_coeff {R:Type*} [CommRing R] (P:Polynomial R[X]) (a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=> simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=> simp only[map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]
theorem uD11 {A:Type*} [CommRing A] (P:ContactPoly A) (d:ℕ):
  ydeg P≤ d↔∀ k,(P.coeff k).natDegree≤ d:=by
 constructor
 ·intro h k
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw[←swap_coeff P j k]
  rw[coeff_eq_zero_of_natDegree_lt (h.trans_lt hj),coeff_zero]
 ·intro h
  unfold ydeg
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  apply Polynomial.ext
  intro k
  rw[swap_coeff,coeff_eq_zero_of_natDegree_lt ((h k).trans_lt hj),coeff_zero]
variable {K:Type*} [Field K]
end ProximityPrize.SubmissionBinaryLower.uACu
section
namespace ProximityPrize.SubmissionBinaryLower.ucF
open Polynomial ubi uACu uby
open scoped Classical BigOperators
set_option maxHeartbeats 1200000
local notation (priority := high) "X" => Polynomial.X
local notation "PP" R => Polynomial (Polynomial R)
section Ring
variable {R:Type*} [CommRing R]
theorem uCN3 {ι:Type*} (s:Finset ι) (p:ι→ PP R) (d:ℕ)
  (h: ∀ i∈s,Homogeneous d (p i)):Homogeneous d (∑ i∈s,p i):=by
 intro k j ne
 simp only[finsetSum_coeff]
 exact Finset.sum_eq_zero fun i hi=> h i hi k j ne
theorem uAA0 (a:R) (k j:ℕ):
  Homogeneous (k+j) (monomial k (monomial j a)):=by
 intro l i ne
 by_cases h:k=l
 ·subst l
  have e:j≠i:=by omega
  simp[coeff_monomial,Finsupp.single_apply,e]
 ·simp[coeff_monomial,Finsupp.single_apply,h]
theorem uAhI {p:PP R} {d:ℕ} (h:Homogeneous d p) (n:ℕ):
  Homogeneous (n*d) (p^n):=by
 induction n with
 | zero=>
  rw[pow_zero,zero_mul]
  simpa only [monomial_zero_left,C_1,Nat.zero_add] using uAA0 (1:R) 0 0
 | succ n ih=>
  rw[pow_succ,Nat.succ_mul]
  exact u7S ih h
noncomputable def shift (r:R):(PP R)→+*(PP R):=
 (taylorAlgHom (C r*X)).toRingHom
theorem uAUP {p:PP R} {d:ℕ} (hp:Homogeneous d p) (r:R):
  Homogeneous d (shift r p):=by
 have pform:homogenize d (dehom p)=p:=
  uAs5 (uAUO _ _) hp (uAs4 _ _ (uAs3 hp))
 have lx:Homogeneous 1 ((X:PP R)+C (C r*X)):=by
  intro k j ne
  have h₁:=uAA0 (1:R) 1 0 k j
  have h₂:=uAA0 r 0 1 k j ne
  have e₁:monomial 1 (monomial 0 (1:R))=(X:PP R):=by simp[monomial_one_one_eq_X]
  have e₂:monomial 0 (monomial 1 r:R[X])=C (C r*X):=by
   simp[←C_mul_X_pow_eq_monomial]
  rw[e₁] at h₁
  rw[e₂] at h₂
  rw[coeff_add,coeff_add,h₁ (by omega),h₂,add_zero]
 rw[←pform]
 unfold homogenize
 rw[map_sum]
 apply uCN3
 intro k hk
 have kh:k≤ d:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
 have ee:shift r (monomial k (monomial (d-k) ((dehom p).coeff k)))=
   C (monomial (d-k) ((dehom p).coeff k))*((X:PP R)+C (C r*X))^k:=by
  simp[shift,←C_mul_X_pow_eq_monomial]
 rw[ee]
 have h₀:Homogeneous (d-k) (C (monomial (d-k) ((dehom p).coeff k)):PP R):=by
  simpa only [zero_add,monomial_zero_left] using uAA0 ((dehom p).coeff k) 0 (d-k)
 have h₁:Homogeneous k (((X:PP R)+C (C r*X))^k):=by
  simpa only [Nat.mul_one] using uAhI lx k
 simpa only [Nat.sub_add_cancel kh] using u7S h₀ h₁
theorem uAs7 (r:R) (p:PP R):dehom (shift r p)=taylor r (dehom p):=by
 change ((p.comp (X+C (C r*X))).map (evalRingHom 1))=
  (p.map (evalRingHom 1)).comp (X+C r)
 rw[map_comp]
 simp
end Ring
section Field
variable {K:Type*} [Field K] [CharP K 2]
theorem uAz0 {R:Type*} [CommRing R] {p:PP R} {d J:ℕ}
  (h:Homogeneous d p):
  (∀ k,(p.coeff k).natDegree≤ J)↔(X:R[X])^(d-J)∣dehom p:=by
 rw[X_pow_dvd_iff]
 constructor
 ·intro bound k hk
  rw[uAAc h,if_pos (by omega)]
  apply coeff_eq_zero_of_natDegree_lt
  have le:=bound k
  omega
 ·intro bound k
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases e:k+j=d
  ·have z:=bound k (by omega)
   rw[uAAc h,if_pos (by omega),show d-k=j by omega] at z
   exact z
  ·exact h k j e
end Field
end ProximityPrize.SubmissionBinaryLower.ucF
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucF
open Polynomial ubi ubw uACu uby
open scoped Classical BigOperators
set_option maxHeartbeats 1200000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
end ProximityPrize.SubmissionBinaryLower.ucF
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ucF
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
local notation (priority := high) "X" => Polynomial.X
local notation "PP" R => Polynomial (Polynomial R)
variable {R F:Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R]
 [Field F] [CharP F 2] [Algebra R F] [IsFractionRing R F]
noncomputable def line (a b:R):R[X]:=C a*X+C b
private noncomputable abbrev loc:R→+*F:=algebraMap R F
noncomputable def baseChange:(PP R)→+*(PP F):=
 mapRingHom (mapRingHom (algebraMap R F))
theorem uAUN {p:PP R} {d:ℕ} (h:Homogeneous d p):
  Homogeneous d (baseChange (F:=F) p):=by
 intro k j ne
 simp only[baseChange,coe_mapRingHom,coeff_map,h k j ne,map_zero]
theorem uAs2 (p:PP R):
  dehom (baseChange (F:=F) p)=(dehom p).map (algebraMap R F):=by
 ext k
 simp[dehom,baseChange,coeff_map,eval_map,eval_map_apply]
theorem uBCJ {a b:R} (an:a≠0) (hab:(line a b).IsPrimitive)
  (P:R[X]) (ell:ℕ):
  line a b^ell∣P ↔
   (X:F[X])^ell∣taylor (loc b/loc a) (P.map loc):=by
 letI:NormalizedGCDMonoid R:=Classical.choice inferInstance
 have ae:(loc a:F)≠0:=fun h=> an ((IsFractionRing.injective R F)
  (h.trans (map_zero _).symm))
 have prim:(line a b^ell).IsPrimitive:=by
  induction ell with
  | zero=> simpa only [pow_zero] using (isPrimitive_one:(1:R[X]).IsPrimitive)
  | succ n ih=> rw[pow_succ];exact ih.mul hab
 rw[prim.dvd_iff_fraction_map_dvd_fraction_map F,Polynomial.map_pow]
 let e:F[X] ≃ₐ[F] F[X]:=taylorEquiv (loc b/loc a)
 have moved:e ((line a b).map loc)=C (loc a)*X:=by
  change taylor (loc b/loc a) ((line a b).map loc)=_
  simp only[line,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
   LinearMap.map_add,taylor_mul,taylor_C,taylor_X]
  rw[mul_add,←C_mul,mul_div_cancel₀ (loc b) ae,add_assoc,←map_add,CharTwo.add_self_eq_zero,
   map_zero,add_zero]
 change _↔X^ell∣e (P.map loc)
 have ee:=map_dvd_iff (a:=((line a b).map loc)^ell) (b:=P.map loc) e
 rw[←ee,map_pow]
 change e ((line a b).map loc)^ell∣_↔_
 rw[moved,mul_pow]
 rw[mul_comm]
 exact ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr ae)).pow ell).mul_right_dvd
noncomputable def nativeLinear (a b:R):PP R:=
 C (C a)*X+C (C b*X)
theorem uA9W (a b:R):Homogeneous 1 (nativeLinear a b):=by
 have e:nativeLinear a b=monomial 1 (monomial 0 a)+monomial 0 (monomial 1 b):=by
  simp[nativeLinear,←C_mul_X_pow_eq_monomial,monomial_zero_left]
 rw[e]
 intro k j h
 rw[coeff_add,coeff_add,uAA0 a 1 0 k j (by omega),
  uAA0 b 0 1 k j (by omega),add_zero]
theorem uAs6 (a b:R):dehom (nativeLinear a b)=line a b:=by
 simp[nativeLinear,dehom,line]
theorem line_slope {a b:R} (an:a≠0):(line a b).natDegree=1:=by
 apply Nat.le_antisymm
 ·exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp[line]))
 ·apply le_natDegree_of_ne_zero
  simpa [line,coeff_mul_X]
theorem uC99 {a b:R} (an:a≠0) (ab:(line a b).IsPrimitive)
  {P:PP R} (d J:ℕ) (H:Homogeneous d P)
  (cap: ∀ k,((shift (algebraMap R F b/algebraMap R F a)
   (baseChange (F:=F) P)).coeff k).natDegree≤ J):
  ∃ Q:PP R,Homogeneous (d-(d-J)) Q ∧
   P=nativeLinear a b^(d-J)*Q:=by
 let ell:=d-J
 let r:=algebraMap R F b/algebraMap R F a
 have dv:=(uAz0 (uAUP (uAUN (F:=F) H) r)).mp cap
 rw[uAs7,uAs2] at dv
 obtain ⟨q,e⟩:=(uBCJ (F:=F) an ab (dehom P) ell).mpr dv
 have qd:q.natDegree≤ d-ell:=by
  by_cases qn:q=0
  ·rw[qn,natDegree_zero]
   exact Nat.zero_le _
  have ne:line a b≠0:=by
   intro z
   have h:=line_slope (b:=b) an
   rw[z,natDegree_zero] at h
   contradiction
  have bnd:=uAs3 H
  rw[e,natDegree_mul (pow_ne_zero _ ne) qn,natDegree_pow,line_slope an,mul_one] at bnd
  omega
 let Q:=homogenize (d-ell) q
 have hQ:Homogeneous (d-ell) Q:=uAUO _ _
 refine ⟨Q,hQ,?_⟩
 apply uAs5 H
 ·have hN:=u7S (uAhI (uA9W a b) ell) hQ
  simpa only [Nat.mul_one,Nat.add_sub_of_le (show ell≤ d from Nat.sub_le d J)] using hN
 ·rw[map_mul,map_pow,uAs6]
  change dehom P=line a b^ell*dehom (homogenize (d-ell) q)
  rw[uAs4 _ _ qd,e]
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial
open scoped Classical
set_option maxHeartbeats 1000000
variable {A:Type*} [CommRing A] [IsDomain A] [CharP A 2]
theorem uBFe (p:A[X]):p.derivative.derivative=0:=by
 ext n
 rw[coeff_derivative,coeff_derivative,coeff_zero]
 rcases Nat.mod_two_eq_zero_or_one n with even | odd
 ·have h:((n+1+1:ℕ):A)=0:=(CharP.cast_eq_zero_iff A 2 _).mpr (by omega)
  simp only[Nat.cast_add,Nat.cast_one] at h
  simp[h]
 ·have h:((n+1:ℕ):A)=0:=(CharP.cast_eq_zero_iff A 2 _).mpr (by omega)
  simp only[Nat.cast_add,Nat.cast_one] at h
  simp[h]
theorem uAuf [IsGCDMonoid A[X]] (a:A[X]) (an:a≠0):
  ∃ g d:A[X],g≠0∧d≠0∧g.derivative=0∧a=g*d ∧
   a.derivative=g*d.derivative∧(line d d.derivative).IsPrimitive:=by
 letI:NormalizedGCDMonoid A[X]:=Classical.choice inferInstance
 let g:=gcd a a.derivative
 obtain ⟨d,e,ad,ae,ude⟩:=extract_gcd a a.derivative
 change a=g*d at ad
 change a.derivative=g*e at ae
 have gn:g≠0:=fun z=> an (by rw[ad,z,zero_mul])
 have dn:d≠0:=fun z=> an (by rw[ad,z,mul_zero])
 have gd:g∣g.derivative*d:=by
  have h:=congrArg derivative ad
  rw[derivative_mul,ae] at h
  have hh:g.derivative*d=g*e-g*d.derivative:=eq_sub_of_add_eq h.symm
  rw[hh]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
 have ge:g∣g.derivative*e:=by
  have h:=congrArg derivative ae
  rw[uBFe,derivative_mul] at h
  have hh:g.derivative*e=0-g*e.derivative:=eq_sub_of_add_eq h.symm
  rw[hh]
  exact dvd_sub (dvd_zero _) (dvd_mul_right _ _)
 have rel:g∣g.derivative:=by
  have h:=(dvd_gcd gd ge).trans (gcd_mul_left' g.derivative d e).dvd
  exact (ude.dvd_mul_right).mp h
 have zg:g.derivative=0:=by
  by_cases h:g.natDegree=0
  ·exact derivative_of_natDegree_zero h
  by_contra nz
  exact (Nat.not_le_of_lt (natDegree_derivative_lt h)) (natDegree_le_of_dvd rel nz)
 have de:d.derivative=e:=by
  have h:=congrArg derivative ad
  rw[derivative_mul,zg,zero_mul,zero_add,ae] at h
  exact mul_left_cancel₀ gn h.symm
 refine ⟨g,d,gn,dn,zg,ad,by rwa [de],?_⟩
 rw[de,isPrimitive_iff_isUnit_of_C_dvd]
 intro q hq
 obtain ⟨f,hf⟩:=hq
 have all (n:ℕ):q∣(line d e).coeff n:=⟨f.coeff n,by rw[hf,coeff_C_mul]⟩
 have he:q∣e:=by simpa [line,coeff_mul_X] using all 0
 have hd:q∣d:=by simpa [line,coeff_mul_X] using all 1
 exact isUnit_of_dvd_unit (dvd_gcd hd he) ude
example (K:Type*) [Field K] [CharP K 2] (a:K[X][X]) (an:a≠0):
  ∃ g d:K[X][X],g≠0∧d≠0∧g.derivative=0∧a=g*d ∧
   a.derivative=g*d.derivative∧(line d d.derivative).IsPrimitive:=
 uAuf a an
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ubi ubw ucK
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
local notation "CP" => ContactPoly (Polynomial K)
local notation "R" => Polynomial (Polynomial K)
noncomputable def seedDegree (a:R):ℕ:=mixed 0 (C (C a):CP)
theorem uur (a:R) (h:ℕ):
  seedDegree a≤ h↔∀ i,(a.coeff i).natDegree≤ h:=by
 rw[seedDegree,ujW]
 constructor
 ·intro h i
  by_cases z:a.coeff i=0
  ·simp[z]
  ·simpa using h 0 0 i (by simpa using z)
 ·intro h k j i non
  by_cases k0:k=0
  ·subst k
   by_cases j0:j=0
   ·subst j
    simpa using h i
   ·simp[coeff_C,j0] at non
  ·simp[coeff_C,k0] at non
theorem uAWx {a b:R} (an:a≠0) (bn:b≠0):
  seedDegree (a*b)=seedDegree a+seedDegree b:=by
 unfold seedDegree
 rw[map_mul,map_mul,mixed_mul _ (C_ne_zero.mpr (C_ne_zero.mpr an)) (C_ne_zero.mpr (C_ne_zero.mpr bn))]
theorem uDKj (a:R):seedDegree a.derivative≤ seedDegree a:=by
 apply (uur _ _).mpr
 intro i
 rw[coeff_derivative]
 have n:((i:K[X])+1).natDegree=0:=by rw[←Nat.cast_succ,←C_eq_natCast,natDegree_C]
 exact natDegree_mul_le.trans (by rw[n,add_zero];exact (uur _ _).mp le_rfl (i+1))
theorem u2L (a b:R) (k j:ℕ):
  ((nativeLinear a b).coeff k).coeff j =
   if k=1∧j=0 then a else if k=0∧j=1 then b else 0:=by
 unfold nativeLinear
 simp only[coeff_add,coeff_C_mul_X,coeff_C]
 split_ifs<;>simp_all [coeff_C,coeff_C_mul_X,coeff_X]<;>(intro eq;omega)
theorem uAGA {a b:R} (an:a≠0):(nativeLinear a b).natDegree=1:=by
 apply Nat.le_antisymm
 ·apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  ext j
  rw[u2L,coeff_zero]
  split_ifs with h h'
  ·omega
  ·omega
  ·rfl
 ·apply le_natDegree_of_ne_zero
  intro z
  have t:=u2L a b 1 0
  rw[z,coeff_zero] at t
  exact an (by simpa using t.symm)
theorem uA3L (w:ℕ) (hw:1≤ w) {a:R} (an:a≠0):
  wdeg w (nativeLinear a a.derivative)=w-1+a.natDegree:=by
 apply Nat.le_antisymm
 ·apply (ug4 _ _ _).mpr
  intro k j i nz
  rw[u2L] at nz
  split_ifs at nz with h h'
  ·rcases h with ⟨rfl,rfl⟩
   have u:=le_natDegree_of_ne_zero nz
   omega
  ·rcases h' with ⟨rfl,rfl⟩
   have u:=(le_natDegree_of_ne_zero nz).trans (natDegree_derivative_le a)
   have h0:a.natDegree≠0:=fun hz=> nz (by rw[derivative_of_natDegree_zero hz,coeff_zero])
   omega
  ·simp at nz
 ·have c:(((nativeLinear a a.derivative).coeff 1).coeff 0).coeff a.natDegree≠0:=by
   rw[u2L]
   simpa [coeff_natDegree] using leadingCoeff_ne_zero.mpr an
  have h:=(ug4 w _ _).mp le_rfl 1 0 a.natDegree c
  omega
theorem uA3K (q:ℕ) {a:R} (an:a≠0):
  mixed q (nativeLinear a a.derivative)=q+seedDegree a:=by
 apply Nat.le_antisymm
 ·apply (ujW _ _ _).mpr
  intro k j i nz
  rw[u2L] at nz ⊢
  split_ifs at nz ⊢ with h h'
  ·rcases h with ⟨rfl,rfl⟩
   have v:=(uur a _).mp le_rfl i
   omega
  ·rcases h' with ⟨rfl,rfl⟩
   have v:=(uur _ _).mp (uDKj a) i
   omega
  ·simp at nz
 ·have h:seedDegree a≤ mixed q (nativeLinear a a.derivative)-q:=by
   apply (uur _ _).mpr
   intro i
   by_cases z:a.coeff i=0
   ·simp[z]
   ·have v:=(ujW q _ _).mp le_rfl 1 0 i
     (show (((nativeLinear a a.derivative).coeff 1).coeff 0).coeff i≠0 by simpa [u2L] using z)
    simpa [u2L] using (Nat.le_sub_of_add_le (by simpa [u2L] using v))
  have z:a.coeff a.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr an
  have qle:=(ujW q _ _).mp le_rfl 1 0 a.natDegree
   (show (((nativeLinear a a.derivative).coeff 1).coeff 0).coeff a.natDegree≠0 by simpa [u2L] using z)
  simp only[Nat.zero_add,Nat.mul_one] at qle
  omega
private theorem uAsL (p:R):
  contactDeriv (C (C p):CP)=C (C p.derivative):=by
 apply Polynomial.ext
 intro k
 apply Polynomial.ext
 intro j
 rcases k with _|(_|k)<;>rcases j with _|j <;>
  simp[uhv,coeff_dXBi,coeff_C,Finsupp.single_apply]
theorem uA3I (a:R):contactDeriv (nativeLinear a a.derivative)=0:=by
 have eq:nativeLinear a a.derivative=C (C a)*cR+C (C a.derivative)*cY:=by
  simp[nativeLinear,cR,cY,C_mul]
 rw[eq,u37,urS,urS,uAsL,uAsL,
  uBFe,uAci,uAsF]
 simpa only [map_zero,mul_zero,zero_mul,add_zero,zero_add] using
  (CharTwo.add_self_eq_zero (C (C a.derivative)*cR:CP))
end ProximityPrize.SubmissionBinaryLower.udR
end
namespace ProximityPrize.SubmissionBinaryLower.u9N
open Polynomial ubi ubw ucz
open udC ukL
open scoped BigOperators
set_option maxHeartbeats 2000000
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def evAt (x:K) (y:K[X]) (z:K) (P:K[X]):
  LocalPoly (Polynomial K) →+* K[X]:=
 (evalLocal x (y.eval z) P).comp
  (mapRingHom (mapRingHom (mapRingHom (evalRingHom z))))
theorem uATJ {w W s:ℕ} (x:K) (y:K[X]) (z:K) (P:K[X]) (fc:KerDIdx w W s→K[X]):
  evAt x y z P (localized x y fc)=
   evalContact (ubu (∑ e,cC (fc e)*ucS e.1) z) P:=by
 have hZ: ∀ f g:ContactPoly (Polynomial K),ubu (f*g) z=ubu f z*ubu g z:=by
  intro f g;unfold ubu;rw[Polynomial.map_mul]
 rw[show ubu (∑ e:KerDIdx w W s,cC (fc e)*ucS e.1) z =
    ∑ e:KerDIdx w W s,ubu (cC (fc e)*ucS e.1) z by
    unfold ubu;rw[Polynomial.map_sum],u4J]
 unfold localized
 rw[map_sum];apply Finset.sum_congr rfl;intro e _
 change evalLocal x (y.eval z) P (evalZLocal _ z)=_
 rw[usr,uwo,uya,map_mul,uwm,u4K,
  hZ,utc,utd,upN,u4I]
theorem uATK {w WF W s d:ℕ} (x:K) (y:K[X]) (z:K) (P:K[X])
  (fc:KerDIdx w WF d→K[X]) (gc:KerDIdx w W s→K[X]) (h b:ℕ) (L:Fibre K)
  (hF:(localized x y fc).coeff 0=(Polynomial.X:Fibre K)^h*L)
  (rows:remainderConditions (localized x y fc) ((Polynomial.X:Fibre K)^h) L b (localized x y gc))
  (onF:evalContact (ubu (∑ e,cC (fc e)*ucS e.1) z) P=0)
  (miss:P.eval x≠y.eval z):
  ((Polynomial.X:K[X])-C x)^(2*b)∣evalContact (ubu (∑ e,cC (gc e)*ucS e.1) z) P:=by
 let ev:=evAt x y z P
 have hw:ev locW=P-C (y.eval z)-(Polynomial.X-C x)*P.derivative:=by
  change evalLocal x (y.eval z) P (evalZLocal locW z)=_
  rw[uAuO,uAd2]
 have he:ev (Polynomial.X:(Fibre K)[X])=(Polynomial.X-C x)^2:=by
  change evalLocal x (y.eval z) P (evalZLocal locT z)=_
  rw[uAuN,uAd1]
 have hunit:IsCoprime ((Polynomial.X:K[X])-C x) (ev locW):=by
  apply (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
  intro hd
  have hz:=dvd_iff_isRoot.mp hd
  change (ev locW).eval x=0 at hz
  rw[hw] at hz
  exact miss (by simpa [sub_eq_zero] using hz)
 have hpow:ev (C ((Polynomial.X:Fibre K)^h))=(ev locW)^h:=by
  calc
   _=ev ((C (Polynomial.X:Fibre K))^h):=congrArg ev (map_pow _ _ _)
   _=_:=map_pow ev _ _
 rw[←uATJ x y z P gc]
 exact miss_dvd ev _ _ _ ((Polynomial.X:Fibre K)^h) L hF b rows
  ((uATJ x y z P fc).trans onF) he (hpow ▸ hunit.pow_right)
end ProximityPrize.SubmissionBinaryLower.u9N
namespace ProximityPrize.SubmissionBinaryLower.urK
open Polynomial ubi ubw ucq ucz
open u9N ul7 BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {K I:Type*} [Field K] [CharP K 2] [Fintype I] [DecidableEq I]
theorem uzR (w W:ℕ) (G:ContactPoly (Polynomial K)) (hw:wdeg w G≤ W) (z:K):
  wdeg w (ubu G z)≤ W:=by
 rw[ug4] at hw ⊢
 intro k j i hn
 apply hw k j i
 intro h
 apply hn
 simp[ubu,coeff_map,h]
theorem fitted {w W WF s d:ℕ} (x:K) (y:K[X]) (z:K) (P:K[X])
  (fc:KerDIdx w WF d→K[X]) (gc:KerDIdx w W s→K[X]) (V:LocalPoly (Polynomial K))
  (m:ℕ) (hc:twOrdGE (localized x y gc-localized x y fc*V) m)
  (onF:evalContact (ubu (∑ e,cC (fc e)*ucS e.1) z) P=0) (fit:P.eval x=y.eval z):
  (Polynomial.X-C x)^(2*m)∣evalContact (ubu (∑ e,cC (gc e)*ucS e.1) z) P:=by
 have h:=uAHO x (y.eval z) P fit (u9B hc z)
 change (Polynomial.X-C x)^(2*m)∣evAt x y z P (localized x y gc-localized x y fc*V) at h
 rwa [map_sub,map_mul,uATJ,uATJ,onF,zero_mul,sub_zero] at h
end ProximityPrize.SubmissionBinaryLower.urK
namespace ProximityPrize.SubmissionBinaryLower.ueP
open Polynomial ubi ubw ucq
open ucK uck ucz ubo ujb
open ul7 ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I]
local notation (priority := high) "X" => Polynomial.X
theorem uAYC (x:I↪K) (Q:K[X]) (n:I→ℕ)
  (root: ∀ i,(X-C (x i))^(n i)∣Q) (load:Q.natDegree<∑ i,n i):Q=0:=by
 have dv:(∏ i:I,(X-C (x i))^(n i))∣Q:=by
  apply Finset.prod_dvd_of_coprime
  ·intro i _ j _ ne
   apply IsCoprime.pow
   exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr (fun e=> ne (x.injective e))))
  ·exact fun i _=> root i
 by_contra q
 have d:=natDegree_le_of_dvd dv q
 rw[natDegree_prod _ _ (fun i _=> pow_ne_zero _ (X_sub_C_ne_zero _))] at d
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one] at d
 omega
end ProximityPrize.SubmissionBinaryLower.ueP
end
end
