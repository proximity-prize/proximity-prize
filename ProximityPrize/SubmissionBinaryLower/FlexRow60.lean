import ProximityPrize.SubmissionBinaryLower.FourthPoleSweep48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
open B6402MissedFibres B6402LocatorDivision BCHKSSubstitutionVanish Tangent47
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {F:ContactPoly (Polynomial K)} {x:ι↪K} {y:ι→ K[X]} {k:ι→ℕ} {U:Finset ι}
  {S:Finset K} {P:K→ K[X]} {t:K[X]} {H:ℕ}
def bill (k m s d b:ℕ) (u:Prop) [Decidable u]:ℕ :=
 if k=0 then d else if u then s+2*b else resultantOrder m k s
def fitted (k m d b:ℕ) (u:Prop) [Decidable u]:ℕ :=
 if k=0 then d else if u then b else m
namespace FixedData
variable (p:FixedData F x y k U S P t H)
include p
theorem line (s d b:ℕ) (G:ContactPoly (Polynomial K))
  (fp:FixedPrize F G x y k U S P t s d b)
  (i:ι) (m:ℕ)
  (u:k i=0→ Tangent47.fibre F (x i) (y i) 1≠0)
  (ordinary:OrdGE (F.resultant G 1 s) (x i) (y i) (resultantOrder m (k i) s)) :
  OrdGE (F.resultant G 1 s) (x i) (y i) (bill (k i) m s d b (i∈U)):=by
 by_cases hk:k i=0
 ·rw[bill,ite_eq_left hk]
  exact fp.1 i hk (u hk)
 rw[bill,ite_eq_right hk]
 split
 ·exact fp.2.1 i (by assumption)
 ·exact ordinary
set_option maxHeartbeats 1300000 in
theorem vanish (s d b W:ℕ) (bonus:K→ℕ) (G:ContactPoly (Polynomial K))
  (fp:FixedPrize F G x y k U S P t s d b) (mv:Moved x S P t bonus F G)
  (z:K) (hz:z∈S) (onF:evalContact (evalZContact F z) (P z)=0)
  (A:Finset ι) (m r:ι→ℕ)
  (agree:∀i,i∈A↔(P z).eval (x i)=(y i).eval z)
  (unitfit:∀i,k i=0 → i∈A → (Tangent47.fibre F (x i) (y i) 1).eval z≠0)
  (miss:∀i,k i=0 → r i=0)
  (ordinary:∀i,(X-C (x i))^(if i∈A then 2*m i else 2*r i)∣evalContact (evalZContact G z) (P z))
  (deg:(evalContact (evalZContact G z) (P z)).natDegree≤ W)
  (load:W<(∑i,if i∈A then 2*fitted (k i) (m i) d b (i∈U) else 2*r i)+4*s*t.natDegree+bonus z) :
  evalContact (evalZContact G z) (P z)=0:=by
 obtain ⟨R,rn,rd,ct,cx,rs⟩:=mv z hz onF
 obtain ⟨V,ve,v0,v1⟩:=fp.2.2 z hz onF
 rw[ve] at rs deg ⊢
 obtain ⟨L,le⟩:=ct.pow_right.dvd_of_dvd_mul_left rs
 rw[le] at deg v0 v1 ⊢
 by_cases ln:L=0
 ·simp[ln]
 rw[natDegree_mul (pow_ne_zero _ p.tm.ne_zero) (mul_ne_zero rn ln),
  natDegree_mul rn ln,natDegree_pow] at deg
 let n (i:ι):=if i∈A then 2*fitted (k i) (m i) d b (i∈U) else 2*r i
 have div (i:ι):(X-C (x i))^(n i)∣L:=by
  refine (cx i).pow_left.dvd_of_dvd_mul_left ?_
  by_cases hk:k i=0
  ·by_cases hi:i∈A
   ·simp only[n,hi,ite_true,fitted,hk]
    exact v0 i hk ((agree i).mp hi) (unitfit i hk hi)
   simp[n,hi,miss i hk]
  by_cases hi:i∈U
  ·have h: i∈A:=(agree i).mpr (p.force i hi z hz)
   simp only[n,h,ite_true,fitted,hk,ite_false,hi]
   exact v1 i hi
  refine IsCoprime.dvd_of_dvd_mul_left (y:=t^(4*s)) (p.free i hk hi).pow ?_
  specialize ordinary i
  rw[ve,le] at ordinary
  simpa only [n,fitted,hk,hi,ite_false] using ordinary
 change W<(∑i,n i)+_+_ at load
 exact False.elim (ln (B6407MixedRegular.zero_of_root_orders x L n div (by omega)))
end FixedData
end
end
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Count
section
def height (d k:ℕ):ℕ:=
 if k<10392 then
  (23571240000+412112000*d-1048575*k-2074800*(15392-k))/2+1
 else
  (23620000000+412112000*d-1048575*k-2084552*(15392-k))/2+1
def charge (d k:ℕ):ℤ:=(6640-free 2072 1328 k:ℕ)*(height d k:ℤ)
def ant (a b c e:ℤ) (k:ℕ):ℤ:=
 let n:ℤ:=k
 a*c*(n-1)*n*(2*n-1)+3*(a*e+b*c)*n*(n-1)+6*b*e*n
theorem delta (a b c e:ℤ) (k:ℕ):
  ant a b c e (k+1)-ant a b c e k=6*(a*k+b)*(c*k+e):=by
 dsimp only[ant]
 push_cast
 ring
theorem chunk (d i j:ℕ) (a b c e:ℤ) (ij:i≤ j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(6640-free 2072 1328 k:ℕ)≤ a*k+b∧2*(height d k:ℤ)≤ c*k+e):
  48*(∑k∈Finset.Ico i j,charge d k)≤ ant a b c e j-ant a b c e i:=by
 rw[←Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold charge
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem total (d:ℕ) (lo:36≤ d):
  ∑ k∈Finset.range 21826,charge d k≤162660560572820340+22156138431040000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 2976,charge d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:6640-free 2072 1328 k=0:=by unfold free;omega
  simp[charge,e]
 let e:ℤ:=23620000002+412112000*(d:ℤ)
 let f:ℤ:=e-2084552*15392
 let g:ℤ:=23571240002+412112000*(d:ℤ)-2074800*15392
 have t1:=chunk d 2976 8288 5 (-14880) 1026225 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t2:=chunk d 8288 10392 0 26560 1026225 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t4:=chunk d 10392 15392 0 26560 1035977 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,f];split_ifs<;>omega)
 have t3:=chunk d 15392 21826 0 26560 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];split_ifs<;>omega)
 rw[←Finset.sum_range_add_sum_Ico (charge d) (show 15392≤21826 by decide),
  ←Finset.sum_range_add_sum_Ico (charge d) (show 10392≤15392 by decide),
  ←Finset.sum_range_add_sum_Ico (charge d) (show 8288≤10392 by decide),
  ←Finset.sum_range_add_sum_Ico (charge d) (show 2976≤8288 by decide),z]
 unfold ant at t1 t2 t3 t4
 dsimp[e,f,g] at t1 t2 t3 t4
 linarith only[t1,t2,t3,t4]
def charge53 (d k:ℕ):ℤ:=(4000-free 2072 800 k:ℕ)*(height d k:ℤ)
theorem chunk53 (d i j:ℕ) (a b c e:ℤ) (ij:i≤ j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(4000-free 2072 800 k:ℕ)≤ a*k+b∧2*(height d k:ℤ)≤ c*k+e):
  48*(∑k∈Finset.Ico i j,charge53 d k)≤ ant a b c e j-ant a b c e i:=by
 rw[←Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold charge53
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem total53 (d:ℕ) (lo:36≤ d):
  ∑ k∈Finset.range 21826,charge53 d k≤103839524671875000+12476690800000000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 5088,charge53 d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:4000-free 2072 800 k=0:=by unfold free;omega
  simp[charge53,e]
 let e:ℤ:=23620000002+412112000*(d:ℤ)
 let f:ℤ:=e-2084552*15392
 let g:ℤ:=23571240002+412112000*(d:ℤ)-2074800*15392
 have t1:=chunk53 d 5088 8288 5 (-25440) 1026225 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t2:=chunk53 d 8288 10392 0 16000 1026225 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t4:=chunk53 d 10392 15392 0 16000 1035977 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,f];split_ifs<;>omega)
 have t3:=chunk53 d 15392 21826 0 16000 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];split_ifs<;>omega)
 rw[←Finset.sum_range_add_sum_Ico (charge53 d) (show 15392≤21826 by decide),
  ←Finset.sum_range_add_sum_Ico (charge53 d) (show 10392≤15392 by decide),
  ←Finset.sum_range_add_sum_Ico (charge53 d) (show 8288≤10392 by decide),
  ←Finset.sum_range_add_sum_Ico (charge53 d) (show 5088≤8288 by decide),z]
 unfold ant at t1 t2 t3 t4
 dsimp[e,f,g] at t1 t2 t3 t4
 linarith only[t1,t2,t3,t4]
end
section
abbrev Rows (q d:ℕ):=rows 2072 1328 21825 q (height d)
theorem price (q d:ℕ) (lo:36≤ d):
  (2:ℤ)*Fintype.card (Rows q d)≤ q*(325321121145640680+44312276862080000*(d:ℤ)):=by
 have E:Fintype.card (Rows q d)=(∑ k∈Finset.range 21826,(6640-free 2072 1328 k)*height d k)*q:=by
  unfold Rows rows
  rw[Fintype.card_sigma,←Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,←mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (total d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold charge at h
 linarith only[h]
abbrev Rows53 (q d:ℕ):=rows 2072 800 21825 q (height d)
theorem price53 (q d:ℕ) (lo:36≤ d):
  (2:ℤ)*Fintype.card (Rows53 q d)≤ q*(207679049343750000+24953381600000000*(d:ℤ)):=by
 have E:Fintype.card (Rows53 q d)=(∑ k∈Finset.range 21826,(4000-free 2072 800 k)*height d k)*q:=by
  unfold Rows53 rows
  rw[Fintype.card_sigma,←Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,←mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (total53 d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold charge53 at h
 linarith only[h]
def charged53 (lite:Bool) (d:ℕ):ℕ:=if lite then (564*d+999)/1000 else d
def factor53 (lite:Bool):ℕ:=if lite then 800 else 1328
end
section
theorem costRows60 (lite:Bool) (q d:ℕ) (lo:36≤d):
  (2:ℤ)*Fintype.card (rows 2072 (factor53 lite) 21825 q (height (d+1)))≤
   q*(369633398007720680+44312276862080000*(charged53 lite d:ℤ)):=by
 cases lite
 ·apply (price q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[charged53,Bool.false_eq_true,↓reduceIte]
  omega
 apply (price53 q (d+1) (by omega)).trans
 apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
 simp only[charged53,ite_true]
 omega
private theorem padAffine60 (x a b u m W C:ℕ) (ax:a≤x) (xb:x≤b)
  (ha:a*m+W≤C+a*u) (hb:b*m+W≤C+b*u):
  x*m+W≤C+x*u:=by
 rcases le_total m u with h|h
 ·have hh:=Nat.mul_le_mul_left (x-a) h
  rw[Nat.sub_mul,Nat.sub_mul] at hh
  have hm:=Nat.mul_le_mul_right m ax
  have hu:=Nat.mul_le_mul_right u ax
  omega
 ·have hh:=Nat.mul_le_mul_left (b-x) h
  rw[Nat.sub_mul,Nat.sub_mul] at hh
  have hm:=Nat.mul_le_mul_right m xb
  have hu:=Nat.mul_le_mul_right u xb
  omega
theorem forcePad60 (a:ℕ) (al:a≤1328) [Fintype K] {ι:Type} {q d:ℕ} (g:Graph K q d)
  (w W j h:ℕ) (B:K→ℕ) (A:K[X]) (x:ι↪K) (y:ι→ K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree≤ q)
  (lo:36≤ d) (hi:d≤5020) (nz:A≠0) (ad:A.natDegree≤335517)
  (sz:100000000000≤ g.S.card) (room:1000000000000000≤ Fintype.card K)
  (hd:W+15392*2097152≤23715000000+380000000+15392*13000+15392*U.card)
  (hm:W+5000*2097152≤23618000000+380000000+5000*13000+5000*U.card)
  (low:1970000≤ U.card) (hiU:U.card≤2097152) (wc:W≤23620000000+130000000)
  (hw:w=1048575) (jh:j=21825) (hh:h=15392)
  (F:ContactPoly (Polynomial K)) (P:K→ K[X]) (t:K[X])
  (fd:F.natDegree≤1) (df:contactDeriv F=0)
  (pa:g.Passage A F x P t a B)
  (top:ℕ) (tt:top≤412087024*q):
  Travel (rows 2072 a 21825 q (height (d+1))) F x y U g.S P t 2072 j w W top h B:=by
 subst j w h
 refine g.travel 412112000 2072 a 21825 1048575 W top 15392 B A (height (d+1)) x y U yd
  ?_ nz ?_ ?_ (by omega) ?_ F P t fd df (by decide) (by omega) pa
 ·omega
 ·intro k hk
  have hc:=Nat.mul_le_mul (show 15392-k≤15392 by omega) hiU
  unfold height
  split_ifs<;>omega
 ·have:=Nat.mul_le_mul_right d sz
  omega
 intro k hk
 have n:=Nat.mul_le_mul_left (15392-k) low
 unfold height
 split
 ·have e:=padAffine60 (15392-k) 5000 15392 U.card 2074800 W (23571240000+380000000)
   (by omega) (by omega) (by linarith only[hm]) (by linarith only[hd])
  rw[mul_comm _ 2074800] at e
  omega
 ·have e:=padAffine60 (15392-k) 0 5000 U.card 2084552 W (23620000000+380000000)
   (by omega) (by omega) (by simp only[zero_mul,zero_add,add_zero];clear * - wc;omega) (by linarith only[hm])
  rw[mul_comm _ 2084552] at e
  omega
