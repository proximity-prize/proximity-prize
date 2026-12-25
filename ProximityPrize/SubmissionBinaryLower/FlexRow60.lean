import ProximityPrize.SubmissionBinaryLower.FourthPoleSweep48
set_option linter.all false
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
 if k<10776 then
  (24231740000+532114800*d-1048575*k-2065700*(15776-k))/2+1
 else
  (24330000000+532114800*d-1048575*k-2094152*(15776-k))/2+1
def charge (d k:ℕ):ℤ:=(5250-free 2200 1050 k:ℕ)*(height d k:ℤ)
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
   (4:ℤ)*(5250-free 2200 1050 k:ℕ)≤ a*k+b∧2*(height d k:ℤ)≤ c*k+e):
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
  ∑ k∈Finset.range 22338,charge d k≤146505400209579688+21842481110625000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 4600,charge d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:5250-free 2200 1050 k=0:=by unfold free;omega
  simp[charge,e]
 let e:ℤ:=24330000002+532114800*(d:ℤ)
 let f:ℤ:=e-2094152*15776
 let g:ℤ:=24231740002+532114800*(d:ℤ)-2065700*15776
 have t1:=chunk d 4600 8800 5 (-23000) 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t2:=chunk d 8800 10776 0 21000 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t4:=chunk d 10776 15776 0 21000 1045577 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,f];split_ifs<;>omega)
 have t3:=chunk d 15776 22338 0 21000 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];split_ifs<;>omega)
 rw[←Finset.sum_range_add_sum_Ico (charge d) (show 15776≤22338 by decide),
  ←Finset.sum_range_add_sum_Ico (charge d) (show 10776≤15776 by decide),
  ←Finset.sum_range_add_sum_Ico (charge d) (show 8800≤10776 by decide),
  ←Finset.sum_range_add_sum_Ico (charge d) (show 4600≤8800 by decide),z]
 unfold ant at t1 t2 t3 t4
 dsimp[e,f,g] at t1 t2 t3 t4
 linarith only[t1,t2,t3,t4]
end
section
abbrev Rows (q d:ℕ):=rows 2200 1050 22337 q (height d)
theorem price (q d:ℕ) (lo:36≤ d):
  (2:ℤ)*Fintype.card (Rows q d)≤ q*(293010800419159376+43684962221250000*(d:ℤ)):=by
 have E:Fintype.card (Rows q d)=(∑ k∈Finset.range 22338,(5250-free 2200 1050 k)*height d k)*q:=by
  unfold Rows rows
  rw[Fintype.card_sigma,←Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,←mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (total d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold charge at h
 linarith only[h]
/-- For the low cost range we truncate at 1508. The free rows then
    stop at 2768, so the first affine segment must start earlier. -/
def chargeWide64 (d k:ℕ):ℤ:=(7540-free 2200 1508 k:ℕ)*(height d k:ℤ)
theorem chunkWide64 (d i j:ℕ) (a b c e:ℤ) (ij:i≤ j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(7540-free 2200 1508 k:ℕ)≤ a*k+b∧2*(height d k:ℤ)≤ c*k+e):
  48*(∑k∈Finset.Ico i j,chargeWide64 d k)≤ ant a b c e j-ant a b c e i:=by
 rw[←Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold chargeWide64
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem totalWide64 (d:ℕ) (lo:36≤ d):
  ∑ k∈Finset.range 22338,chargeWide64 d k≤200480959618168515+33207526028586000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 2768,chargeWide64 d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:7540-free 2200 1508 k=0:=by unfold free;omega
  simp[chargeWide64,e]
 let e:ℤ:=24330000002+532114800*(d:ℤ)
 let f:ℤ:=e-2094152*15776
 let g:ℤ:=24231740002+532114800*(d:ℤ)-2065700*15776
 have t1:=chunkWide64 d 2768 8800 5 (-13840) 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t2:=chunkWide64 d 8800 10776 0 30160 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t4:=chunkWide64 d 10776 15776 0 30160 1045577 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,f];split_ifs<;>omega)
 have t3:=chunkWide64 d 15776 22338 0 30160 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];split_ifs<;>omega)
 rw[←Finset.sum_range_add_sum_Ico (chargeWide64 d) (show 15776≤22338 by decide),
  ←Finset.sum_range_add_sum_Ico (chargeWide64 d) (show 10776≤15776 by decide),
  ←Finset.sum_range_add_sum_Ico (chargeWide64 d) (show 8800≤10776 by decide),
  ←Finset.sum_range_add_sum_Ico (chargeWide64 d) (show 2768≤8800 by decide),z]
 unfold ant at t1 t2 t3 t4
 dsimp[e,f,g] at t1 t2 t3 t4
 linarith only[t1,t2,t3,t4]
end
section
abbrev RowsWide64 (q d:ℕ):=rows 2200 1508 22337 q (height d)
theorem priceWide64 (q d:ℕ) (lo:36≤ d):
  (2:ℤ)*Fintype.card (RowsWide64 q d)≤ q*(400961919236337030+66415052057172000*(d:ℤ)):=by
 have E:Fintype.card (RowsWide64 q d)=(∑ k∈Finset.range 22338,(7540-free 2200 1508 k)*height d k)*q:=by
  unfold RowsWide64 rows
  rw[Fintype.card_sigma,←Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,←mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (totalWide64 d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold chargeWide64 at h
 linarith only[h]
def charged53 (lite:Bool) (d:ℕ):ℕ:=
 if lite then d else if d=0 then 0 else d
def factor53 (lite:Bool):ℕ:=if lite then 1050 else 1508
end
section
theorem costRows60 (lite:Bool) (q d:ℕ) (lo:36≤d):
  (2:ℤ)*Fintype.card (rows 2200 (factor53 lite) 22337 q (height (d+1)))≤
   q*(467376971293509030+66415052057172000*(charged53 lite d:ℤ)):=by
 cases lite
 ·apply (priceWide64 q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[charged53,Bool.false_eq_true,if_false,if_neg (show d≠0 by omega)]
  omega
 ·apply (price q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[charged53,if_true]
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
theorem forcePad60 (a:ℕ) (al:a≤1508) [Fintype K] {ι:Type} {q d:ℕ} (g:Graph K q d)
  (w W j h:ℕ) (B:K→ℕ) (A:K[X]) (x:ι↪K) (y:ι→ K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree≤ q)
  (lo:36≤ d) (hi:d≤7100) (nz:A≠0) (ad:A.natDegree≤350188)
  (sz:100000000000≤ g.S.card) (room:1000000000000000≤ Fintype.card K)
  (hd:W+15776*2097152≤24522000000+443000000+15776*13000+15776*U.card)
  (hm:W+5000*2097152≤24200000000+380000000+5000*13000+5000*U.card)
  (low:1940000≤ U.card) (hiU:U.card≤2097152) (wc:W≤24330000000+75000000)
  (hw:w=1048575) (jh:j=22337) (hh:h=15738)
  (F:ContactPoly (Polynomial K)) (P:K→ K[X]) (t:K[X])
  (fd:F.natDegree≤1) (df:contactDeriv F=0)
  (pa:g.Passage A F x P t a B)
  (top:ℕ) (tt:top≤532092400*q):
  Travel (rows 2200 a 22337 q (height (d+1))) F x y U g.S P t 2200 j w W top h B:=by
 subst j w h
 refine g.travel 532114800 2200 a 22337 1048575 W top 15738 B A (height (d+1)) x y U yd
  ?_ nz ?_ ?_ (by omega) ?_ F P t fd df (by decide) (by omega) pa
 ·omega
 ·intro k hk
  have hc:=Nat.mul_le_mul (show 15738-k≤15776 by omega) hiU
  unfold height
  split_ifs<;>omega
 ·have:=Nat.mul_le_mul_right d sz
  omega
 intro k hk
 have n:=Nat.mul_le_mul_left (15776-k) low
 -- The charged rows keep their original envelope. The new local order
 -- loses at most 38 per point, covered by the extra interpolation layer.
 have loss : (15776-k)*U.card ≤ (15738-k)*U.card+79691776 := by
  have t := Nat.mul_le_mul_right U.card (show 15776-k≤15738-k+38 by omega)
  rw [Nat.add_mul] at t
  omega
 unfold height
 split
 ·have e:=padAffine60 (15776-k) 5000 15776 U.card 2065700 W (24231740000+443000000)
   (by omega) (by omega) (by linarith only[hm]) (by linarith only[hd])
  rw[mul_comm _ 2065700] at e
  omega
 ·have e:=padAffine60 (15776-k) 0 5000 U.card 2094152 W (24330000000+380000000)
   (by omega) (by omega) (by simp only[zero_mul,zero_add,add_zero];clear * - wc;omega) (by linarith only[hm])
  rw[mul_comm _ 2094152] at e
  omega
