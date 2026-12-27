import ProximityPrize.SubmissionBinaryLower.FourthNatSites48
set_option Elab.async false

set_option linter.all false
section UnitRowShape68
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Count68
section
def height (d k:ℕ):ℕ:=
 -- In the wider graph the first price applies to columns from 2232 through 2399.
 if k<2400 then
  (21656740000+470114800*d-1048575*k-2065700*(13028-k))/2+1
 else if k<9028 then
  (21631740000+470114800*d-1048575*k-2065700*(13028-k))/2+1
 else
  (21730000000+470114800*d-1048575*k-2094152*(13028-k))/2+1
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
  ∑ k∈Finset.range 19590,charge d k≤157149768484471438+15906304875825000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 4600,charge d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:5250-free 2200 1050 k=0:=by unfold free;omega
  simp[charge,e]
 let e:ℤ:=21730000002+470114800*(d:ℤ)
 let f:ℤ:=e-2094152*13028
 let g0:ℤ:=21656740002+470114800*(d:ℤ)-2065700*13028
 let g:ℤ:=21631740002+470114800*(d:ℤ)-2065700*13028
 have t1:=chunk d 4600 8800 5 (-23000) 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t2:=chunk d 8800 9028 0 21000 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t4:=chunk d 9028 13028 0 21000 1045577 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,f];split_ifs<;>omega)
 have t3:=chunk d 13028 19590 0 21000 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];split_ifs<;>omega)
 rw[←Finset.sum_range_add_sum_Ico (charge d) (show 13028≤19590 by decide),
  ←Finset.sum_range_add_sum_Ico (charge d) (show 9028≤13028 by decide),
  ←Finset.sum_range_add_sum_Ico (charge d) (show 8800≤9028 by decide),
  ←Finset.sum_range_add_sum_Ico (charge d) (show 4600≤8800 by decide),z]
 unfold ant at t1 t2 t3 t4
 dsimp[e,f,g] at t1 t2 t3 t4
 linarith only[t1,t2,t3,t4]
end
section
abbrev Rows (q d:ℕ):=rows 2200 1050 19589 q (height d)
theorem price (q d:ℕ) (lo:36≤ d):
  (2:ℤ)*Fintype.card (Rows q d)≤ q*(314299536968942876+31812609751650000*(d:ℤ)):=by
 have E:Fintype.card (Rows q d)=(∑ k∈Finset.range 19590,(5250-free 2200 1050 k)*height d k)*q:=by
  unfold Rows rows
  rw[Fintype.card_sigma,←Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,←mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (total d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold charge at h
 linarith only[h]
/-- Charge only rows above the cutoff for the wide graph. -/
def chargeWide64 (d k:ℕ):ℤ:=(8210-free 2200 1642 k:ℕ)*(height d k:ℤ)
theorem chunkWide64 (d i j:ℕ) (a b c e:ℤ) (ij:i≤ j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(8210-free 2200 1642 k:ℕ)≤ a*k+b∧2*(height d k:ℤ)≤ c*k+e):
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
  ∑ k∈Finset.range 19590,chargeWide64 d k≤245848270825613498+27159339418169000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 2232,chargeWide64 d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:8210-free 2200 1642 k=0:=by unfold free;omega
  simp[chargeWide64,e]
 let e:ℤ:=21730000002+470114800*(d:ℤ)
 let f:ℤ:=e-2094152*13028
 let g0:ℤ:=21656740002+470114800*(d:ℤ)-2065700*13028
 let g:ℤ:=21631740002+470114800*(d:ℤ)-2065700*13028
 have t0:=chunkWide64 d 2232 2400 5 (-11160) 1017125 g0 (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g0];split_ifs<;>omega)
 have t1:=chunkWide64 d 2400 8800 5 (-11160) 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t2:=chunkWide64 d 8800 9028 0 32840 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t4:=chunkWide64 d 9028 13028 0 32840 1045577 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,f];split_ifs<;>omega)
 have t3:=chunkWide64 d 13028 19590 0 32840 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];split_ifs<;>omega)
 rw[←Finset.sum_range_add_sum_Ico (chargeWide64 d) (show 13028≤19590 by decide),
  ←Finset.sum_range_add_sum_Ico (chargeWide64 d) (show 9028≤13028 by decide),
  ←Finset.sum_range_add_sum_Ico (chargeWide64 d) (show 8800≤9028 by decide),
  ←Finset.sum_range_add_sum_Ico (chargeWide64 d) (show 2400≤8800 by decide),
  ←Finset.sum_range_add_sum_Ico (chargeWide64 d) (show 2232≤2400 by decide),z]
 unfold ant at t0 t1 t2 t3 t4
 dsimp[e,f,g,g0] at t0 t1 t2 t3 t4
 linarith only[t0,t1,t2,t3,t4]
end
section
abbrev RowsWide64 (q d:ℕ):=rows 2200 1642 19589 q (height d)
theorem priceWide64 (q d:ℕ) (lo:36≤ d):
  (2:ℤ)*Fintype.card (RowsWide64 q d)≤ q*(491696541651226996+54318678836338000*(d:ℤ)):=by
 have E:Fintype.card (RowsWide64 q d)=(∑ k∈Finset.range 19590,(8210-free 2200 1642 k)*height d k)*q:=by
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
def factor53 (lite:Bool):ℕ:=if lite then 1050 else 1642
end
section
theorem costRows60 (lite:Bool) (q d:ℕ) (lo:36≤d):
  (2:ℤ)*Fintype.card (rows 2200 (factor53 lite) 19589 q (height (d+1)))≤
   q*(546015220487564996+54318678836338000*(charged53 lite d:ℤ)):=by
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
theorem forcePad60 (a:ℕ) (al:a≤1642) [Fintype K] {ι:Type} {q d:ℕ} (g:Graph K q d)
  (w W j h:ℕ) (B:K→ℕ) (A:K[X]) (x:ι↪K) (y:ι→ K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree≤ q)
  (lo:36≤ d) (hi:d≤9030) (nz:A≠0) (ad:A.natDegree≤364176)
  (sz:100000000000≤ g.S.card) (room:1000000000000000≤ Fintype.card K)
  (hd:W+13028*2097152≤21840000000+385000000+13028*13000+13028*U.card)
  (hm:W+4000*2097152≤21600000000+380000000+4000*13000+4000*U.card)
  (low:1940000≤ U.card) (hiU:U.card≤2097152) (wc:W≤21730000000+75000000)
  (hw:w=1048575) (jh:j=19589) (hh:h=12990)
  (F:ContactPoly (Polynomial K)) (P:K→ K[X]) (t:K[X])
  (fd:F.natDegree≤1) (df:contactDeriv F=0)
  (pa:g.Passage A F x P t a B)
  (top:ℕ) (tt:top≤470092400*q):
  Travel (rows 2200 a 19589 q (height (d+1))) F x y U g.S P t 2200 j w W top h B:=by
 subst j w h
 refine g.travel 470114800 2200 a 19589 1048575 W top 12990 B A (height (d+1)) x y U yd
  ?_ nz ?_ ?_ (by omega) ?_ F P t fd df (by decide) (by omega) pa
 ·omega
 ·intro k hk
  have hc:=Nat.mul_le_mul (show 12990-k≤13028 by omega) hiU
  unfold height
  split_ifs<;>omega
 ·have:=Nat.mul_le_mul_right d sz
  omega
 intro k hk
 have n:=Nat.mul_le_mul_left (13028-k) low
 -- The charged rows keep their original envelope. The new local order
 -- loses at most 38 per point, covered by the extra interpolation layer.
 have loss : (13028-k)*U.card ≤ (12990-k)*U.card+79691776 := by
  have t := Nat.mul_le_mul_right U.card (show 13028-k≤12990-k+38 by omega)
  rw [Nat.add_mul] at t
  omega
 unfold height
 split
 ·have e:=padAffine60 (13028-k) 4000 13028 U.card 2065700 W (21631740000+385000000)
   (by omega) (by omega) (by linarith only[hm]) (by linarith only[hd])
  rw[mul_comm _ 2065700] at e
  omega
 -- Above this first piece, the remaining interpolation depth is at most 10628.
 split
 ·have e:=padAffine60 (13028-k) 4000 10628 U.card 2065700 W (21631740000+385000000)
   (by omega) (by omega) (by linarith only[hm]) (by linarith only[hm,hd])
  rw[mul_comm _ 2065700] at e
  omega
 ·have e:=padAffine60 (13028-k) 0 4000 U.card 2094152 W (21730000000+380000000)
   (by omega) (by omega) (by simp only[zero_mul,zero_add,add_zero];clear * - wc;omega) (by linarith only[hm])
  rw[mul_comm _ 2094152] at e
  omega
theorem forcePad71 (a:ℕ) (al:a≤1642) [Fintype K] {ι:Type} {q d:ℕ} (g:Graph K q d)
  (w W j h:ℕ) (B:K→ℕ) (A:K[X]) (x:ι↪K) (y:ι→ K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree≤ q)
  (lo:36≤ d) (hi:d≤9030) (nz:A≠0) (ad:A.natDegree≤364176)
  (sz:7000000000≤ g.S.card) (room:1000000000000000≤ Fintype.card K)
  (hd:W+13028*2097152≤21840000000+385000000+13028*13000+13028*U.card)
  (hm:W+4000*2097152≤21600000000+380000000+4000*13000+4000*U.card)
  (low:1940000≤ U.card) (hiU:U.card≤2097152) (wc:W≤21730000000+75000000)
  (hw:w=1048575) (jh:j=19589) (hh:h=12990)
  (F:ContactPoly (Polynomial K)) (P:K→ K[X]) (t:K[X])
  (fd:F.natDegree≤1) (df:contactDeriv F=0)
  (pa:g.Passage73 A F x P t a B)
  (top:ℕ) (tt:top≤470092400*q):
  Travel (rows 2200 a 19589 q (height (d+1)) ⊕ Graph.Tail73 q d) F x y U g.S P t 2200 j w W top h B:=by
 subst j w h
 refine g.travel73 470114800 2200 a 19589 1048575 W top 12990 B A (height (d+1)) x y U yd
  ?_ nz ?_ ?_ (by omega) ?_ F P t fd df (by decide) (by omega) pa rfl rfl (by omega) (by decide) lo sz
 ·omega
 ·intro k hk
  have hc:=Nat.mul_le_mul (show 12990-k≤13028 by omega) hiU
  unfold height
  split_ifs<;>omega
 ·have:=Nat.mul_le_mul_right d sz
  omega
 intro k hk
 have n:=Nat.mul_le_mul_left (13028-k) low
 -- The charged rows keep their original envelope. The new local order
 -- loses at most 38 per point, covered by the extra interpolation layer.
 have loss : (13028-k)*U.card ≤ (12990-k)*U.card+79691776 := by
  have t := Nat.mul_le_mul_right U.card (show 13028-k≤12990-k+38 by omega)
  rw [Nat.add_mul] at t
  omega
 unfold height
 split
 ·have e:=padAffine60 (13028-k) 4000 13028 U.card 2065700 W (21631740000+385000000)
   (by omega) (by omega) (by linarith only[hm]) (by linarith only[hd])
  rw[mul_comm _ 2065700] at e
  omega
 -- Above this first piece, the remaining interpolation depth is at most 10628.
 split
 ·have e:=padAffine60 (13028-k) 4000 10628 U.card 2065700 W (21631740000+385000000)
   (by omega) (by omega) (by linarith only[hm]) (by linarith only[hm,hd])
  rw[mul_comm _ 2065700] at e
  omega
 ·have e:=padAffine60 (13028-k) 0 4000 U.card 2094152 W (21730000000+380000000)
   (by omega) (by omega) (by simp only[zero_mul,zero_add,add_zero];clear * - wc;omega) (by linarith only[hm])
  rw[mul_comm _ 2094152] at e
  omega
end
end Count68
end
end
end ProximityPrize.SubmissionBinaryLower.Pole48
end UnitRowShape68

section UnitCountShape68
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
section
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Fixed
theorem block68 (f:ℕ→ℕ) (n k r a:ℕ) (size:8*n+k=8785) (bound:∀j∈Finset.range 19590,f j≤4400)
  (start:∀i<10805,f i=0)
  (mid:∀i<8*n,f (10805+i)=r*(i/8+1))
  (last:∀i< k,f (10805+(8*n+i))=a):
  (∑i∈Finset.range 19590,(4400-f i))+r*(4*n*(n+1))+k*a=19590*4400:=by
 have eq:(∑i∈Finset.range 19590,f i)=r*(4*n*(n+1))+k*a:=by
  rw[show 19590=10805+(8*n+k) by omega,Finset.sum_range_add,
   Finset.sum_eq_zero (s:=Finset.range 10805) (fun i hi=>start i (Finset.mem_range.mp hi)),
   zero_add,Finset.sum_range_add]
  congr 1
  ·rw[←batches50,Finset.mul_sum]
   exact Finset.sum_congr rfl (fun i hi=>mid i (Finset.mem_range.mp hi))
  calc
   _ = ∑_∈Finset.range k,a:=Finset.sum_congr rfl (fun i hi=>last i (Finset.mem_range.mp hi))
   _=_:=by simp
 rw[add_assoc,←eq,←Finset.sum_add_distrib]
 calc
  _ = ∑_∈Finset.range 19590,(4400:ℕ):=Finset.sum_congr rfl (fun j hj=>Nat.sub_add_cancel (bound j hj))
  _=_:=by simp
theorem prices68 (d l:ℕ) (le:l≤ d):
  Fintype.card (Price50 2200 10789 d l)=63012400*(d-l)+58587264*l:=by
 have lo:(∑i∈Finset.range 19590,(4400-lo50 2200 10789 i))=63012400:=by
  have:=block68 (lo50 2200 10789) 879 1753 5 4400 (by decide)
   (by intros;unfold lo50 unit50;omega)
   (by intros;unfold lo50 unit50;omega) (by intros;unfold lo50 unit50;omega)
   (by intros;unfold lo50 unit50;omega)
  exact (show ∀u:ℕ,u+5*(4*879*(879+1))+1753*4400=19590*4400→u=63012400 by intro u;omega) _ this
 have hi:(∑i∈Finset.range 19590,(4400-hi50 2200 10789 i))=58587264:=by
  have:=block68 (hi50 2200 10789) 628 3761 7 4400 (by decide)
   (by intros;unfold hi50 unit50;omega)
   (by intros;unfold hi50 unit50;omega) (by intros;unfold hi50 unit50;omega)
   (by intros;unfold hi50 unit50;omega)
  exact (show ∀u:ℕ,u+7*(4*628*(628+1))+3761*4400=19590*4400→u=58587264 by intro u;omega) _ this
 unfold Price50
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin]
 let f:=fun k:ℕ=>2*2200*d-debit50 2200 10789 k d l
 rw[Fin.sum_univ_eq_sum_range f,←lo,←hi,Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 unfold f debit50
 have E:lo50 2200 10789 i≤ hi50 2200 10789 i∧hi50 2200 10789 i≤4400:=by
  unfold lo50 hi50 unit50;omega
 apply Nat.sub_eq_of_eq_add
 rw[show 2*2200=4400 by decide]
 zify [le,E.1,E.2,E.1.trans E.2]
 ring
theorem col_count68 (d:ℕ):Fintype.card (Col50 2200 10789 d)=64670522*d:=by
 unfold Col50
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin,←Finset.sum_mul]
 apply congrArg (·*d)
 let f:=fun k:ℕ=>2*2200-steps50 2200 10789 k
 rw[Fin.sum_univ_eq_sum_range f]
 change (∑k∈Finset.range (10790+(7480+(3+1317))),f k)=_
 rw[Finset.sum_range_add,Finset.sum_range_add,Finset.sum_range_add]
 have first:(∑k∈Finset.range 10790,f k)=10790*4400:=by
  calc
   _ = ∑_∈Finset.range 10790,4400:=Finset.sum_congr rfl fun k hk=>by
    replace hk:=Finset.mem_range.mp hk
    unfold f steps50 bonus50;omega
   _=_:=by simp
 have mid3:(∑k∈Finset.range 3,f (10790+(7480+k)))=4:=by
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  unfold f steps50 bonus50;omega
 have last:(∑k∈Finset.range 1317,f (10790+(7480+(3+k))))=0:=by
  apply Finset.sum_eq_zero
  intro k hk
  unfold f steps50 bonus50;omega
 have rest:(∑k∈Finset.range 7480,(f (10790+k)+(k+1)/2+(k+1-2216)/8))=7480*4400:=by
  calc
   _ = ∑_∈Finset.range 7480,4400:=Finset.sum_congr rfl fun k hk=>by
    replace hk:=Finset.mem_range.mp hk
    unfold f steps50 bonus50;omega
   _=_:=by simp
 have ee:(∑k∈Finset.range 7480,(k+1-2216)/8)+3*658=4*658*658:=by
  rw[show 7480=2216+8*658 by decide,Finset.sum_range_add,Finset.sum_eq_zero (s:=Finset.range 2216)
   (by intro k hk;replace hk:=Finset.mem_range.mp hk;omega),zero_add]
  simp only[show ∀k,2216+k+1-2216=k+1 by intro k;omega]
  exact eights50 658
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib] at rest
 have tt:(∑k∈Finset.range 7480,(k+1)/2)=3740*3740:=twos50 3740
 omega
end Fixed
end
end
end ProximityPrize.SubmissionBinaryLower.Pole48
end UnitCountShape68

section UnitTollShape68
namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three interpolate)
open B6407GateOrdinary (count)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open Tangent47
namespace Motion68
section
def A48:ℕ:=1477060
noncomputable def gate2Weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (U:Finset I) (L:ℕ):ℕ:=
 7200*A48+382*(regular f).card+5580*L+1400*(three f).card+12322*(U).card-1
noncomputable def gate2Depth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (U:Finset I) (i:I):ℕ:=
 if f.k i=0 then 0
 else if f.k i=1 then (if i∈U then 0 else 3600)
 else if f.k i=2 then (if i∈regular f then 3791 else 3600)
 else 4300
noncomputable def gate2Miss {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 191 else 0
def gate2LocalCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2200:ℤ)*(T+1)-q*localMoment m 2200 -
  ((rankKerD (m-k) 2199:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2199)
def gate2GroupedCost (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ M:ℕ):ℤ:=
 (n₀:ℤ)*gate2LocalCost q T H 0 0 +
 (n₁:ℤ)*gate2LocalCost q T H 3600 1 +
 (nₑ:ℤ)*gate2LocalCost q T H 3600 2 +
 (nᵣ:ℤ)*gate2LocalCost q T H 3791 2 +
 (n₃:ℤ)*gate2LocalCost q T H 4300 3 +
 (M:ℤ)*(gate2LocalCost q T H 0 1-gate2LocalCost q T H 3600 1)
theorem gate2_local_cost_grouped {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (U:Finset I) (u1:∀i∈U,f.k i=1) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  let exc2:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
  (∑ i:I,gate2LocalCost q T H (gate2Depth f U i) (f.k i)) =
   gate2GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card (U).card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   gate2LocalCost q T H (gate2Depth f U i) (f.k i) =
   (if i∈s0 then gate2LocalCost q T H 0 0 else 0) +
   (if i∈s1 then gate2LocalCost q T H 3600 1 else 0) +
   (if i∈s2e then gate2LocalCost q T H 3600 2 else 0) +
   (if i∈s2r then gate2LocalCost q T H 3791 2 else 0) +
   (if i∈s3 then gate2LocalCost q T H 4300 3 else 0) +
   (if i∈U then gate2LocalCost q T H 0 1-gate2LocalCost q T H 3600 1 else 0):=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hj:i∈U
  ·have hki:=u1 i hj
   have nr:=notreg (by omega)
   simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth,hj]
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth,hj]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth,hj]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,gate2Depth,hj]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth,hj]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
end
section
theorem gate2_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (U:Finset I) (u1:∀i∈U,f.k i=1) (kcap: ∀ i,f.k i≤3) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5607050)
  (L:ℕ) (Az:Finset I) (low:L≤(Az.filter fun i=>f.k i=0).card) (many:A48≤ Az.card) (forced:three f ⊆ Az) (joint:U ⊆ Az)
  :
  gate2Weight f U L < ∑ i:I,if i∈Az then 2*Pole48.fitted (f.k i) (gate2Depth f U i) 6390 (9761) (i∈U) else 2*gate2Miss f i:=by
 have hsplit (i:I):
   ((if i∈Az then 2*Pole48.fitted (f.k i) (gate2Depth f U i) 6390 (9761) (i∈U) else 2*gate2Miss f i:ℕ):ℤ) =
    (if i∈regular f then (382:ℤ) else 0) +
    (if i∈three f then (1400:ℤ) else 0) +
    (if i∈Az then (7200:ℤ)+(if f.k i=0 then 5580 else 0) else 0) +
    (if i∈U then (12322:ℤ) else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hj:i∈U
  ·have hki:=u1 i hj
   have nr:=notreg (by omega)
   have hA:=joint hj
   simp[hA,nr,three,hki,gate2Depth,Pole48.fitted,hj]
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,gate2Depth,Pole48.fitted,hj]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,gate2Depth,Pole48.fitted,hj]
   ·by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,gate2Depth,Pole48.fitted,hj]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,gate2Depth,Pole48.fitted,hj]
  ·have n3:i ∉ three f:=fun h3=> hA (forced h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,gate2Miss,hj]
 have hsum:((∑ i:I,if i∈Az then 2*Pole48.fitted (f.k i) (gate2Depth f U i) 6390 (9761) (i∈U) else 2*gate2Miss f i:ℕ):ℤ) =
   382*((regular f).card:ℤ)+1400*((three f).card:ℤ)+7200*(Az.card:ℤ) +
   5580*((Az.filter fun i=> f.k i=0).card:ℤ)+12322*((U).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,← Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 apply Int.ofNat_lt.mp
 rw[hsum]
 unfold gate2Weight A48 at *
 omega
def Gate2Certificate (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤19589 ∧
  E.card≤2097152*(42*q) ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤470092400*q) ∧
  weightedSupportDegree Q wY≤24100000000 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3600:ℤ)*((Az z).card-(A48:ℤ))≤231900000)
def gateWitness (q:ℕ):CapWitness:=
 ⟨true,887,9887157537,156,143,428342,9101985921,(if q=1 then 18987046306 else 33424194195),0,0⟩
open B6407NativeLabelAssembly
theorem pay47 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (4282000000000000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (4281999999900000000*q):=
  SliceTicket.lineOrder Q 3600 19589 (470092400*q) 24100000000 231900000
   (gateWitness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> by
    have h:=deficit z (Finset.mem_sdiff.mp hz).1
    have ha:A48≤ B6407HybridP64.A:=by decide
    omega)
 refine ⟨E,1,fun _=> S \ E,fun _=> 4281999999900000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
end
section
private theorem g2_src_early:
  affineMoments 1048575 2200 10790 2201 =
   ![2423301,3554174800,0,3726817063822600,6150179859573245650,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_src_long:
  affineMoments 1048575 2200 10790 10789 =
   ![21321195,126286549530,0,132420896113372350,963745039771077940750,0,0,0]:=by
 apply extendPairReceipt 1048575 2200 10790 2201 4294 0 2200 0 2201 0 0 (by decide) _ _ g2_src_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_src_full:
  affineMoments 1048575 2200 10790 10790 =
   ![21323395,126310285330,0,132445784877438450,964013564646587093650,0,0,0]:=by
 rw[show (10790:ℕ)=10789+1 by decide,momentsNext,g2_src_long]
 decide +kernel
private theorem g2_src_moments:
  moments 1048575 2200 10790 =
   (21323395,126310285330,132445784877438450,964013564646587093650):=by
 rw[moments_eq_affineMoments,g2_src_full];rfl
private theorem g2_cof_early:
  affineMoments 1048575 2199 10785 2200 =
   ![2421100,3549332600,0,3721739656378700,6139009563196665650,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_cof_long:
  affineMoments 1048575 2199 10785 10784 =
   ![21301608,126112152428,0,132238027703124308,961968287848420486478,0,0,0]:=by
 apply extendPairReceipt 1048575 2199 10785 2200 4292 0 2199 0 2200 0 0 (by decide) _ _ g2_cof_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_cof_full:
  affineMoments 1048575 2199 10785 10785 =
   ![21303807,126135866444,0,132262893625034807,962236441950303307694,0,0,0]:=by
 rw[show (10785:ℕ)=10784+1 by decide,momentsNext,g2_cof_long]
 decide +kernel
private theorem g2_cof_moments:
  moments 1048575 2199 10785 =
   (21303807,126135866444,132262893625034807,962236441950303307694):=by
 rw[moments_eq_affineMoments,g2_cof_full];rfl
theorem gate2_src_linear_eq (W q T:ℕ) (h:1048575*10789≤ W) (r:q*10789≤ T+1):
  (linearDimension 1048575 W 2200 q T 10789 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*21323395-q*126310285330) -
    (((T:ℤ)+1)*132445784877438450-q*964013564646587093650):=by
 have ss:=dimension_eq_moments 1048575 W 2200 q T 10789 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[g2_src_moments] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
theorem gate2_cof_linear_eq (W WF q T H:ℕ) (hW:WF≤ W) (hT:H≤ T)
  (h:1048575*10784≤ W-WF) (r:q*10784≤ T-H+1):
  (linearDimension 1048575 (W-WF) 2199 q (T-H) 10784 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*21303807-q*126135866444) -
    (((T:ℤ)-H+1)*132262893625034807-q*962236441950303307694):=by
 have cs:=dimension_eq_moments 1048575 (W-WF) 2199 q (T-H) 10784 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[g2_cof_moments] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
end
section
def slot (q H n₀ M dt:ℕ):ℤ:=
 let T:=470000000*q
 (n₀:ℤ)*20419245*((T:ℤ)+14980*H+1)+
 (dt:ℤ)*64670522*((T:ℤ)+2200*H+1)+
 ((dt:ℤ)*1100^2+(M:ℤ)*(10861^2-1100^2))*((T:ℤ)+21789*H+1)
def graphBill (q o d:ℕ):ℤ:=
 (q:ℤ)*(if 2≤o then (981813220487564996+56595068720898000*d) else 546015220487564996*o+54318678836338000*d)
def gate2ExactMargin (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d:ℕ):ℤ:=
 let T:=470000000*q
 ((W+1)*(((T:ℤ)+1)*21323395-q*126310285330) -
  (((T:ℤ)+1)*132445784877438450-q*964013564646587093650)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*21303807-q*126135866444) -
  (((T:ℤ)-H+1)*132262893625034807-q*962236441950303307694)) -
 2*(gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ M +
  (nᵣ:ℤ)*(feeRows 3791 2200 191 10789:ℤ)*((T:ℤ)+2200*H+1) +
  slot q H n₀ M dt)-graphBill q o d
end
section
theorem local_0_2200:
  rankKerD 0 2200=0∧localMoment 0 2200=0:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_0_2199:
  rankKerD 0 2199=0∧localMoment 0 2199=0:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4569_2200:
  rankKerD 3600 2200=21585108100∧localMoment 3600 2200=69428241810650:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4568_2199:
  rankKerD 3599 2199=21564228100∧localMoment 3599 2199=69338360023150:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4567_2199:
  rankKerD 3598 2199=21550814999∧localMoment 3598 2199=69281394064652:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4765_2200:
  rankKerD 3791 2200=24229502336∧localMoment 3791 2200=80910975558910:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4763_2199:
  rankKerD 3789 2199=24192537145∧localMoment 3789 2199=80746492755790:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5669_2200:
  rankKerD 4300 2200=32060643450∧localMoment 4300 2200=117622352553750:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5666_2199:
  rankKerD 4297 2199=31999713047∧localMoment 4297 2199=117323716601958:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
variable {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
section
abbrev Data (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]):=
 Pole48.FixedData f.F BinaryIRSProfile.domain (linePow u₀ u₁ q) f.k U S P t (mixed q f.F)
theorem charge50 (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t)
  (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree≤ t.natDegree)
  {β:ℕ} (bl:β≤1) (tight:β=0→ p.tight=true):
  (Fintype.card (p.Charge 2200 10789 (470000000*q+2200*mixed q f.F) 6390 9761):ℤ)+
   (1-(β:ℤ))*(1658000*t.natDegree+4425000*U.card)*(470000000*q+2200*mixed q f.F+1)
   ≤ slot q (mixed q f.F) (count f.k 0) U.card t.natDegree:=by
 let H:=mixed q f.F
 let T:=470000000*q
 have le:p.E.natDegree≤ t.natDegree:=by omega
 have cap:(Fintype.card (Pole48.Fixed.DuoRows50 p.tight 2200 10789 t.natDegree p.E.natDegree):ℤ)+
   (1-(β:ℤ))*(1658000*t.natDegree+4425000*U.card)≤64670522*t.natDegree:=by
  rcases (show β=0∨β=1 by omega) with rfl|rfl
  ·rw[tight rfl]
   rw[show Fintype.card (Pole48.Fixed.DuoRows50 true 2200 10789 t.natDegree p.E.natDegree)=
    Fintype.card (Pole48.Fixed.Price50 2200 10789 t.natDegree p.E.natDegree) by rfl,
    Pole48.Fixed.prices68 _ _ le]
   omega
  cases p.tight with
  | false=>
   rw[show Fintype.card (Pole48.Fixed.DuoRows50 false 2200 10789 t.natDegree p.E.natDegree)=
    Fintype.card (Pole48.Fixed.Col50 2200 10789 t.natDegree) by rfl,
    Pole48.Fixed.col_count68]
   omega
  | true=>
   rw[show Fintype.card (Pole48.Fixed.DuoRows50 true 2200 10789 t.natDegree p.E.natDegree)=
    Fintype.card (Pole48.Fixed.Price50 2200 10789 t.natDegree p.E.natDegree) by rfl,
    Pole48.Fixed.prices68 _ _ le]
   omega
 have pc:=mul_le_mul_of_nonneg_right cap
  (show (0:ℤ)≤470000000*q+2200*mixed q f.F+1 by positivity)
 unfold Pole48.FixedData.Charge
 rw[Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
  Fintype.card_prod,Fintype.card_prod,Pole48.Mandatory.count,
  Fintype.card_prod,Pole48.Mandatory.count,Fintype.card_prod,box_card,Fintype.card_subtype]
 simp only[Fintype.card_fin]
 unfold slot count
 rw[ed] at dd
 have v:((p.D.natDegree:ℤ)+U.card)≤ t.natDegree:=by omega
 have h:=mul_le_mul_of_nonneg_right v
  (show (0:ℤ)≤1100^2*((470000000:ℤ)*q+21789*H+1) by positivity)
 dsimp only[H] at h
 rw[show (6390*(6390+1)/2:ℕ)=20419245 by decide,show (2200/2:ℕ)=1100 by decide]
 push_cast
 rw[ed] at pc ⊢
 linarith only[h,pc]
end
section
noncomputable def workload (U:Finset I) (L dt B:ℕ):=gate2Weight f U L+8800*dt+B
noncomputable def effective (U:Finset I) (L dt B:ℕ):=workload f U L dt B +2200*(f.WF-1048574)
noncomputable def exceptional:=(Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card
theorem part (kcap:∀i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptional f=2097152:=by
 let exc2:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
 have h3eq:(three f).card=count f.k 3:=rfl
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2∧i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[notreg (by decide)]
   ·simp[notreg (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have hreg:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[hreg] at hs
  exact hs
 exact hpart
end
section
noncomputable def high:=Finset.univ.filter fun i:I=>f.k i=2
theorem floor (kcap:∀i,f.k i≤3):
  2097152=(high f).card+count f.k 0+count f.k 1+count f.k 3∧(high f).card≤2097152:=by
 refine ⟨?_,(Finset.card_le_univ _).trans BinaryLargeGap.index_card.le⟩
 have hp (i:I):(if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
   (if f.k i=3 then 1 else 0)+(if f.k i=2 then 1 else 0)=1:=by
  have:=kcap i
  interval_cases v:f.k i<;>simp[v]
 have h:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
 simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
  Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at h
 unfold high
 rw[show N=2097152 by decide] at h
 unfold count
 omega
theorem high_ord (U:Finset I) (i:I) (hi:i∈high f):
  12990≤ resultantOrder (gate2Depth f U i) (f.k i) 2200:=by
 have h:f.k i=2:=(Finset.mem_filter.mp hi).2
 simp[gate2Depth,resultantOrder,h]
 split_ifs<;>decide
def Toll (dt B:ℕ):Prop:=
 2200*(f.WF-5242874+4*count f.k 0+2*count f.k 1)+0*count f.k 0+8800*dt+B ≤
  2200*(236880+2*count f.k 3)+231900000
theorem toll (wfLo:5242874≤ f.WF) (kcap:∀i,f.k i≤3) (dt B:ℕ) (tl:Toll f dt B)
  (Az:Finset I) (many:A48≤ Az.card) (forced:three f⊆Az):
  2200*G_val f.WF f.k Az+0*(count f.k 0:ℤ)+8800*dt+B≤231900000:=by
 let a i:=(Az.filter fun j=>f.k j=i).card
 have cnt (i:ℕ):a i≤ count f.k i:=Finset.card_le_card fun j hj=>
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
 have a3:count f.k 3≤ a 3:=Finset.card_le_card fun i hi=>
  Finset.mem_filter.mpr ⟨forced hi,(Finset.mem_filter.mp hi).2⟩
 have x3:(Az.filter fun j=>3≤ f.k j).card=a 3:=by
  unfold a
  apply congrArg Finset.card
  ext j
  simp only[Finset.mem_filter]
  exact and_congr_right fun _=>⟨fun h=>le_antisymm (kcap j) h,fun h=>h.ge⟩
 have hpart:a 0+a 1+a 2+a 3=Az.card:=by
  have hp (i:I):(if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
    (if f.k i=2 then 1 else 0)+(if f.k i=3 then 1 else 0)=1:=by
   have:=kcap i
   interval_cases v:f.k i<;>simp[v]
  have h:=Finset.sum_congr (s₁:=Az) rfl (fun i (_:i∈Az)=>hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at h
  exact h
 unfold G_val
 rw[x3]
 have h0:=cnt 0
 have h1:=cnt 1
 unfold Toll at tl
 unfold A48 at many
 unfold a at h0 h1 a3 hpart ⊢
 rw[show wY-1=1048574 by decide]
 omega
end
end
end Motion68
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
end UnitTollShape68
