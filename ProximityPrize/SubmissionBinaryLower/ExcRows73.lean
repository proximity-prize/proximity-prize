import ProximityPrize.SubmissionBinaryLower.TollShape68
import ProximityPrize.SubmissionBinaryLower.BlockInfGain51
import ProximityPrize.SubmissionBinaryLower.GainShape68
import ProximityPrize.SubmissionBinaryLower.TailCapture49
set_option Elab.async false
set_option linter.all false
section ProofsExcRows73
namespace ProximityPrize.SubmissionBinaryLower.ub7
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
namespace uAQl
section
def height (d k:ℕ):ℕ:=
 if k<2768 then
  (24683740000+260114800*d+210000000-1048575*k-2065700*(15776-k))/2+1
 else if k<10776 then
  (24625740000+260114800*d+210000000-1048575*k-2065700*(15776-k))/2+1
 else
  (24410000000+260114800*d+210000000-1048575*k-2094152*(15776-k))/2+1
def charge (d k:ℕ):ℤ:=(5250-free 2200 1050 k:ℕ)*(height d k:ℤ)
def ant (a b c e:ℤ) (k:ℕ):ℤ:=
 let n:ℤ:=k
 a*c*(n-1)*n*(2*n-1)+3*(a*e+b*c)*n*(n-1)+6*b*e*n
theorem delta (a b c e:ℤ) (k:ℕ):
  ant a b c e (k+1)-ant a b c e k=6*(a*k+b)*(c*k+e):=by
 dsimp only[ant]
 push_cast
 ring
theorem chunk (d i j:ℕ) (a b c e:ℤ) (ij:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(5250-free 2200 1050 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,charge d k)<=ant a b c e j-ant a b c e i:=by
 rw[←Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold charge
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem total (d:ℕ) (lo:36<=d):
  ∑ k∈Finset.range 22338,charge d k<=0x253fcf446e6a0e8+0x25eef40de1c4e8*(d:ℤ):=by
 have z: ∑ k∈Finset.range 4600,charge d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:5250-free 2200 1050 k=0:=by unfold free;omega
  simp[charge,e]
 let e:ℤ:=24410000002+260114800*(d:ℤ)+210000000
 let f:ℤ:=e-2094152*15776
 let g:ℤ:=24625740002+260114800*(d:ℤ)+210000000-2065700*15776
 have t1:=chunk d 4600 8800 5 (-23000) 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t2:=chunk d 8800 10776 0 21000 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t4:=chunk d 10776 15776 0 21000 1045577 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,f];split_ifs<;>omega)
 have t3:=chunk d 15776 22338 0 21000 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];split_ifs<;>omega)
 rw[←Finset.sum_range_add_sum_Ico (charge d) (show 15776<=22338 by decide),
  ←Finset.sum_range_add_sum_Ico (charge d) (show 10776<=15776 by decide),
  ←Finset.sum_range_add_sum_Ico (charge d) (show 8800<=10776 by decide),
  ←Finset.sum_range_add_sum_Ico (charge d) (show 4600<=8800 by decide),z]
 unfold ant at t1 t2 t3 t4
 dsimp[e,f,g] at t1 t2 t3 t4
 linarith only[t1,t2,t3,t4]
end
section
abbrev Rows (q d:ℕ):=rows 2200 1050 22337 q (height d)
theorem price (q d:ℕ) (lo:36<=d):
  (2:ℤ)*Fintype.card (Rows q d)<=q*(0x4a7f9e88dcd41d0+0x4bdde81bc389d0*(d:ℤ)):=by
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
def uji (d k:ℕ):ℤ:=(8880-free 2200 1776 k:ℕ)*(height d k:ℤ)
theorem uoq (d i j:ℕ) (a b c e:ℤ) (ij:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(8880-free 2200 1776 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,uji d k)<=ant a b c e j-ant a b c e i:=by
 rw[←Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold uji
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem u88 (d:ℕ) (lo:36<=d):
  ∑ k∈Finset.range 22338,uji d k<=0x3a1fc026478e594+0x461e8ab8b965c0*(d:ℤ):=by
 have z: ∑ k∈Finset.range 1696,uji d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:8880-free 2200 1776 k=0:=by unfold free;omega
  simp[uji,e]
 let e:ℤ:=24410000002+260114800*(d:ℤ)+210000000
 let f:ℤ:=e-2094152*15776
 let g0:ℤ:=24683740002+260114800*(d:ℤ)+210000000-2065700*15776
 let g:ℤ:=24625740002+260114800*(d:ℤ)+210000000-2065700*15776
 have t0:=uoq d 1696 2768 5 (-8480) 1017125 g0 (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g0];split_ifs<;>omega)
 have t1:=uoq d 2768 8800 5 (-8480) 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t2:=uoq d 8800 10776 0 35520 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t4:=uoq d 10776 15776 0 35520 1045577 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,f];split_ifs<;>omega)
 have t3:=uoq d 15776 22338 0 35520 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];split_ifs<;>omega)
 rw[←Finset.sum_range_add_sum_Ico (uji d) (show 15776<=22338 by decide),
  ←Finset.sum_range_add_sum_Ico (uji d) (show 10776<=15776 by decide),
  ←Finset.sum_range_add_sum_Ico (uji d) (show 8800<=10776 by decide),
  ←Finset.sum_range_add_sum_Ico (uji d) (show 2768<=8800 by decide),
  ←Finset.sum_range_add_sum_Ico (uji d) (show 1696<=2768 by decide),z]
 unfold ant at t0 t1 t2 t3 t4
 dsimp[e,f,g,g0] at t0 t1 t2 t3 t4
 linarith only[t0,t1,t2,t3,t4]
end
section
abbrev utV (q d:ℕ):=rows 2200 1776 22337 q (height d)
theorem u8F (q d:ℕ) (lo:36<=d):
  (2:ℤ)*Fintype.card (utV q d)<=q*(0x743f804c8f1cb28+0x8c3d157172cb80*(d:ℤ)):=by
 have E:Fintype.card (utV q d)=(∑ k∈Finset.range 22338,(8880-free 2200 1776 k)*height d k)*q:=by
  unfold utV rows
  rw[Fintype.card_sigma,←Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,←mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (u88 d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold uji at h
 linarith only[h]
end
section
def uop (d k:ℕ):ℤ:=(10240-free 2200 2048 k:ℕ)*(height d k:ℤ)
theorem uxu (d i j:ℕ) (a b c e:ℤ) (ij:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(10240-free 2200 2048 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,uop d k)<=ant a b c e j-ant a b c e i:=by
 rw[←Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold uop
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem z6o (d:ℕ) (lo:36<=d):
  ∑ k∈Finset.range 22338,uop d k<=0x404132e27bb3940+0x536ea567432000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 608,uop d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:10240-free 2200 2048 k=0:=by unfold free;omega
  simp[uop,e]
 let e:ℤ:=24410000002+260114800*(d:ℤ)+210000000
 let f:ℤ:=e-2094152*15776
 let g0:ℤ:=24683740002+260114800*(d:ℤ)+210000000-2065700*15776
 let g:ℤ:=24625740002+260114800*(d:ℤ)+210000000-2065700*15776
 have t0:=uxu d 608 2768 5 (-3040) 1017125 g0 (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g0];split_ifs<;>omega)
 have t1:=uxu d 2768 8800 5 (-3040) 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t2:=uxu d 8800 10776 0 40960 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t4:=uxu d 10776 15776 0 40960 1045577 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,f];split_ifs<;>omega)
 have t3:=uxu d 15776 22338 0 40960 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];split_ifs<;>omega)
 rw[←Finset.sum_range_add_sum_Ico (uop d) (show 15776<=22338 by decide),
  ←Finset.sum_range_add_sum_Ico (uop d) (show 10776<=15776 by decide),
  ←Finset.sum_range_add_sum_Ico (uop d) (show 8800<=10776 by decide),
  ←Finset.sum_range_add_sum_Ico (uop d) (show 2768<=8800 by decide),
  ←Finset.sum_range_add_sum_Ico (uop d) (show 608<=2768 by decide),z]
 unfold ant at t0 t1 t2 t3 t4
 dsimp[e,f,g,g0] at t0 t1 t2 t3 t4
 linarith only[t0,t1,t2,t3,t4]
end
section
abbrev u6B (q d:ℕ):=rows 2200 2048 22337 q (height d)
theorem z6q (q d:ℕ) (lo:36<=d):
  (2:ℤ)*Fintype.card (u6B q d)<=q*(0x808265c4f767280+0xa6dd4ace864000*(d:ℤ)):=by
 have E:Fintype.card (u6B q d)=(∑ k∈Finset.range 22338,(10240-free 2200 2048 k)*height d k)*q:=by
  unfold u6B rows
  rw[Fintype.card_sigma,←Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,←mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (z6o d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold uop at h
 linarith only[h]
def ue2 (lite:Bool) (d:ℕ):ℕ:=
 if d=0 then 0 else if lite then (660427630*d+555046127)/555046128 else d
def ufI (lite:Bool):ℕ:=if lite then 2048 else 1776
end
section
theorem u1q (lite:Bool) (q d:ℕ) (lo:36<=d):
  (2:ℤ)*Fintype.card (rows 2200 (ufI lite) 22337 q (height (d+1)))<=
   q*(0x8b0d9f584f43280+0x8c3d157172cb80*(ue2 lite d:ℤ)):=by
 cases lite
 ·apply (u8F q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[ue2,Bool.false_eq_true,if_false,if_neg (show d≠0 by omega)]
  omega
 ·apply (z6q q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[ue2,if_true,if_neg (show d≠0 by omega)]
  omega
private theorem ups (x a b u m W C:ℕ) (ax:a<=x) (xb:x<=b)
  (ha:a*m+W<=C+a*u) (hb:b*m+W<=C+b*u):
  x*m+W<=C+x*u:=by
 obtain h|h:=le_total m u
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
theorem u7L (a:ℕ) (al:a<=2048) [Fintype K] {ι:Type} {q d:ℕ} (g:Graph K q d)
  (w W j h:ℕ) (B:K->ℕ) (A:K[X]) (x:ι↪K) (y:ι->K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree<=q)
  (lo:36<=d) (hi:d<=9700) (nz:A≠0) (ad:A.natDegree<=368808)
  (sz:100000000000<=g.S.card) (room:0x38d7ea4c68000<=Fintype.card K)
  (hd:W+15776*2097152<=24602000000+751000000+15776*13000+15776*U.card)
  (hm:W+5000*2097152<=24200000000+380000000+5000*13000+5000*U.card)
  (low:1940000<=U.card) (a7:U.card<=2097152) (wc:W<=24330000000+75000000)
  (hw:w=1048575) (jh:j=22337) (hh:h=15738)
  (F:Jf9 (Polynomial K)) (P:K->K[X]) (t:K[X])
  (fd:F.natDegree<=1) (df:JfU F=0)
  (pa:g.Passage A F x P t a B)
  (top:ℕ) (tt:top<=260092400*q):
  kpb (rows 2200 a 22337 q (height (d+1))) F x y U g.S P t 2200 j w W top h B:=by
 subst j w h
 refine g.travel 260114800 2200 a 22337 1048575 W top 15738 B A (height (d+1)) x y U yd
  ?_ nz ?_ ?_ (by omega) ?_ F P t fd df (by decide) (by omega) pa
 ·omega
 ·intro k hk
  have hc:=Nat.mul_le_mul (show 15738-k<=15776 by omega) a7
  unfold height
  split_ifs<;>omega
 ·have:=Nat.mul_le_mul_right d sz
  omega
 intro k hk
 have n:=Nat.mul_le_mul_left (15776-k) low
 have loss:(15776-k)*U.card<=(15738-k)*U.card+79691776:=by
  have t:=Nat.mul_le_mul_right U.card (show 15776-k<=15738-k+38 by omega)
  rw [Nat.add_mul] at t
  omega
 unfold height
 split
 ·have e:=ups (15776-k) 5000 15776 U.card 2065700 W (24311740000+751000000)
   (by omega) (by omega) (by linarith only[hm]) (by linarith only[hd])
  rw[mul_comm _ 2065700] at e
  omega
 split
 ·have e:=ups (15776-k) 5000 13008 U.card 2065700 W (24311740000+704000000)
   (by omega) (by omega) (by linarith only[hm]) (by linarith only[hm,hd])
  rw[mul_comm _ 2065700] at e
  omega
 ·have e:=ups (15776-k) 0 5000 U.card 2094152 W (24330000000+380000000)
   (by omega) (by omega) (by simp only[zero_mul,zero_add,add_zero];clear * - wc;omega) (by linarith only[hm])
  rw[mul_comm _ 2094152] at e
  omega
theorem uAen (a:ℕ) (al:a<=2048) [Fintype K] {ι:Type} {q d:ℕ} (g:Graph K q d)
  (w W j h:ℕ) (B:K->ℕ) (A:K[X]) (x:ι↪K) (y:ι->K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree<=q)
  (lo:36<=d) (hi:d<=9700) (nz:A≠0) (ad:A.natDegree<=368808)
  (sz:100000000000<=g.S.card) (room:0x38d7ea4c68000<=Fintype.card K)
  (hd:W+15776*2097152<=24602000000+751000000+15776*13000+15776*U.card)
  (hm:W+5000*2097152<=24200000000+380000000+5000*13000+5000*U.card)
  (low:1940000<=U.card) (a7:U.card<=2097152) (wc:W<=24330000000+75000000)
  (hw:w=1048575) (jh:j=22337) (hh:h=15738)
  (F:Jf9 (Polynomial K)) (P:K->K[X]) (t:K[X])
  (fd:F.natDegree<=1) (df:JfU F=0)
  (pa:g.uADX A F x P t a B)
  (top:ℕ) (tt:top<=260092400*q):
  kpb (rows 2200 a 22337 q (height (d+1)) ⊕ Graph.keb q d) F x y U g.S P t 2200 j w W top h B:=by
 subst j w h
 refine g.uDjh 260114800 2200 a 22337 1048575 W top 15738 B A (height (d+1)) x y U yd
  ?_ nz ?_ ?_ (by omega) ?_ F P t fd df (by decide) (by omega) pa rfl rfl (by omega) (by decide) lo (by omega)
 ·omega
 ·intro k hk
  have hc:=Nat.mul_le_mul (show 15738-k<=15776 by omega) a7
  unfold height
  split_ifs<;>omega
 ·have:=Nat.mul_le_mul_right d sz
  omega
 intro k hk
 have n:=Nat.mul_le_mul_left (15776-k) low
 have loss:(15776-k)*U.card<=(15738-k)*U.card+79691776:=by
  have t:=Nat.mul_le_mul_right U.card (show 15776-k<=15738-k+38 by omega)
  rw [Nat.add_mul] at t
  omega
 unfold height
 split
 ·have e:=ups (15776-k) 5000 15776 U.card 2065700 W (24311740000+751000000)
   (by omega) (by omega) (by linarith only[hm]) (by linarith only[hd])
  rw[mul_comm _ 2065700] at e
  omega
 split
 ·have e:=ups (15776-k) 5000 13008 U.card 2065700 W (24311740000+704000000)
   (by omega) (by omega) (by linarith only[hm]) (by linarith only[hm,hd])
  rw[mul_comm _ 2065700] at e
  omega
 ·have e:=ups (15776-k) 0 5000 U.card 2094152 W (24330000000+380000000)
   (by omega) (by omega) (by simp only[zero_mul,zero_add,add_zero];clear * - wc;omega) (by linarith only[hm])
  rw[mul_comm _ 2094152] at e
  omega
end
end uAQl
end
end
end ProximityPrize.SubmissionBinaryLower.ub7
namespace ProximityPrize.SubmissionBinaryLower.ub7
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
namespace uAQk
section
def height (d k:ℕ):ℕ:=
 if k<2400 then
  (21656740000+260114800*d+210000000-1048575*k-2065700*(13028-k))/2+1
 else if k<9028 then
  (21631740000+260114800*d+210000000-1048575*k-2065700*(13028-k))/2+1
 else
  (21730000000+260114800*d+210000000-1048575*k-2094152*(13028-k))/2+1
def charge (d k:ℕ):ℤ:=(5250-free 2200 1050 k:ℕ)*(height d k:ℤ)
def ant (a b c e:ℤ) (k:ℕ):ℤ:=
 let n:ℤ:=k
 a*c*(n-1)*n*(2*n-1)+3*(a*e+b*c)*n*(n-1)+6*b*e*n
theorem delta (a b c e:ℤ) (k:ℕ):
  ant a b c e (k+1)-ant a b c e k=6*(a*k+b)*(c*k+e):=by
 dsimp only[ant]
 push_cast
 ring
theorem chunk (d i j:ℕ) (a b c e:ℤ) (ij:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(5250-free 2200 1050 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,charge d k)<=ant a b c e j-ant a b c e i:=by
 rw[←Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold charge
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem total (d:ℕ) (lo:36<=d):
  ∑ k∈Finset.range 19590,charge d k<=0x2478d25e77ee34e+8800968000825000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 4600,charge d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:5250-free 2200 1050 k=0:=by unfold free;omega
  simp[charge,e]
 let e:ℤ:=21730000002+260114800*(d:ℤ)+210000000
 let f:ℤ:=e-2094152*13028
 let g0:ℤ:=21656740002+260114800*(d:ℤ)+210000000-2065700*13028
 let g:ℤ:=21631740002+260114800*(d:ℤ)+210000000-2065700*13028
 have t1:=chunk d 4600 8800 5 (-23000) 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t2:=chunk d 8800 9028 0 21000 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t4:=chunk d 9028 13028 0 21000 1045577 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,f];split_ifs<;>omega)
 have t3:=chunk d 13028 19590 0 21000 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];split_ifs<;>omega)
 rw[←Finset.sum_range_add_sum_Ico (charge d) (show 13028<=19590 by decide),
  ←Finset.sum_range_add_sum_Ico (charge d) (show 9028<=13028 by decide),
  ←Finset.sum_range_add_sum_Ico (charge d) (show 8800<=9028 by decide),
  ←Finset.sum_range_add_sum_Ico (charge d) (show 4600<=8800 by decide),z]
 unfold ant at t1 t2 t3 t4
 dsimp[e,f,g] at t1 t2 t3 t4
 linarith only[t1,t2,t3,t4]
end
section
abbrev Rows (q d:ℕ):=rows 2200 1050 19589 q (height d)
theorem price (q d:ℕ) (lo:36<=d):
  (2:ℤ)*Fintype.card (Rows q d)<=q*(0x48f1a4bcefdc69c+0x3e88de16bccd50*(d:ℤ)):=by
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
def uji (d k:ℕ):ℤ:=(8210-free 2200 1642 k:ℕ)*(height d k:ℤ)
theorem uoq (d i j:ℕ) (a b c e:ℤ) (ij:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(8210-free 2200 1642 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,uji d k)<=ant a b c e j-ant a b c e i:=by
 rw[←Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold uji
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem u88 (d:ℕ) (lo:36<=d):
  ∑ k∈Finset.range 19590,uji d k<=0x39487bea221af7a+0x35633afb6d67e8*(d:ℤ):=by
 have z: ∑ k∈Finset.range 2232,uji d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:8210-free 2200 1642 k=0:=by unfold free;omega
  simp[uji,e]
 let e:ℤ:=21730000002+260114800*(d:ℤ)+210000000
 let f:ℤ:=e-2094152*13028
 let g0:ℤ:=21656740002+260114800*(d:ℤ)+210000000-2065700*13028
 let g:ℤ:=21631740002+260114800*(d:ℤ)+210000000-2065700*13028
 have t0:=uoq d 2232 2400 5 (-11160) 1017125 g0 (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g0];split_ifs<;>omega)
 have t1:=uoq d 2400 8800 5 (-11160) 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t2:=uoq d 8800 9028 0 32840 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t4:=uoq d 9028 13028 0 32840 1045577 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,f];split_ifs<;>omega)
 have t3:=uoq d 13028 19590 0 32840 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];split_ifs<;>omega)
 rw[←Finset.sum_range_add_sum_Ico (uji d) (show 13028<=19590 by decide),
  ←Finset.sum_range_add_sum_Ico (uji d) (show 9028<=13028 by decide),
  ←Finset.sum_range_add_sum_Ico (uji d) (show 8800<=9028 by decide),
  ←Finset.sum_range_add_sum_Ico (uji d) (show 2400<=8800 by decide),
  ←Finset.sum_range_add_sum_Ico (uji d) (show 2232<=2400 by decide),z]
 unfold ant at t0 t1 t2 t3 t4
 dsimp[e,f,g,g0] at t0 t1 t2 t3 t4
 linarith only[t0,t1,t2,t3,t4]
end
section
abbrev utV (q d:ℕ):=rows 2200 1642 19589 q (height d)
theorem u8F (q d:ℕ) (lo:36<=d):
  (2:ℤ)*Fintype.card (utV q d)<=q*(0x7290f7d44435ef4+0x6ac675f6dacfd0*(d:ℤ)):=by
 have E:Fintype.card (utV q d)=(∑ k∈Finset.range 19590,(8210-free 2200 1642 k)*height d k)*q:=by
  unfold utV rows
  rw[Fintype.card_sigma,←Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,←mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (u88 d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold uji at h
 linarith only[h]
def ue2 (lite:Bool) (d:ℕ):ℕ:=
 if lite then d else if d=0 then 0 else d
def ufI (lite:Bool):ℕ:=if lite then 1050 else 1642
end
section
theorem u1q (lite:Bool) (q d:ℕ) (lo:36<=d):
  (2:ℤ)*Fintype.card (rows 2200 (ufI lite) 19589 q (height (d+1)))<=
   q*(0x793d5f33b1e2ec4+0x6ac675f6dacfd0*(ue2 lite d:ℤ)):=by
 cases lite
 ·apply (u8F q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[ue2,Bool.false_eq_true,if_false,if_neg (show d≠0 by omega)]
  omega
 ·apply (price q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[ue2,if_true]
  omega
private theorem ups (x a b u m W C:ℕ) (ax:a<=x) (xb:x<=b)
  (ha:a*m+W<=C+a*u) (hb:b*m+W<=C+b*u):
  x*m+W<=C+x*u:=by
 obtain h|h:=le_total m u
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
theorem u7L (a:ℕ) (al:a<=1642) [Fintype K] {ι:Type} {q d:ℕ} (g:Graph K q d)
  (w W j h:ℕ) (B:K->ℕ) (A:K[X]) (x:ι↪K) (y:ι->K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree<=q)
  (lo:36<=d) (hi:d<=9700) (nz:A≠0) (ad:A.natDegree<=368808)
  (sz:100000000000<=g.S.card) (room:0x38d7ea4c68000<=Fintype.card K)
  (hd:W+13028*2097152<=21840000000+385000000+13028*13000+13028*U.card)
  (hm:W+4000*2097152<=21600000000+380000000+4000*13000+4000*U.card)
  (low:1940000<=U.card) (a7:U.card<=2097152) (wc:W<=21730000000+75000000)
  (hw:w=1048575) (jh:j=19589) (hh:h=12990)
  (F:Jf9 (Polynomial K)) (P:K->K[X]) (t:K[X])
  (fd:F.natDegree<=1) (df:JfU F=0)
  (pa:g.Passage A F x P t a B)
  (top:ℕ) (tt:top<=260092400*q):
  kpb (rows 2200 a 19589 q (height (d+1))) F x y U g.S P t 2200 j w W top h B:=by
 subst j w h
 refine g.travel 260114800 2200 a 19589 1048575 W top 12990 B A (height (d+1)) x y U yd
  ?_ nz ?_ ?_ (by omega) ?_ F P t fd df (by decide) (by omega) pa
 ·omega
 ·intro k hk
  have hc:=Nat.mul_le_mul (show 12990-k<=13028 by omega) a7
  unfold height
  split_ifs<;>omega
 ·have:=Nat.mul_le_mul_right d sz
  omega
 intro k hk
 have n:=Nat.mul_le_mul_left (13028-k) low
 have loss:(13028-k)*U.card<=(12990-k)*U.card+79691776:=by
  have t:=Nat.mul_le_mul_right U.card (show 13028-k<=12990-k+38 by omega)
  rw [Nat.add_mul] at t
  omega
 unfold height
 split
 ·have e:=ups (13028-k) 4000 13028 U.card 2065700 W (21631740000+385000000)
   (by omega) (by omega) (by linarith only[hm]) (by linarith only[hd])
  rw[mul_comm _ 2065700] at e
  omega
 split
 ·have e:=ups (13028-k) 4000 10628 U.card 2065700 W (21631740000+385000000)
   (by omega) (by omega) (by linarith only[hm]) (by linarith only[hm,hd])
  rw[mul_comm _ 2065700] at e
  omega
 ·have e:=ups (13028-k) 0 4000 U.card 2094152 W (21730000000+380000000)
   (by omega) (by omega) (by simp only[zero_mul,zero_add,add_zero];clear * - wc;omega) (by linarith only[hm])
  rw[mul_comm _ 2094152] at e
  omega
theorem uAen (a:ℕ) (al:a<=1642) [Fintype K] {ι:Type} {q d:ℕ} (g:Graph K q d)
  (w W j h:ℕ) (B:K->ℕ) (A:K[X]) (x:ι↪K) (y:ι->K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree<=q)
  (lo:36<=d) (hi:d<=9700) (nz:A≠0) (ad:A.natDegree<=368808)
  (sz:100000000000<=g.S.card) (room:0x38d7ea4c68000<=Fintype.card K)
  (hd:W+13028*2097152<=21840000000+385000000+13028*13000+13028*U.card)
  (hm:W+4000*2097152<=21600000000+380000000+4000*13000+4000*U.card)
  (low:1940000<=U.card) (a7:U.card<=2097152) (wc:W<=21730000000+75000000)
  (hw:w=1048575) (jh:j=19589) (hh:h=12990)
  (F:Jf9 (Polynomial K)) (P:K->K[X]) (t:K[X])
  (fd:F.natDegree<=1) (df:JfU F=0)
  (pa:g.uADY A F x P t a B)
  (top:ℕ) (tt:top<=260092400*q):
  kpb (rows 2200 a 19589 q (height (d+1)) ⊕ Graph.kec q d) F x y U g.S P t 2200 j w W top h B:=by
 subst j w h
 refine g.uDji 260114800 2200 a 19589 1048575 W top 12990 B A (height (d+1)) x y U yd
  ?_ nz ?_ ?_ (by omega) ?_ F P t fd df (by decide) (by omega) pa rfl rfl (by omega) (by decide) lo (by omega)
 ·omega
 ·intro k hk
  have hc:=Nat.mul_le_mul (show 12990-k<=13028 by omega) a7
  unfold height
  split_ifs<;>omega
 ·have:=Nat.mul_le_mul_right d sz
  omega
 intro k hk
 have n:=Nat.mul_le_mul_left (13028-k) low
 have loss:(13028-k)*U.card<=(12990-k)*U.card+79691776:=by
  have t:=Nat.mul_le_mul_right U.card (show 13028-k<=12990-k+38 by omega)
  rw [Nat.add_mul] at t
  omega
 unfold height
 split
 ·have e:=ups (13028-k) 4000 13028 U.card 2065700 W (21631740000+385000000)
   (by omega) (by omega) (by linarith only[hm]) (by linarith only[hd])
  rw[mul_comm _ 2065700] at e
  omega
 split
 ·have e:=ups (13028-k) 4000 10628 U.card 2065700 W (21631740000+385000000)
   (by omega) (by omega) (by linarith only[hm]) (by linarith only[hm,hd])
  rw[mul_comm _ 2065700] at e
  omega
 ·have e:=ups (13028-k) 0 4000 U.card 2094152 W (21730000000+380000000)
   (by omega) (by omega) (by simp only[zero_mul,zero_add,add_zero];clear * - wc;omega) (by linarith only[hm])
  rw[mul_comm _ 2094152] at e
  omega
end
end uAQk
end
end
end ProximityPrize.SubmissionBinaryLower.ub7
end ProofsExcRows73
section ProofsExcCapture73
namespace ProximityPrize.SubmissionBinaryLower.ub7
open Polynomial udC ueF ubw
variable {K:Type} [Field K] [CharP K 2]
private theorem uATn (n:ℕ) (h:n<=5):
  Bounds ((Polynomial.X:YN4 K)^n) 0 5 0:=by
 have o:ukd.Series (JQY:JsD (Polynomial K)) 0 1 0:=
  ukd.ordinate
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (Polynomial.X:YN4 K))^n).coeff 0) _ _ _ at b
 rw[←map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
end ProximityPrize.SubmissionBinaryLower.ub7
namespace ProximityPrize.SubmissionBinaryLower.udj
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH uda
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
theorem z6k {A:Type*} [Fintype A] {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1<=s) (hH:H<=T) (am:W/(w-1)<=JB)
  (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
  (orders JQV:I->ℕ) (reg:R->I) (bad:B->I) (regularDepth:R->ℕ) (exceptionalDepth:B->ℕ)
  (fc:Jsx w WF 1->K[X]) (F:Jf9 (Polynomial K))
  (ab:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (ak:Irreducible F) (slope:F.natDegree=1) (inv:JfU F=0)
  (a8:Irreducible (kd2 F))
  (total:JXy F=5)
  (fdeg:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,JsG (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i/\JQK (localized (x i) (y i) fc) a b≠0)
  (a L:B->YN4 K) (db:B->ℕ)
  (hd:∀ i,db i<=JB) (ai:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (aj:∀ i,evalXAt (F.coeff 1) (x (bad i))=0)
  (extra:YMW K w W s q T →ₗ[K] (A->K))
  (surplus:(∑ i,Fintype.card (YMB (JQV i) s q T))+
    (∑ r,Fintype.card (ubo.Tests (JQV (reg r)) s (regularDepth r) J (T+s*H)))+
    Fintype.card (ud2 B s JB T H exceptionalDepth)+Fintype.card A+
    Fintype.card (JR4 w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (JR4 w W s q T J)+
    (∑ i,Fintype.card (YMB (JQV i-orders i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H exceptionalDepth db)) :
  ∃ (u:YMW K w W s q T) (v:Aux K JQV orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\JXy (source q T u)<=J/\
   (∀ i,JsG (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (YML q (T-H)) (v i))) (JQV i))/\
   (∀ r:R,∀ l< regularDepth r,∀ j,2*JQV (reg r)+3*s<=2*l+j->j<=J+4*s →
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
   (∀ r:B,YN7 (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (YMI (x (bad r)) (y (bad r)) u))/\extra u=0:=by
 classical
 let U:=JR4 w W s q T J->K
 let V:=Aux K JQV orders s 1 q T H
 let C:=ud7 B s JB T H exceptionalDepth db->K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁ : (U×V)→ₗ[K](YMW K w W s q T×V):=
  ((udH.extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(udH.extend w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(primary JQV orders x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows:((U×V)×C)→ₗ[K]((r:R)->ubo.Tests (JQV (reg r)) s (regularDepth r) J (T+s*H)->K):=
  LinearMap.pi (fun i =>
   (ubo.equations F (x (reg i)) (y (reg i)) (JQV (reg i)) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i:B):C→ₗ[K] ut0 K s JB T H (db i) (exceptionalDepth i):=
  LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
 let btests (i:B):((U×V)×C)→ₗ[K] kma K s JB T H (exceptionalDepth i):=
  (ug8.urh (bf i) (a i) (L i) (YMI (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows:((U×V)×C)→ₗ[K](ud2 B s JB T H exceptionalDepth->K):=
  LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=primaryRows.prod (regularRows.prod (BRows.prod (extra.comp sourceRead)))
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have a7:0< w:=by omega
 have a9:=ab ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H:=
  umH.Sharp.kmd (by omega) _ _ (hy (bad r)) fc F ab height fdeg slope (aj r) j
 have unique:∀ u,rows u=0->out u=0->u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:primary JQV orders x y fc (udH.extend w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:udH.extend w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux JQV orders x y fc a7 hs hH hy a9 ord exactOrd
   (udH.extend w W s q T J u,v) p uu
  have ez:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2.1) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=YMI (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:sourceRead ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.urh (bf i) (a i) (L i) g
    (sourceRead ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+2*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.kmc (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (ai i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K (Rows K JQV s q T ×
    (((r:R)->ubo.Tests (JQV (reg r)) s (regularDepth r) J (T+s*H)->K)×((ud2 B s JB T H exceptionalDepth->K)×(A->K))))+
    Module.finrank K (JR4 w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-5)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using surplus
 have sz':Module.finrank K (Rows K JQV s q T ×
    (((r:R)->ubo.Tests (JQV (reg r)) s (regularDepth r) J (T+s*H)->K)×((ud2 B s JB T H exceptionalDepth->K)×(A->K))))+
    Module.finrank K (JR4 w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F)
     (J-JXy F)->K)<Module.finrank K ((U×V)×C):=by
  rw[slope,total]
  exact sz
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=K2s rows out
  (JY0 F w W s q T J) unique sz'
 let U':=udH.extend w W s q T J u
 have hp:primary JQV orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=yQt F w W s q T J a7 ak (by omega) inv a8 u notBad
 refine ⟨U',v,slope ▸ proper,u5o a7 u,?_,?_,?_,?_⟩
 ·exact uyy JQV orders x y fc a7 hs hH hy a9 (U',v) hp
 ·have er:regularRows ((u,v),z)=0:=congrArg (fun p => p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.equations F (x (reg i)) (y (reg i)) (JQV (reg i)) (regularDepth i) J (T+s*H) U'=0:=
   congrFun er i
  exact ubo.tests_zero F (x (reg i)) (y (reg i)) (JQV (reg i)) (regularDepth i) J H a7
   (hy (reg i)) height U' eo l j hl lo hi
 ·have eb:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2.1) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=YMI (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.urh (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+2*j) JB T:=
   (kmf hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl am le_rfl
  exact ug8.kme (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
 ·exact congrArg (fun p => p.2.2.2) zero
end ProximityPrize.SubmissionBinaryLower.udj
namespace ProximityPrize.SubmissionBinaryLower.ub7
open ulB Polynomial ubi ubw ucq ufW
open ul7 uf8 ug8
section
open ucK uck ucz ubo ujb
open udC ukL ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
open uda ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type} [Fintype I] [DecidableEq I] [Fintype R]
theorem z6l {w W WF s q T H J d d1 e β:ℕ} {bonus:K->ℕ}
  (hw:1< w) (hs:1<=s)
  (x:I↪K) (y:I->K[X]) (reg:R->I)
  (regularSites:Finset I) (depth depthE:ℕ)
  (k m b:I->ℕ) (br:R->ℕ)
  (cover: ∀ i∈regularSites,∃ r,reg r=i/\br r=depth)
  (ex:E->I)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i/\br r=b i)\/(∃ j:E,ex j=i/\depthE=b i))
  (kbad:∀j:E,k (ex j)=2)
  (fc:Jsx w WF 1->K[X]) (F:Jf9 (Polynomial K))
  (a7:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:JfU F=0)
  (_fweight:wdeg w F<=WF) (_hwf:w-1<=WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,JsG (localized (x i) (y i) fc) (k i))
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (u:YMW K w (W+11000*e) s q T) (v:Aux K m k s 1 q T H)
  (proper:resultant F (source q T u) 1 s≠0)
  (qcap:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (primary: ∀ i,JsG (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (YML q (T-H)) (v i))) (m i))
  (regTests: ∀ r,∀ l< br r,∀ j,2*m (reg r)+3*s<=2*l+j->j<=J+4*s →
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E->YN4 K)
  (exForm:∀j:E,(localized (x (ex j)) (y (ex j)) fc).coeff 0=(X:YN4 K)^3*L j)
  (exTests:∀j:E,YN7 (localized (x (ex j)) (y (ex j)) fc)
    ((X:YN4 K)^3) (L j) depthE (YMI (x (ex j)) (y (ex j)) u))
  (U:Finset I) (S:Finset K) (P₀:K->K[X]) (t:K[X])
  (p:FixedData F x y k U S P₀ t H)
  (ww:w=1048575) (ss:s=2200) (r:Ready F S (WF-(w-1)) e β)
  (law:(∀i,YQB (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s)) →
    kpd F (source q T u) x y k U S P₀ t s d d1/\kpo x S P₀ t bonus F (source q T u)/\
    ubm (F.resultant (source q T u) 1 s) w<=W+s*(WF-(w-1))):
  ∃ (Q':Jas (Polynomial K)) (excluded:Finset K),Q'≠0/\Q'.natDegree<=J+4*s/\
   excluded.card<=Fintype.card R*H/\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H)/\
   ubm Q' w+2*depth*regularSites.card<=W+s*(WF-(w-1))/\
   (∀ i,(k i=0->uht.fibre F (x i) (y i) 1≠0)->bill (k i) (m i) s d d1 (i∈U)<=
    lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0))/\
   ∀ z∉excluded,z∈S-> ∀ (fits:Finset I),(P₀ z).natDegree<=w->Jsy (ubu F z) (P₀ z)=0 →
    (∀ i,i∈fits↔(P₀ z).eval (x i)=(y i).eval z) →
    (∀i,k i=0->i∈fits->(uht.fibre F (x i) (y i) 1).eval z≠0) →
    W<(∑ i,if i∈fits then 2*fitted (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z →
    BCHKSSubstitutionVanish.triEval Q' z (P₀ z)=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have a8:0< w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI a8 u
 have Ftop:F.coeff 1≠0:=by rw[←slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have ordR (i:I):YQB Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
  change YQB (resultant F G 1 s) (x i) (y i) _
  rw[a7]
  have p:=u2Y a8 hs (x i) (y i) fc (decode (width q T) u)
   (decode (YML q (T-H)) (v i)) (a7 ▸ Ftop) (ord i) (primary i)
  simpa only [G,source,resultantOrder] using p
 obtain ⟨fp,mv,wc⟩:=law ordR
 have regOrd (r:R):YQB Q (x (reg r)) (y (reg r)) (2*m (reg r)+3*s):=by
  simpa only [resultantOrder,kreg r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using ordR (reg r)
 have loc (i:I) (hi:i∈regularSites):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q:=by
  obtain ⟨r,hr,hb⟩:=cover i hi
  rw[←hr,←hb]
  apply ut1.u5O F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
   slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
  rintro ⟨a,h⟩
  exact regF r (by simp[evalXAt,h])
 have locAll (r:R):C ((X:(Polynomial K)[X])-C (C (x (reg r))))^(2*br r)∣Q:=by
  apply ut1.u5O F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
   slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
  rintro ⟨a,h⟩
  exact regF r (by simp[evalXAt,h])
 have regForm (r:R):kdp (x (reg r)) (y (reg r)) (F.coeff 1)=
   monomial 4 (und.quartic F (x (reg r))):=by
  have h:=ord (reg r)
  rw[kreg r] at h
  simpa only [und.top F _ _ quartic.le] using
   u9P.form a8 (x (reg r)) (y (reg r)) fc F a7 h slope inv quartic.le
 obtain ⟨excluded,count,safe⟩:=u1O.excluded F q H height
  (fun r:R=> x (reg r)) Finset.univ
  (fun r _=> u1O.kdS F _ _ (regF r) (regForm r))
 have zcap (j a:ℕ):((Q.coeff j).coeff a).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=ubo.uv9 F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 have loss:excluded.card<=Fintype.card R*H:=by simpa only [Finset.card_univ] using count
 obtain ⟨Q',qn,eq⟩:=factored x regularSites depth Q proper loc
 have ln:=loc_ne x regularSites depth
 have qp:Q'.natDegree<=J+4*s:=by
  change Q.natDegree<=J+4*s at qcap
  rw[eq,natDegree_mul ln qn] at qcap
  omega
 have weight:ubm Q' w+2*depth*regularSites.card<=W+s*(WF-(w-1)):=by
  have h:ubm Q w<=W+s*(WF-(w-1)):=wc
  rw[eq,uwM _ _ _ ln qn,kEB,add_comm] at h
  exact h
 refine ⟨Q',excluded,qn,qp,loss,u8K Q _ Q' proper eq _ zcap,weight,?_,?_⟩
 ·intro i fhn
  have hr:=kED x regularSites depth i (y i) Q Q' qn eq
  have ho:bill (k i) (m i) s d d1 (i∈U)<=lineOrd Q (x i) (y i):=by
   apply (YQC proper _ _ _).mp
   exact p.line s d d1 G fp i (m i) fhn (ordR i)
  omega
 ·intro z hz zS fits pd onF agree unitfit load
  let P:=P₀ z
  let n (i:I):=if i∈fits then 2*m i else 2*b i
  have div (i:I):(X-C (x i))^(n i)∣Jsy (ubu G z) P:=by
   by_cases h:i∈fits
   ·rw[show n i=2*m i by simp only[n,ite_eq_left h]]
    exact urK.fitted (x i) (y i) z P fc (decode (width q T) u)
     (multiplier (decode (YML q (T-H)) (v i))) (m i) (primary i) (a7 ▸ onF) ((agree i).mp h)
   simp only[n,ite_eq_right h]
   by_cases b0:b i=0
   ·simp[b0]
   have hh: ¬P.eval (x i)=(y i).eval z:=fun eq=> h ((agree i).mpr eq)
   rcases mark i b0 with ⟨r,hr,dR⟩|⟨j,he,dE⟩
   case inr=>
    have dep:depthE=b (ex j):=dE.trans (congrArg b he).symm
    rw[←he,←dep]
    exact u9N.YPN (x (ex j)) (y (ex j)) z P fc (decode (width q T) u)
     3 depthE (L j) (exForm j) (exTests j) (a7 ▸ onF) (he.symm ▸ hh)
   have dep:br r=b (reg r):=dR.trans (congrArg b hr).symm
   rw[←hr,←dep]
   exact und.kdR F G (x (reg r)) (y (reg r)) z P s (br r)
    slope.le Gs onF (regForm r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ hh) (locAll r)
  have dG:(Jsy (ubu G z) P).natDegree<=W:=by
   subst w s
   exact K2H F G S W (WF-(1048575-1)) e β r Gs Gw wc z zS P pd onF
  have miss (i:I) (hk:k i=0):b i=0:=by
   by_contra hb
   rcases mark i hb with ⟨r,hr,_⟩|⟨r,hr,_⟩
   case inr=>have:=kbad r;rw[hr,hk] at this;contradiction
   have h:=kreg r
   rw[hr,hk] at h
   contradiction
  have vanish:=p.vanish s d d1 W bonus G fp mv z zS onF fits m b agree unitfit miss div dG load
  have root:BCHKSSubstitutionVanish.triEval Q z P=0:=
   uxP F G 1 s slope.le Gs (by omega) z P onF vanish
  rw[eq,uiw.u89] at root
  exact (mul_eq_zero.mp root).resolve_left (curve_ne x regularSites depth z P)
end
end ProximityPrize.SubmissionBinaryLower.ub7
section
namespace ProximityPrize.SubmissionBinaryLower.ub7
open ulB ukL ueF
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
theorem K93
  {K':Type} [Field K'] [CharP K' 2] [Fintype K']
  {I' R' E':Type} [Fintype E'] [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J JB d d1 h e β:ℕ} {bonus:K'->ℕ} (hw:1<w) (hs:1<=s) (hH:H<=T)
  (x:I' ↪ K') (y:I'->K'[X]) (hy: ∀ i,(y i).natDegree<=q)
  (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
  (R₀:Finset I') (extra exD:ℕ)
  (cover: ∀ i∈R₀,∃ r,reg r=i/\br r=extra)
  (ex:E'->I') (kbad:∀j:E',k (ex j)=2)
  (marks: ∀ i,b i≠0->(∃ r,reg r=i/\br r=b i)\/(∃ j,ex j=i/\exD=b i))
  (fc:Jsx w WF 1->K'[X]) (F:Jf9 (Polynomial K'))
  (a9:F = ∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (a7:Irreducible F) (slope:F.natDegree=1) (inv:JfU F=0)
  (fweight:wdeg w F<=WF) (aj:w-1<=WF)
  (a8:Irreducible (kd2 F)) (total:JXy F=5)
  (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree<=5)
  (ord: ∀ i,JsG (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i/\JQK (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (L:E'->YN4 K')
  (exForm:∀j:E',(localized (x (ex j)) (y (ex j)) fc).coeff 0=(X:YN4 K')^3*L j)
  (ab:∀j:E',L j≠0) (hL:∀j:E',ueF.Bounds (L j) 0 2 H)
  (ai:∀j:E',evalXAt (F.coeff 1) (x (ex j))=0)
  (cap:(W+11000*e)/(w-1)<=JB) (bj:2<=JB)
  (U:Finset I') (S:Finset K') (P₀:K'->K'[X]) (t:K'[X])
  (p:FixedData F x y k U S P₀ t H)
  (room:T+s*H+H< Fintype.card K') (tr:t.natDegree< Fintype.card K')
  (size:T+s*H+(J+4*s)*H< S.card) (qh:q<=H) (sj:s<=J) (even:s%2=0)
  {A:Type} [Fintype A] (R:Finset I') (high:∀i∈R,h<=resultantOrder (m i) (k i) s)
  (mov:kpb A F x y R S P₀ t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
  (ww:w=1048575) (ss:s=2200) (jj:J=13537)
  (lo:w*(J+4*s)<=W+s*(WF-(w-1))) (r:Ready F S (WF-(w-1)) e β)
  (surplus:(∑ i,Fintype.card (YMB (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (ud2 E' s JB T H (fun _=>exD)) +
    Fintype.card (Rows e (β*2200) (T+s*H)⊕A⊕p.Charge s J (T+s*H) d d1) +
    Fintype.card (JR4 w (W+11000*e-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (JR4 w (W+11000*e) s q T J) +
    (∑ i,Fintype.card (YMB (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ud7 E' s JB T H (fun _=>exD) (fun _=>2))):
  ∃ (Q:Jas (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<=J+4*s/\
   E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
   ubm Q w+2*extra*R₀.card<=W+s*(WF-(w-1))/\
   (∀ i,(k i=0->uht.fibre F (x i) (y i) 1≠0)->bill (k i) (m i) s d d1 (i∈U)<=lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0))/\
   ∀ z ∉ E,z∈S-> ∀ (Az:Finset I'),(P₀ z).natDegree<=w->Jsy (ubu F z) (P₀ z)=0 →
    (∀ i,i∈Az↔(P₀ z).eval (x i)=(y i).eval z) →
    (∀i,k i=0->i∈Az->(uht.fibre F (x i) (y i) 1).eval z≠0) →
    W<(∑ i,if i∈Az then 2*fitted (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z →
    BCHKSSubstitutionVanish.triEval Q z (P₀ z)=0:=by
 obtain ⟨e,law⟩:=p.uBOt w W WF s q T J d d1 e β bonus h R mov hw slope.le inv fweight aj hy height
  room tr size qh sj even ww ss jj lo r
 obtain ⟨u,v,n,td,pr,re,er,ez⟩:=udj.z6k hw hs hH cap x y hy k m reg
  ex br (fun _=>exD) fc F a9 height a7 slope inv a8 total fdeg ord exactOrd
  (fun _=>(X:YN4 K')^3) L (fun _=>2) (fun _=>bj) ab
  (fun _=>uATn 3 (by decide)) hL ai e surplus
 have deg:=udj.uq4 F (source q T u) s J (fdeg 0) quartic.le td
 refine z6l (W:=W) hw hs x y reg R₀ extra exD k m b br cover ex marks kbad
  fc F a9 height a7 slope inv fweight aj quartic ord kreg regF
  u v n deg pr re L exForm er U S P₀ t p ww ss r ?_
 intro ord
 exact law u td n deg (fun i hi a b hh=>ord i a b (hh.trans_le (high i hi))) ez
end
end ProximityPrize.SubmissionBinaryLower.ub7
end
section
namespace ProximityPrize.SubmissionBinaryLower.ub7
open u3Z
open ulB (Ready)
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
theorem K94
  {K':Type} [Field K'] [CharP K' 2] [Fintype K']
  {I' R' E':Type} [Fintype E'] [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J JB d d1 h e β:ℕ} {bonus:K'->ℕ} (hw:1<w) (hs:1<=s) (hH:H<=T)
  (x:I' ↪ K') (y:I'->K'[X]) (hy: ∀ i,(y i).natDegree<=q)
  (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
  (R₀:Finset I') (extra:ℕ)
  (cover: ∀ i∈R₀,∃ r,reg r=i/\br r=extra)
  (ex:E'->I') (kbad:∀j:E',k (ex j)=2)
  (marks: ∀ i,b i≠0->(∃ r,reg r=i/\br r=b i)\/(∃ j,ex j=i/\extra=b i))
  (fc:Jsx w WF 1->K'[X]) (F:Jf9 (Polynomial K'))
  (a9:F = ∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (a7:Irreducible F) (slope:F.natDegree=1) (inv:JfU F=0)
  (fweight:wdeg w F<=WF) (aj:w-1<=WF)
  (a8:Irreducible (kd2 F)) (total:JXy F=5)
  (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree<=5)
  (ord: ∀ i,JsG (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i/\JQK (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (L:E'->YN4 K')
  (exForm:∀j:E',(localized (x (ex j)) (y (ex j)) fc).coeff 0=(X:YN4 K')^3*L j)
  (ab:∀j:E',L j≠0) (hL:∀j:E',ueF.Bounds (L j) 0 2 H)
  (ai:∀j:E',evalXAt (F.coeff 1) (x (ex j))=0)
  (cap:(W+11000*e)/(w-1)<=JB) (bj:2<=JB)
  (U:Finset I') (S:Finset K') (P₀:K'->K'[X]) (t:K'[X])
  (p:FixedData F x y k U S P₀ t H)
  (room:T+s*H+H< Fintype.card K') (tr:t.natDegree< Fintype.card K')
  (size:T+s*H+(J+4*s)*H< S.card) (qh:q<=H) (sj:s<=J) (even:s%2=0)
  {A:Type} [Fintype A] (R:Finset I') (high:∀i∈R,h<=resultantOrder (m i) (k i) s)
  (mov:kpb A F x y R S P₀ t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
  (ww:w=1048575) (ss:s=2200) (jj:J=10789)
  (lo:w*(J+4*s)<=W+s*(WF-(w-1))) (r:Ready F S (WF-(w-1)) e β)
  (surplus:(∑ i,Fintype.card (YMB (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (ud2 E' s JB T H (fun _=>extra)) +
    Fintype.card (Rows e (β*2200) (T+s*H)⊕A⊕p.Charge s J (T+s*H) d d1) +
    Fintype.card (JR4 w (W+11000*e-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (JR4 w (W+11000*e) s q T J) +
    (∑ i,Fintype.card (YMB (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ud7 E' s JB T H (fun _=>extra) (fun _=>2))):
  ∃ (Q:Jas (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<=J+4*s/\
   E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
   ubm Q w+2*extra*R₀.card<=W+s*(WF-(w-1))/\
   (∀ i,(k i=0->uht.fibre F (x i) (y i) 1≠0)->bill (k i) (m i) s d d1 (i∈U)<=lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0))/\
   ∀ z ∉ E,z∈S-> ∀ (Az:Finset I'),(P₀ z).natDegree<=w->Jsy (ubu F z) (P₀ z)=0 →
    (∀ i,i∈Az↔(P₀ z).eval (x i)=(y i).eval z) →
    (∀i,k i=0->i∈Az->(uht.fibre F (x i) (y i) 1).eval z≠0) →
    W<(∑ i,if i∈Az then 2*fitted (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z →
    BCHKSSubstitutionVanish.triEval Q z (P₀ z)=0:=by
 obtain ⟨e,law⟩:=p.uBOu w W WF s q T J d d1 e β bonus h R mov hw slope.le inv fweight aj hy height
  room tr size qh sj even ww ss jj lo r
 obtain ⟨u,v,n,td,pr,re,er,ez⟩:=udj.z6k hw hs hH cap x y hy k m reg
  ex br (fun _=>extra) fc F a9 height a7 slope inv a8 total fdeg ord exactOrd
  (fun _=>(X:YN4 K')^3) L (fun _=>2) (fun _=>bj) ab
  (fun _=>uATn 3 (by decide)) hL ai e surplus
 have deg:=udj.uq4 F (source q T u) s J (fdeg 0) quartic.le td
 refine z6l (W:=W) hw hs x y reg R₀ extra extra k m b br cover ex marks kbad
  fc F a9 height a7 slope inv fweight aj quartic ord kreg regF
  u v n deg pr re L exForm er U S P₀ t p ww ss r ?_
 intro ord
 exact law u td n deg (fun i hi a b hh=>ord i a b (hh.trans_le (high i hi))) ez
end
end ProximityPrize.SubmissionBinaryLower.ub7
end
end ProofsExcCapture73
