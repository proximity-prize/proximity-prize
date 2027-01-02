import ProximityPrize.SubmissionBinaryLower.Jet80
set_option Elab.async false
set_option linter.all false
section UnitRowShape68
namespace ProximityPrize.SubmissionBinaryLower.DC
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
namespace aS2
def height(d k:ℕ):ℕ:=
 (24600000000+430140000*d-1048575*k-1940000*(15300-k))/2+1
def ant(a b c e:ℤ)(k:ℕ):ℤ:=
 let n:ℤ:=k
 a*c*(n-1)*n*(2*n-1)+3*(a*e+b*c)*n*(n-1)+6*b*e*n
theorem delta(a b c e:ℤ)(k:ℕ):
  ant a b c e (k+1)-ant a b c e k=6*(a*k+b)*(c*k+e):=by
 dsimp only[ant]
 push_cast
 ring
def uji(d k:ℕ):ℤ:=(9850-free 2700 1970 k:ℕ)*(height d k:ℤ)
theorem uoq(d i j:ℕ)(a b c e:ℤ)(ij:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(9850-free 2700 1970 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,uji d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold uji
 obtain⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem total(d:ℕ)(lo:36<=d):
  ∑ k∈Finset.range 21671,uji d k<=351631024356968738+31375148214750000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 2920,uji d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:9850-free 2700 1970 k=0:=by unfold free;omega
  simp[uji,e]
 let e:ℤ:=24600000002+430140000*(d:ℤ)
 let g:ℤ:=e-1940000*15300
 have t1:=uoq d 2920 10800 5 (-14600) 891425 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,g];omega)
 have t2:=uoq d 10800 15300 0 39400 891425 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,g];omega)
 have t3:=uoq d 15300 21671 0 39400 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];omega)
 rw[<-Finset.sum_range_add_sum_Ico (uji d) (show 15300<=21671 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 10800<=15300 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 2920<=10800 by decide),z]
 unfold ant at t1 t2 t3
 dsimp[e,g] at t1 t2 t3
 linarith only[t1,t2,t3]
abbrev utV(q d:ℕ):=rows 2700 1970 21670 q (height d)
theorem u8F(q d:ℕ)(lo:36<=d):
  (2:ℤ)*Fintype.card (utV q d)<=q*(703262048713937476+62750296429500000*(d:ℤ)):=by
 have E:Fintype.card (utV q d)=(∑ k∈Finset.range 21671,(9850-free 2700 1970 k)*height d k)*q:=by
  unfold utV rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (total d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold uji at h
 linarith only[h]
theorem bH2(k:ℕ)(kl:k<=2600) [Fintype K]{ι:Type}{q d:ℕ}(g:Graph K q d)
  (W:ℕ)(B:K→ℕ)(A:K[X])(x:ι↪K)(y:ι->K[X])(U:Finset ι)(yd:∀i,(y i).natDegree<=q)
  (lo:36<=d)(hi:d<=11650)(nz:A≠0)(ad:A.natDegree<=382597)
  (sz:7000000000<=g.S.card)(room:1000000000000000<=Fintype.card K)
  (low:1940000<=U.card)(hiU:U.card<=2097152)(wc:W<=24600000000)(a1I:1048575*21670<=W)
  (F:ContactPoly (Polynomial K))(P:K->K[X])(t:K[X])
  (fd:F.natDegree<=1)(df:contactDeriv F=0)
  (pa:g.cQY k A F x P t 1970 B)
  (top:ℕ)(tt:top<=430113400*q)
  (fh:(F.coeff 1).natDegree≤4) (hm:((F.coeff 1).coeff 4).natDegree≤6000000)
  (fz:∀i,(((F.coeff 1).coeff 4).coeff i).natDegree≤q*1811):
  azj (utV q d ⊕ Graph.hYo q d k) F x y U g.S P t 2700 21670 1048575 W top 15300 B:=by
 refine g.jRh k 430140000 2700 1970 21670 1048575 W top 15300 B A (height d) x y U yd
  ?_ nz ?_ ?_ (by omega) ?_ F P t fd df (by decide) (by decide) pa rfl rfl wc (by decide) lo sz hi room fh hm fz
 ·omega
 ·intro j hj
  have hc:=Nat.mul_le_mul (show 15300-j<=15300 by omega) hiU
  unfold height
  omega
 ·have:=Nat.mul_le_mul_right d sz
  omega
 intro j hj
 have n:=Nat.mul_le_mul_left (15300-j) low
 unfold height
 omega
end aS2
end
end
end ProximityPrize.SubmissionBinaryLower.DC
end UnitRowShape68
